"""Exact uniform word sampling with a CNF grammar and a DFA partition.

The DFA has a start state and one total deterministic transition per symbol.
All final states are used as separate classes. Terminal productions map a
symbol to a set of terminals, binary productions to ordered pairs of symbols.
Input lengths for this implementation are positive. Handle length zero by the
single Boolean question of whether the grammar generates the empty word.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random


class PartitionedSampler:
    def __init__(self, alphabet, terminal, binary, start, transition, initial, length):
        if length < 1:
            raise ValueError("length must be positive")
        self.alphabet = tuple(alphabet)
        self.terminal = {key: tuple(values) for key, values in terminal.items()}
        self.binary = {key: tuple(values) for key, values in binary.items()}
        self.start = start
        self.transition = tuple(tuple(row) for row in transition)
        self.initial = initial
        self.length = length
        self.states = range(len(self.transition))
        for row in self.transition:
            if len(row) != len(self.alphabet) or any(s not in self.states for s in row):
                raise ValueError("the classifier must be a complete deterministic automaton")
        self.index = {a: i for i, a in enumerate(self.alphabet)}
        if len(self.index) != len(self.alphabet) or initial not in self.states:
            raise ValueError("invalid alphabet or initial state")
        for rules in (self.terminal, self.binary):
            if any(len(v) != len(set(v)) for v in rules.values()):
                raise ValueError("duplicate grammar production")
        syms = set(self.terminal) | set(self.binary) | {start}
        syms.update(s for pairs in self.binary.values() for pair in pairs for s in pair)
        self.symbols = tuple(sorted(syms))
        self.words = [Counter({(p, p): 1 for p in self.states})]
        self.trees = [Counter()]
        for length_now in range(1, length + 1):
            word_counts = Counter()
            tree_counts = Counter()
            for p in self.states:
                for q in self.states:
                    word_counts[p, q] = sum(self.words[-1][t, q] for t in self.transition[p])
                    for X in self.symbols:
                        if length_now == 1:
                            value = sum(self.step(p, a) == q for a in self.terminal.get(X, ()))
                        else:
                            value = sum(self.trees[i][Y, p, t] * self.trees[length_now-i][Z, t, q]
                                        for Y, Z in self.binary.get(X, ())
                                        for i in range(1, length_now) for t in self.states)
                        if value:
                            tree_counts[X, p, q] = value
            self.words.append(word_counts)
            self.trees.append(tree_counts)
        self.cells = []
        for q in self.states:
            b = self.words[-1][initial, q]
            d = self.trees[-1][start, initial, q]
            self.cells.append((min(b, d), b <= d))
        self.budget = sum(count for count, _ in self.cells)

    def step(self, state, terminal):
        return self.transition[state][self.index[terminal]]

    def word_at(self, length, p, q, rank):
        result = []
        for remaining in range(length-1, -1, -1):
            for a in self.alphabet:
                t = self.step(p, a)
                block = self.words[remaining][t, q]
                if rank < block:
                    result.append(a)
                    p = t
                    break
                rank -= block
            else:
                raise AssertionError("word rank outside its class")
        return tuple(result)

    def tree_at(self, X, length, p, q, rank):
        # An explicit stack also handles grammars with linear parse depth.
        stack = [(X, length, p, q, rank)]
        word = []
        while stack:
            X, length, p, q, rank = stack.pop()
            if length == 1:
                labels = [a for a in self.terminal.get(X, ()) if self.step(p, a) == q]
                word.append(labels[rank])
                continue
            found = False
            for Y, Z in self.binary.get(X, ()):
                for i in range(1, length):
                    for t in self.states:
                        right = self.trees[length-i][Z, t, q]
                        ways = self.trees[i][Y, p, t] * right
                        if rank < ways:
                            lr, rr = divmod(rank, right)
                            stack.append((Z, length-i, t, q, rr))
                            stack.append((Y, i, p, t, lr))
                            found = True
                            break
                        rank -= ways
                    if found:
                        break
                if found:
                    break
            if not found:
                raise AssertionError("parse rank outside its class")
        return tuple(word)

    def multiplicity(self, word):
        """Ordinary CYK with integer weights for this particular spelling."""
        table = Counter()
        n = len(word)
        for i, token in enumerate(word):
            for X, rules in self.terminal.items():
                if token in rules:
                    table[i, i+1, X] = 1
        for length in range(2, n+1):
            for i in range(n-length+1):
                j = i + length
                for X, rules in self.binary.items():
                    v = sum(table[i, k, Y] * table[k, j, Z]
                            for Y, Z in rules for k in range(i+1, j))
                    if v:
                        table[i, j, X] = v
        return table[0, n, self.start]

    def ticket_at(self, rank):
        """Return a spelling and the denominator of its acceptance probability.

        A denominator of zero rejects an inadmissible spelling immediately.
        """
        if rank < 0 or rank >= self.budget:
            raise ValueError("ticket rank outside the budget")
        for q, (count, spell) in enumerate(self.cells):
            if rank < count:
                if spell:
                    word = self.word_at(self.length, self.initial, q, rank)
                    return word, int(self.multiplicity(word) > 0)
                word = self.tree_at(self.start, self.length, self.initial, q, rank)
                return word, self.multiplicity(word)
            rank -= count
        raise AssertionError("invalid class partition")

    def sample(self, rng):
        if self.budget == 0:
            return None
        while True:
            word, denominator = self.ticket_at(rng.randrange(self.budget))
            if denominator and rng.randrange(denominator) == 0:
                return word


def example(n, refined=True):
    # (0[01])+ has Catalan(k-1) parses per length-2k word. The other
    # branch is 11 0^j 1^j and has one parse per such word.
    terminal = {"Z": ("0",), "O": ("1",), "A": ("0", "1")}
    binary = {"S": (("R", "R"), ("Z", "A"), ("O", "O"), ("O", "J")),
              "R": (("R", "R"), ("Z", "A")),
              "J": (("O", "E"),), "E": (("Z", "O"), ("Z", "H")), "H": (("E", "O"),)}
    machine = ((1, 2), (0, 0), (2, 2)) if refined else ((0, 0),)
    return PartitionedSampler("01", terminal, binary, "S", machine, 0, n)


def self_test():
    rng = Random(400830)
    trials = masses = instances = 0
    for refined in (False, True):
        for n in range(1, 11):
            gen = example(n, refined)
            words = tuple(product("01", repeat=n))
            legal = {w for w in words if gen.multiplicity(w)}
            weights = Counter()
            for rank in range(gen.budget):
                w, d = gen.ticket_at(rank)
                if d:
                    weights[w] += Fraction(1, d)
            assert weights == {w: Fraction(1) for w in legal}
            if legal:
                assert all(gen.sample(rng) in legal for _ in range(8))
            else:
                assert gen.sample(rng) is None
            trials += gen.budget
            masses += len(legal)
            instances += 1
    # Random independent grammars and classifiers exercise both modes,
    # non-productive nonterminals, empty slices, and terminal multiplicity.
    for _ in range(95):
        Xs = ("A", "B", "S")
        term = {X: tuple(c for c in "01" if rng.random() < 0.5) for X in Xs}
        pairs = tuple(product(Xs, repeat=2))
        binary = {X: tuple(p for p in pairs if rng.random() < 0.22) for X in Xs}
        states = rng.randrange(1, 4)
        trans = tuple(tuple(rng.randrange(states) for _ in "01") for _ in range(states))
        n = rng.randrange(1, 7)
        g = PartitionedSampler("01", term, binary, "S", trans, 0, n)
        actual = Counter()
        for rank in range(g.budget):
            w, d = g.ticket_at(rank)
            if d:
                actual[w] += Fraction(1, d)
        target = {w: Fraction(1) for w in product("01", repeat=n) if g.multiplicity(w)}
        assert actual == target
        trials += g.budget
        masses += len(target)
        instances += 1
    for k in (2, 4, 8, 12, 16):
        n = 2 * k
        g = example(n)
        D = sum(g.trees[n][g.start, g.initial, q] for q in g.states)
        catalan = comb(2*(k-1), k-1) // k
        assert D == (1 << k)*catalan + 1 and g.budget == (1 << k) + 1
        print(f"n={n}: {1<<n:,} spellings, {D:,} parses, {g.budget:,} tickets and distinct words")
    print(f"{instances} grammar/length/classifier instances, {trials} explicit tickets, "
          f"{masses} positive word masses checked as exact fractions")


if __name__ == "__main__":
    self_test()

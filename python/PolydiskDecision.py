"""Exact zero test for a full rational complex multiaffine coefficient table.

Requires z3-solver. Run python3 PolydiskDecision.py FILE.json or pass --test.
Coefficients are pairs [real,imag] in binary subset-mask order, starting
with the constant. Each component is an integer or a rational string.
The disk defaults to center [0,0], radius 1, and an open boundary.

Example: {"coefficients":[[1,0],[1,0]],"closed":false}
has no zero in the open unit disk since the only root is -1.
"""
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import z3


def rational(value):
    if not isinstance(value, (int, str, Fraction)) or isinstance(value, bool):
        raise ValueError("Expected an integer or an exact rational string")
    return Fraction(value)


def pair(value):
    if len(value) != 2:
        raise ValueError("Expected real and imaginary parts")
    return rational(value[0]), rational(value[1])


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def multiply(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def scale(a, b):
    return a[0] * b, a[1] * b


def norm_sq(a):
    return a[0] * a[0] + a[1] * a[1]


def divide_exact(a, b):
    return scale(multiply(a, (b[0], -b[1])), 1 / norm_sq(b))


def input_data(instance):
    coefficients = list(map(pair, instance["coefficients"]))
    length = len(coefficients)
    if length == 0 or length & (length - 1):
        raise ValueError("The coefficient count must be a positive power of two")
    center = pair(instance.get("center", [0, 0]))
    radius = rational(instance.get("radius", 1))
    closed = instance.get("closed", False)
    if radius <= 0 or type(closed) is not bool:
        raise ValueError("Expected a positive radius and a Boolean closed value")
    return coefficients, center, radius, closed


def translate(coefficients, center):
    result = coefficients.copy()
    if center != (0, 0):
        for bit in range((len(result) - 1).bit_length()):
            mask = 1 << bit
            for i in range(len(result)):
                if not i & mask:
                    result[i] = add(result[i], multiply(center, result[i | mask]))
    return result


def smt(x):
    return z3.RealVal(f"{x.numerator}/{x.denominator}")


def smt_table(rows):
    return [(smt(a), smt(b)) for a, b in rows]


def positive_denominator_value(coefficients, numerators):
    # Each direction is num/den, den>0. Represent the numerator after
    # multiplying the value by the common product of the denominators.
    level = smt_table(coefficients)
    for num, den in numerators:
        level = [add(scale(level[i], den), multiply(level[i + 1], num))
                 for i in range(0, len(level), 2)]
    return level[0]


def solve(query):
    result = query.check()
    if result == z3.unknown:
        raise RuntimeError(f"Solver returned unknown: {query.reason_unknown()}")
    return result == z3.sat


def boundary_fails(a, b, radius, closed):
    query = z3.SolverFor("QF_NRA")
    s = smt(radius) if closed else z3.Real("s")
    if not closed:
        query.add(s > 0, s < smt(radius))
    coordinates = []
    for i in range((len(a) - 1).bit_length()):
        t = z3.Real(f"t{i}")
        sign = z3.If(z3.Bool(f"flip{i}"), -1, 1)
        query.add(t >= -1, t <= 1)
        # The two signed semicircles cover the full unit circle, endpoints
        # included. This chart has no missing point or zero denominator.
        coordinates.append(((s * sign * (1 - t*t), s * sign * (2*t)), 1 + t*t))
    av = positive_denominator_value(a, coordinates)
    bv = positive_denominator_value(b, coordinates)
    query.add(norm_sq(av) <= s * s * norm_sq(bv))
    return solve(query)


def has_zero(instance):
    coefficients, center, radius, closed = input_data(instance)
    coefficients = translate(coefficients, center)
    constant = coefficients[0]
    if constant == (0, 0):
        return True
    width = 1
    while width < len(coefficients):
        a, b = coefficients[:width], coefficients[width:2*width]
        width *= 2
        # The previous stage proved A zero-free. If B=lambda*A, the next
        # variable contributes the independent factor 1+lambda*t.
        ratio = divide_exact(b[0], constant)
        if all(right == multiply(ratio, left) for left, right in zip(a, b)):
            size = norm_sq(ratio) * radius ** 2
            if (size >= 1 if closed else size > 1):
                return True
            continue
        # An inexpensive rational triangle bound certifies many stages.
        upper = sum((abs(re) + abs(im)) * radius ** i.bit_count()
                    for i, (re, im) in enumerate(coefficients[1:width], start=1))
        if upper * upper < norm_sq(constant):
            continue
        if boundary_fails(a, b, radius, closed):
            return True
    return False


def direct_zero(instance):
    # Independent low-dimensional reference using all real and imaginary
    # coordinates, with no translation, torus reduction, or prescreening.
    coefficients, center, radius, closed = input_data(instance)
    query = z3.SolverFor("QF_NRA")
    level = smt_table(coefficients)
    for i in range((len(level) - 1).bit_length()):
        x, y = z3.Reals(f"x{i} y{i}")
        coordinate = x, y
        distance = norm_sq((x - smt(center[0]), y - smt(center[1])))
        query.add(distance <= smt(radius**2) if closed else distance < smt(radius**2))
        level = [add(level[j], multiply(level[j + 1], coordinate))
                 for j in range(0, len(level), 2)]
    query.add(level[0][0] == 0, level[0][1] == 0)
    return solve(query)


def self_test():
    checks = 0
    def compare(instance, expected=None):
        nonlocal checks
        result = has_zero(instance)
        assert result == direct_zero(instance), instance
        if expected is not None:
            assert result == expected, instance
        checks += 1

    for coeffs in itertools.product((-1, 0, 1), repeat=4):
        for closed in (True, False):
            compare({"coefficients": [(v, 0) for v in coeffs], "closed": closed})
    for closed in (True, False):
        compare({"coefficients": [(1, 0), (1, 0)], "closed": closed}, closed)
        compare({"coefficients": [(1, 0), (0, 0), (0, 0), (0, 1)], "closed": closed}, closed)
        compare({"coefficients": [(-2, 1), (1, 0)], "center": ["3/2", "-1"],
                 "radius": "1/2", "closed": closed}, closed)
        compare({"coefficients": [(4, 1), (0, 1), (2, -1), (0, 2),
                                  (1, 1), (0, 0), (1, 0), (1, -1)],
                 "center": ["1/3", "1/2"], "closed": closed})
    # Exact dense ten-variable product of independent factors. The rational
    # quick tests avoid invoking the nonlinear solver for these instances.
    for slope in (Fraction(2, 3), Fraction(1), Fraction(3, 2)):
        coeff = [(slope**mask.bit_count(), 0) for mask in range(2**10)]
        for closed in (True, False):
            assert has_zero({"coefficients": coeff, "closed": closed}) == (
                slope >= 1 if closed else slope > 1)
    return {"independent_solver_comparisons": checks, "exact_ten_variable_examples": 6}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 PolydiskDecision.py FILE.json | --test")
    if sys.argv[1] == "--test":
        print(json.dumps(self_test()))
    else:
        print(json.dumps({"has_zero": has_zero(json.loads(Path(sys.argv[1]).read_text()))}))

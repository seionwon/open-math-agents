import Mathlib

/-! # Proper self-minor models on a decorated ray

Each spine vertex carries an initial segment of a fixed labelled graph. The
sizes of the attached pieces can oscillate. A strictly increasing reindexing
embeds each piece in a later copy and contracts the intervening spine edges.
-/
namespace DecoratedRay

/-- Every sufficiently late term is attained or exceeded arbitrarily far later. -/
theorem eventually_dominated (k : ℕ → ℕ) : ∃ B : ℕ, ∀ i ≥ B, ∀ m : ℕ, ∃ j ≥ m, k i ≤ k j := by
  classical
  let P := fun a : ℕ => ∃ b : ℕ, ∀ j ≥ b, k j ≤ a
  by_cases ex : ∃ a, P a
  · obtain ⟨b,hb⟩ := Nat.find_spec ex
    refine ⟨b, fun i hi m => ?_⟩
    by_contra! bad
    have sm : P (k i - 1) := ⟨m, fun j hj => by have := bad j hj; omega⟩
    have := Nat.find_min' ex sm
    have := hb i hi
    have := bad m le_rfl
    omega
  · refine ⟨0, fun i _ m => ?_⟩
    by_contra! bad
    exact ex ⟨k i, m, fun j hj => (bad j hj).le⟩

/-- A subsequence reindexes the full original sequence and skips at least one level. -/
theorem subsequence_with_gap (k : ℕ → ℕ) : ∃ f : ℕ → ℕ, StrictMono f ∧
    (∀ i, k i ≤ k (f i)) ∧ ∃ i, f i + 1 < f (i + 1) := by
  classical
  obtain ⟨B,hB⟩ := eventually_dominated k
  let pick (i t : ℕ) := if h : B ≤ i then Nat.find (hB i h t) else i
  have spec (i t : ℕ) (hi : B ≤ i) : t ≤ pick i t ∧ k i ≤ k (pick i t) := by
    simp only [pick, dif_pos hi]
    exact Nat.find_spec (hB i hi t)
  let f : ℕ → ℕ := Nat.rec 0 (fun i z => if i < B then i+1 else pick (i+1) (z+2))
  have step (i : ℕ) : f (i+1) = if i < B then i+1 else pick (i+1) (f i+2) := rfl
  have small (i : ℕ) (hi : i ≤ B) : f i = i := by
    cases i with
    | zero => rfl
    | succ i => rw [step, if_pos (by omega)]
  refine ⟨f, strictMono_nat_of_lt_succ (fun i => ?_), ?_, B, ?_⟩
  · by_cases hi : i < B
    · rw [step, if_pos hi, small i hi.le]; omega
    · rw [step, if_neg hi]; have := (spec (i+1) (f i+2) (by omega)).1; omega
  · intro i
    cases i with
    | zero => exact le_rfl
    | succ i =>
      rw [step]; split_ifs with hi
      · rfl
      · exact (spec (i+1) (f i+2) (by omega)).2
  · rw [step, if_neg (lt_irrefl B)]
    have := (spec (B+1) (f B+2) (by omega)).1
    omega

abbrev Vertex (k : ℕ → ℕ) := ℕ ⊕ (i : ℕ) × Fin (k i)

def adj (k : ℕ → ℕ) (H : SimpleGraph ℕ) (A : Set ℕ) : Vertex k → Vertex k → Prop
  | .inl i, .inl j => i+1=j ∨ j+1=i
  | .inl i, .inr ⟨j,u⟩ => i=j ∧ u.val ∈ A
  | .inr ⟨i,u⟩, .inl j => i=j ∧ u.val ∈ A
  | .inr ⟨i,u⟩, .inr ⟨j,v⟩ => i=j ∧ H.Adj u.val v.val

def graph (k : ℕ → ℕ) (H : SimpleGraph ℕ) (A : Set ℕ) : SimpleGraph (Vertex k) where
  Adj := adj k H A
  symm := ⟨by
    rintro (i|⟨i,u⟩) (j|⟨j,v⟩) h
    · exact h.symm
    · exact ⟨h.1.symm,h.2⟩
    · exact ⟨h.1.symm,h.2⟩
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by rintro (i|⟨i,u⟩) h; exact (by rcases h with h|h <;> omega); exact H.loopless.irrefl u.val h.2⟩

def placed {k : ℕ → ℕ} (f : ℕ → ℕ) (dom : ∀ i, k i ≤ k (f i)) (x : (i : ℕ) × Fin (k i)) : (j : ℕ) × Fin (k j) :=
  ⟨f x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (dom x.1)⟩⟩

private theorem placed_injective {k : ℕ → ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (dom : ∀ i, k i ≤ k (f i)) :
    Function.Injective (placed f dom) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hsame : i = j := hf.injective (congrArg Sigma.fst h)
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun w : (j : ℕ) × Fin (k j) => w.2.val) h))

def branch {k : ℕ → ℕ} (f : ℕ → ℕ) (dom : ∀ i, k i ≤ k (f i)) : Vertex k → Set (Vertex k)
  | .inl i => Sum.inl '' Set.Ico (f i) (f (i+1))
  | .inr z => {Sum.inr (placed f dom z)}

private theorem interval_connected {V : Type*} (G : SimpleGraph V) (s : ℕ → V)
    (h : ∀ j, G.Adj (s j) (s (j+1))) {a b : ℕ} (hab : a < b) :
    (G.induce (s '' Set.Ico a b)).Connected := by
  let base : s '' Set.Ico a b := ⟨s a, ⟨a, ⟨le_rfl,hab⟩, rfl⟩⟩
  have reach (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      (G.induce (s '' Set.Ico a b)).Reachable base ⟨s j, ⟨j, ⟨lo,hi⟩, rfl⟩⟩ := by
    induction j, lo using Nat.le_induction with
    | base => exact .refl _
    | succ j ha ih =>
      have hadj : (G.induce (s '' Set.Ico a b)).Adj
          ⟨s j, ⟨j, ⟨ha,by omega⟩, rfl⟩⟩ ⟨s (j+1), ⟨j+1, ⟨by omega,hi⟩, rfl⟩⟩ := h j
      exact (ih (by omega)).trans hadj.reachable
  have all (x : s '' Set.Ico a b) : (G.induce (s '' Set.Ico a b)).Reachable base x := by
    obtain ⟨j,⟨ha,hb⟩,hx⟩ := x.2
    convert reach j ha hb using 1
    exact Subtype.ext hx.symm
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (all x).symm.trans (all y), ⟨base⟩⟩

private theorem disjoint_branches {k f : ℕ → ℕ} (hf : StrictMono f) (dom : ∀ i, k i ≤ k (f i)) :
    Pairwise (fun u v => Disjoint (branch f dom u) (branch f dom v)) := by
  rintro (i|z) (j|w) hn
  · apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,heq⟩
    have hba : b = a := Sum.inl.inj heq
    subst b
    have hne : i ≠ j := fun h => hn (congrArg Sum.inl h)
    rcases lt_or_gt_of_ne hne with h|h
    · exact (not_lt_of_ge ((hf.monotone (Nat.succ_le_of_lt h)).trans hb.1)) ha.2
    · exact (not_lt_of_ge ((hf.monotone (Nat.succ_le_of_lt h)).trans ha.1)) hb.2
  · simp [branch, Set.disjoint_singleton_right]
  · simp [branch, Set.disjoint_singleton_left]
  · apply Set.disjoint_singleton_left.mpr
    intro h
    exact hn (congrArg Sum.inr (placed_injective hf dom (Sum.inr.inj h)))

/-- A proper model in which at least one spine edge is contracted. The graph
on labels and the set of labels attached to the spine are completely arbitrary. -/
theorem proper_model (k : ℕ → ℕ) (H : SimpleGraph ℕ) (A : Set ℕ) :
    ∃ B : Vertex k → Set (Vertex k),
      (∀ v, ((graph k H A).induce (B v)).Connected) ∧
      (Pairwise fun u v => Disjoint (B u) (B v)) ∧
      (∀ u v, (graph k H A).Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, (graph k H A).Adj x y) ∧
      ∃ v, (B v).Nontrivial := by
  obtain ⟨f,hf,dom,atGap,hgap⟩ := subsequence_with_gap k
  let B := branch f dom
  have baseMem (i : ℕ) : Sum.inl (f i) ∈ B (.inl i) := ⟨f i, ⟨le_rfl,hf (Nat.lt_succ_self i)⟩, rfl⟩
  let link := fun u v : Vertex k => ∃ x ∈ B u, ∃ y ∈ B v, (graph k H A).Adj x y
  have linkSym {u v} : link u v → link v u := by
    rintro ⟨x,hx,y,hy,hxy⟩; exact ⟨y,hy,x,hx,hxy.symm⟩
  have pathLink (i : ℕ) : link (.inl i) (.inl (i+1)) := by
    have hinc : f i < f (i+1) := hf (by omega)
    have hpos : 0 < f (i+1) := by omega
    refine ⟨.inl (f (i+1)-1), ⟨f (i+1)-1, ⟨by omega,by omega⟩, rfl⟩,
      .inl (f (i+1)), baseMem _, Or.inl (by omega)⟩
  refine ⟨B, ?_, disjoint_branches hf dom, ?_, ?_⟩
  · rintro (i|z)
    · exact interval_connected (graph k H A) Sum.inl (fun j => Or.inl rfl) (hf (Nat.lt_succ_self i))
    · change ((graph k H A).induce ({Sum.inr (placed f dom z)} : Set (Vertex k))).Connected
      exact SimpleGraph.Connected.of_subsingleton
  · rintro (i|⟨i,u⟩) (j|⟨j,v⟩) h
    · rcases h with h|h
      · subst j; exact pathLink i
      · subst i; exact linkSym (pathLink j)
    · obtain ⟨hij,hv⟩ := h; subst j
      exact ⟨_, baseMem i, .inr (placed f dom ⟨i,v⟩), rfl, ⟨rfl,hv⟩⟩
    · obtain ⟨hij,hu⟩ := h; subst j
      exact ⟨.inr (placed f dom ⟨i,u⟩), rfl, _, baseMem i, ⟨rfl,hu⟩⟩
    · obtain ⟨hij,huv⟩ := h; subst j
      exact ⟨.inr (placed f dom ⟨i,u⟩), rfl, .inr (placed f dom ⟨i,v⟩), rfl, ⟨rfl,huv⟩⟩
  · refine ⟨.inl atGap, .inl (f atGap), baseMem _, .inl (f atGap+1),
      ⟨f atGap+1, ⟨by omega,hgap⟩, rfl⟩, ?_⟩
    exact fun h => (Nat.ne_of_lt (Nat.lt_succ_self _)) (Sum.inl.inj h)

end DecoratedRay

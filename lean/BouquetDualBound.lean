import Mathlib

/-! Chromatic numbers of geometric duals to a fixed graph, MO 378545.
Rotation systems are orientable and all dart and face labels are explicit.
The topology behind realization on arbitrary surfaces is in the accompanying proof. -/

namespace BouquetDual

/-- The handshaking bound on a k-critical subgraph of cycle rank at most h. -/
theorem critical_rank_bound (k a e h : ℤ) (hk : 3 ≤ k) (ha : k ≤ a)
    (hdeg : (k-1)*a ≤ 2*e) (hrank : e-a+1 ≤ h) :
    (k-1)*(k-2) ≤ 2*h := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hk)]

/-- Darts sharing a face have the same color. Darts across an edge differ. -/
def Checkerboard {D : Type*} (rotation mate : D → D) (b : D → Bool) : Prop :=
  (∀ d, b (rotation (mate d)) = b d) ∧ (∀ d, b (mate d) = !(b d))

/-- Two colors can be assigned to the faces exactly when dart colors alternate
around the vertex (or each vertex) and across each edge. -/
theorem checkerboard_iff {D : Type*} (r s : D → D) (hs : Function.Involutive s)
    (b : D → Bool) :
    Checkerboard r s b ↔ (∀ d, b (r d) = !(b d)) ∧ (∀ d, b (s d) = !(b d)) := by
  constructor
  · rintro ⟨face, edge⟩
    refine ⟨fun d => ?_, edge⟩
    have h := face (s d)
    rw [hs] at h
    exact h.trans (edge d)
  · rintro ⟨vertex, edge⟩
    exact ⟨fun d => by rw [vertex, edge, Bool.not_not], edge⟩

abbrev Dart := Fin 18
abbrev Face := Fin 4

def mate (d : Dart) : Dart := ⟨(if d.val % 2 = 0 then d.val+1 else d.val-1) % 18,
  Nat.mod_lt _ (by decide)⟩

structure Rotation where
  next : Dart → Dart
  label : Dart → Face

def sameOrbit (f : Dart → Dart) (a b : Dart) : Prop :=
  ∃ i : Fin 18, f^[i.val] a = b

instance (f : Dart → Dart) (a b : Dart) : Decidable (sameOrbit f a b) := by
  unfold sameOrbit
  infer_instance

/-- The vertex rotation is a single cycle, with face labels exactly the orbits
of next ∘ mate. Every face label occurs. -/
def CheckedMap (r : Rotation) : Prop :=
  Function.Involutive mate ∧ (∀ d, mate d ≠ d) ∧ r.next^[18] 0 = 0 ∧
  (∀ d, sameOrbit r.next 0 d) ∧
  (∀ i, ∃ d, r.label d = i) ∧
  (∀ d e, r.label d = r.label e ↔ sameOrbit (r.next ∘ mate) d e)

instance (r : Rotation) : Decidable (CheckedMap r) := by
  unfold CheckedMap Function.Involutive
  infer_instance

def Proper (r : Rotation) {n : ℕ} (c : Face → Fin n) : Prop :=
  ∀ d, c (r.label d) ≠ c (r.label (mate d))

def Clique (r : Rotation) (k : ℕ) (v : Fin k → Face) : Prop :=
  ∀ i j, i ≠ j → ∃ d, r.label d = v i ∧ r.label (mate d) = v j

theorem clique_bounds_colors {r : Rotation} {n k : ℕ} {v : Fin k → Face}
    (hc : Clique r k v) {c : Face → Fin n} (hp : Proper r c) : k ≤ n := by
  have hinj : Function.Injective (c ∘ v) := by
    intro i j he
    by_contra hn
    obtain ⟨d, hi, hj⟩ := hc i j hn
    exact hp d (by simpa only [hi, hj, Function.comp_apply] using he)
  simpa using Fintype.card_le_of_injective _ hinj

private def readTable {n : ℕ} (hn : 0 < n) (a : Array ℕ) (i : Dart) : Fin n :=
  ⟨a[i.val]! % n, Nat.mod_lt _ hn⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def map2 : Rotation where
  next := readTable (by decide) #[17, 16, 3, 4, 5, 0, 1, 2, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]
  label := readTable (by decide) #[0, 1, 0, 2, 0, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

theorem map2_checked : CheckedMap map2 := by decide

theorem map2_exact : (∃ c : Face → Fin 2, Proper map2 c) ∧
    ∀ n (c : Face → Fin n), Proper map2 c → 2 ≤ n := by
  constructor
  · exact ⟨![0, 1, 1, 1], by unfold Proper; decide⟩
  · intro n c hp
    apply clique_bounds_colors (v := fun i : Fin 2 => i.castLE (by decide)) _ hp
    unfold Clique
    decide

def map3 : Rotation where
  next := readTable (by decide) #[16, 2, 17, 4, 5, 0, 3, 1, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]
  label := readTable (by decide) #[0, 1, 0, 2, 0, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]

theorem map3_checked : CheckedMap map3 := by decide

theorem map3_exact : (∃ c : Face → Fin 3, Proper map3 c) ∧
    ∀ n (c : Face → Fin n), Proper map3 c → 3 ≤ n := by
  constructor
  · exact ⟨![0, 1, 2, 1], by unfold Proper; decide⟩
  · intro n c hp
    apply clique_bounds_colors (v := fun i : Fin 3 => i.castLE (by decide)) _ hp
    unfold Clique
    decide

def map4 : Rotation where
  next := readTable (by decide) #[16, 2, 15, 4, 17, 0, 5, 8, 1, 3, 6, 9, 11, 10, 13, 12, 7, 14]
  label := readTable (by decide) #[0, 1, 0, 2, 0, 3, 2, 3, 2, 1, 1, 2, 1, 2, 1, 2, 1, 3]

theorem map4_checked : CheckedMap map4 := by decide

theorem map4_exact : (∃ c : Face → Fin 4, Proper map4 c) ∧
    ∀ n (c : Face → Fin n), Proper map4 c → 4 ≤ n := by
  constructor
  · exact ⟨![0, 1, 2, 3], by unfold Proper; decide⟩
  · intro n c hp
    apply clique_bounds_colors (v := fun i : Fin 4 => i.castLE (by decide)) _ hp
    unfold Clique
    decide

end BouquetDual

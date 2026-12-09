import Mathlib

/-! Diagonal completion from a largest disjoint row-column minor.
Over GF(2) this applies to the interlacement matrix of a chord diagram.
The factorization through three copies of the pivot index is valid over any
field. The only condition on the bordered determinants is maximality of the
disjoint nonsingular minor. -/

namespace ChordDiagonalRank
open Matrix Finset

variable {K : Type*} [Field K] {n r : ℕ}
abbrev Index (n : ℕ) := Fin n

def border (A : Matrix (Index n) (Index n) K) (rows cols : Index r → Index n)
    (i j : Index n) : Matrix (Index r ⊕ Unit) (Index r ⊕ Unit) K :=
  Matrix.fromBlocks (A.submatrix rows cols)
    (A.submatrix rows (fun _ : Unit => j)) (A.submatrix (fun _ : Unit => i) cols)
    (A.submatrix (fun _ : Unit => i) (fun _ : Unit => j))

theorem diagonal_completion (A : Matrix (Index n) (Index n) K)
    (rows cols : Index r ↪ Index n) (hd : (A.submatrix rows cols).det ≠ 0)
    (maximal : ∀ i j, i ∉ Set.range cols → j ∉ Set.range rows → i ≠ j →
      (border A rows cols i j).det = 0) :
    ∃ C : Matrix (Index n) (Index n) K, C.rank ≤ 3*r ∧ ∀ i j, i ≠ j → C i j = A i j := by
  classical
  let B := A.submatrix rows cols
  let X := A.submatrix id cols
  let Y := A.submatrix rows id
  let M := X * B⁻¹ * Y
  let E := A-M
  let R : Matrix (Index n) (Index r) K := Matrix.of (fun i s => if i = cols s then 1 else 0)
  let L : Matrix (Index r) (Index n) K := E.submatrix cols id
  let S : Matrix (Index n) (Index r) K := Matrix.of (fun i s => if i ∈ Set.range cols then 0 else E i (rows s))
  let V : Matrix (Index r) (Index n) K := Matrix.of (fun s j => if rows s = j then 1 else 0)
  have row (i j : Index n) : (R*L) i j = if i ∈ Set.range cols then E i j else 0 := by
    by_cases h : i ∈ Set.range cols
    · obtain ⟨s,rfl⟩ := h
      simp [R,L,Matrix.mul_apply,ite_mul]
    · have ne (s : Index r) : i ≠ cols s := fun eq => h ⟨s,eq.symm⟩
      simp [R,L,Matrix.mul_apply,ne,h]
  have col (i j : Index n) : (S*V) i j = if i ∉ Set.range cols ∧ j ∈ Set.range rows then E i j else 0 := by
    by_cases h : i ∈ Set.range cols
    · have hex : ∃ t, cols t = i := h
      simp [S,V,Matrix.mul_apply,h,hex]
    · by_cases g : j ∈ Set.range rows
      · obtain ⟨s,rfl⟩ := g
        have nex : ¬∃ t, cols t = i := h
        simp [S,V,Matrix.mul_apply,h,nex,mul_ite]
      · have ne (s : Index r) : rows s ≠ j := fun eq => g ⟨s,eq⟩
        simp [S,V,Matrix.mul_apply,ne,g]
  have schur (i j : Index n) (hi : i ∉ Set.range cols) (hj : j ∉ Set.range rows) (hij : i ≠ j) :
      A i j = M i j := by
    have : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    let : Invertible B := this.invertible
    have zero := maximal i j hi hj hij
    unfold border at zero
    change (Matrix.fromBlocks B _ _ _).det = 0 at zero
    rw [Matrix.det_fromBlocks₁₁] at zero
    have last := (mul_eq_zero.mp zero).resolve_left hd
    rw [Matrix.det_unique] at last
    apply sub_eq_zero.mp
    simpa only [M,X,Y,Matrix.invOf_eq_nonsing_inv, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.submatrix_apply,id_eq] using last
  let U := (X * B⁻¹).fromCols (R.fromCols S)
  let W := Y.fromRows (L.fromRows V)
  refine ⟨U*W,?_,?_⟩
  · calc
      (U*W).rank ≤ U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Index r ⊕ (Index r ⊕ Index r)) := U.rank_le_card_width
      _ = 3*r := by simp [Index]; omega
  · intro i j hij
    change ((X * B⁻¹).fromCols (R.fromCols S) * Y.fromRows (L.fromRows V)) i j = _
    simp only [Matrix.fromCols_mul_fromRows,Matrix.add_apply,row,col]
    change M i j + ((if i ∈ Set.range cols then E i j else 0) +
      (if i ∉ Set.range cols ∧ j ∈ Set.range rows then E i j else 0)) = A i j
    by_cases hi : i ∈ Set.range cols
    · simp [hi,E]
    · by_cases hj : j ∈ Set.range rows
      · simp [hi,hj,E]
      · simp [hi,hj,schur i j hi hj hij]

/-- A disjoint nonsingular minor over a commutative ring. -/
def witness {R : Type*} [CommRing R] (A : Matrix (Index n) (Index n) R) (s : ℕ) : Prop :=
  ∃ (u v : Index s ↪ Index n), (∀ i j, u i ≠ v j) ∧ (A.submatrix u v).det ≠ 0

theorem witness_of_maps {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix (Index n) (Index n) K)
    (u v : ι → Index n) (sep : ∀ i j, u i ≠ v j) (h : (A.submatrix u v).det ≠ 0) :
    witness A (Fintype.card ι) := by
  classical
  have iu : Function.Injective u := by
    intro i j hij
    by_contra hn
    exact h (Matrix.det_zero_of_row_eq hn (by ext t; simp [Matrix.submatrix_apply,hij]))
  have iv : Function.Injective v := by
    intro i j hij
    by_contra hn
    exact h (Matrix.det_zero_of_column_eq hn (fun t => by simp [Matrix.submatrix_apply,hij]))
  let p := (Fintype.equivFin ι).symm
  let a : Index (Fintype.card ι) ↪ Index n := ⟨u ∘ p, iu.comp p.injective⟩
  let b : Index (Fintype.card ι) ↪ Index n := ⟨v ∘ p, iv.comp p.injective⟩
  refine ⟨a,b,fun i j => sep _ _,?_⟩
  change ((A.submatrix u v).submatrix p p).det ≠ 0
  rwa [Matrix.det_submatrix_equiv_self]

/-- An upper bound on all disjoint minors gives a rank-three-times-as-large
diagonal completion, including when the stated upper bound is not attained. -/
theorem completion_of_bound (A : Matrix (Index n) (Index n) K) (k : ℕ)
    (bound : ∀ t, witness A t → t ≤ k) :
    ∃ C : Matrix (Index n) (Index n) K, C.rank ≤ 3*k ∧ ∀ i j, i ≠ j → C i j = A i j := by
  classical
  let empty : Index 0 ↪ Index n := ⟨Fin.elim0,fun a => Fin.elim0 a⟩
  have empty_ok : witness A 0 := ⟨empty,empty,(fun a => Fin.elim0 a),by simp [Matrix.det_isEmpty]⟩
  let s := Nat.findGreatest (witness A) k
  have hs : witness A s := Nat.findGreatest_spec (Nat.zero_le k) empty_ok
  have sk := bound s hs
  obtain ⟨u,v,sep,hd⟩ := hs
  have maximal (i j : Index n) (hi : i ∉ Set.range v) (hj : j ∉ Set.range u) (hij : i ≠ j) :
      (border A u v i j).det = 0 := by
    by_contra nz
    let a : Index s ⊕ Unit → Index n := Sum.elim u (fun _ => i)
    let b : Index s ⊕ Unit → Index n := Sum.elim v (fun _ => j)
    have same : A.submatrix a b = border A u v i j := by
      ext t w; cases t <;> cases w <;> rfl
    have disjoint : ∀ t w, a t ≠ b w := by
      rintro (t | t) (w | w)
      · exact sep t w
      · exact fun he => hj ⟨t,he⟩
      · exact fun he => hi ⟨w,he.symm⟩
      · exact hij
    have next := witness_of_maps A a b disjoint (same ▸ nz)
    obtain longer : witness A (s+1) := by simpa [Index] using next
    have impossible : s+1 ≤ s := Nat.le_findGreatest (bound _ longer) longer
    omega
  obtain ⟨C,rank,hc⟩ := diagonal_completion A u v hd maximal
  exact ⟨C,rank.trans (Nat.mul_le_mul_left 3 sk),hc⟩

/-- Integer disjoint-minor bounds descend to binary intersection matrices. -/
theorem integer_to_binary (A : Matrix (Index n) (Index n) ℤ) (k : ℕ)
    (bound : ∀ t, witness A t → t ≤ k) :
    ∃ C : Matrix (Index n) (Index n) (ZMod 2), C.rank ≤ 3*k ∧
      ∀ i j, i ≠ j → C i j = (A i j : ZMod 2) := by
  let f := Int.castRingHom (ZMod 2)
  apply completion_of_bound (f.mapMatrix A) k
  rintro t ⟨u,v,sep,nz⟩
  apply bound t
  refine ⟨u,v,sep,?_⟩
  intro hz
  apply nz
  change (f.mapMatrix (A.submatrix u v)).det = 0
  rw [← f.map_det,hz,map_zero]

end ChordDiagonalRank

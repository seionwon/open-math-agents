import Mathlib

/-! Spacing in permutation cycles and the compression of partition arc diagrams.
    The ground set of size n uses zero-based labels. -/
namespace SpacedCycles

def Separated {n : ℕ} (d : ℕ) (x y : Fin n) : Prop :=
  x.val + d ≤ y.val ∨ y.val + d ≤ x.val

theorem separated_iff {n d : ℕ} (x y : Fin n) :
    Separated d x y ↔ (d : ℤ) ≤ |(x.val : ℤ) - y.val| := by
  unfold Separated
  by_cases h : (x.val : ℤ) ≤ y.val
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr (by omega))]
    omega

def Regular {n : ℕ} (d : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → p.SameCycle x y → Separated d x y

theorem involution_of_le_twice {n d : ℕ} (p : Equiv.Perm (Fin n))
    (h : Regular d p) (hn : n ≤ 2 * d) : Function.Involutive p := by
  intro x
  by_contra hx
  have h₁ : x ≠ p x := by
    intro he
    exact hx (by rw [← he, ← he])
  have h₂ : p x ≠ p (p x) := fun he => h₁ (p.injective he)
  have s₁ := h x (p x) h₁ (by simp [Equiv.Perm.SameCycle.refl])
  have s₂ := h (p x) (p (p x)) h₂ (by simp [Equiv.Perm.SameCycle.refl])
  have s₃ := h (p (p x)) x hx (by simp [Equiv.Perm.SameCycle.refl])
  unfold Separated at *
  have b₁ := x.isLt
  have b₂ := (p x).isLt
  have b₃ := (p (p x)).isLt
  omega

theorem no_four {n d : ℕ} (p : Equiv.Perm (Fin n)) (h : Regular d p)
    (hn : n ≤ 3 * d) (x y z w : Fin n) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (cxy : p.SameCycle x y) (cyz : p.SameCycle y z) (czw : p.SameCycle z w) : False := by
  have s₁ := h x y hxy.ne cxy
  have s₂ := h y z hyz.ne cyz
  have s₃ := h z w hzw.ne czw
  change x.val < y.val at hxy
  change y.val < z.val at hyz
  change z.val < w.val at hzw
  have hw := w.isLt
  unfold Separated at *
  omega

/-- Each increasing arc joins consecutive labels in one partition block. -/
@[ext] structure Rooks (n gap : ℕ) where
  arc : ℕ → ℕ → Prop
  bound : ∀ {i j}, arc i j → i + gap < j ∧ j < n
  row : ∀ {i j k}, arc i j → arc i k → j = k
  col : ∀ {i j k}, arc i k → arc j k → i = j

def compress {n g : ℕ} (E : Rooks n g) : Rooks (n - g) 0 where
  arc i j := E.arc i (j + g)
  bound h := by have hb := E.bound h; omega
  row h k := by have he := E.row h k; omega
  col h k := E.col h k

def stretch {n g : ℕ} (C : Rooks (n - g) 0) : Rooks n g where
  arc i j := g ≤ j ∧ C.arc i (j - g)
  bound h := by have hb := C.bound h.2; omega
  row h k := by have he := C.row h.2 k.2; obtain ⟨h', _⟩ := h; obtain ⟨k', _⟩ := k; omega
  col h k := C.col h.2 k.2

/-- Compression works even for n < g, when both diagrams have empty arc sets. -/
def compressEquiv (n g : ℕ) : Rooks n g ≃ Rooks (n - g) 0 where
  toFun := compress
  invFun := stretch
  left_inv E := by
    ext i j
    change (g ≤ j ∧ E.arc i (j - g + g)) ↔ E.arc i j
    constructor
    · rintro ⟨hj, h⟩
      simpa [Nat.sub_add_cancel hj] using h
    · intro h
      have hb := E.bound h
      have hj : g ≤ j := by omega
      exact ⟨hj, by simpa [Nat.sub_add_cancel hj] using h⟩
  right_inv C := by
    ext i j
    change (g ≤ j + g ∧ C.arc i (j + g - g)) ↔ C.arc i j
    simp

def Middle {n g : ℕ} (E : Rooks n g) (v : ℕ) : Prop :=
  (∃ u, E.arc u v) ∧ (∃ w, E.arc v w)

theorem middle_iff {n g : ℕ} (E : Rooks n g) (v : ℕ) :
    Middle E v ↔ (∃ u, (compress E).arc u (v - g)) ∧ (∃ w, (compress E).arc v w) := by
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    have bv := E.bound hu
    have bw := E.bound hw
    have hv : g ≤ v := by omega
    have hw' : g ≤ w := by omega
    exact ⟨⟨u, by simpa [compress, Nat.sub_add_cancel hv] using hu⟩,
      ⟨w - g, by simpa [compress, Nat.sub_add_cancel hw'] using hw⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    change E.arc u (v - g + g) at hu
    change E.arc v (w + g) at hw
    have bv := E.bound hu
    have hv : g ≤ v := by omega
    exact ⟨⟨u, by simpa [Nat.sub_add_cancel hv] using hu⟩, ⟨w + g, hw⟩⟩

theorem middle_range {d s : ℕ} (hd : 0 < d) (E : Rooks (2 * d + s) (d - 1))
    {v : ℕ} (h : Middle E v) : d ≤ v ∧ v < d + s := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := h
  have hb := E.bound hu
  have hc := E.bound hw
  omega

/-- In a two-element orbit, the parity of a power selects one of the two labels. -/
theorem sameCycle_involution {α : Type*} (p : Equiv.Perm α) (h : Function.Involutive p)
    {x y : α} (hxy : p.SameCycle x y) : x = y ∨ p x = y := by
  have htwo : p ^ (2 : ℤ) = 1 := by
    ext u
    change (p ^ (2 : ℕ)) u = u
    simpa [pow_two] using h u
  obtain ⟨k, hk⟩ := hxy
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := Int.even_or_odd k
  · have hk' : k = 2 * a := by omega
    left
    simpa [hk', zpow_mul, htwo] using hk
  · right
    simpa [ha, zpow_add, zpow_mul, htwo] using hk

def ofPerm {n d : ℕ} (hd : 0 < d) (p : Equiv.Perm (Fin n)) (hp : Regular d p) :
    Rooks n (d - 1) where
  arc i j := ∃ x y : Fin n, x.val = i ∧ y.val = j ∧ x < y ∧ p x = y
  bound := by
    rintro i j ⟨x,y,rfl,rfl,hxy,hy⟩
    have hs := hp x y hxy.ne (by rw [← hy]; simp [Equiv.Perm.SameCycle.refl])
    change x.val < y.val at hxy
    unfold Separated at hs
    exact ⟨by omega, y.isLt⟩
  row := by
    rintro i j k ⟨x,y,xi,rfl,_,hy⟩ ⟨u,v,ui,rfl,_,hv⟩
    have ex : x = u := Fin.ext (xi.trans ui.symm)
    rw [← hy, ← hv, ex]
  col := by
    rintro i j k ⟨x,y,rfl,yk,_,hy⟩ ⟨u,v,rfl,vk,_,hv⟩
    have ey : y = v := Fin.ext (yk.trans vk.symm)
    exact congrArg Fin.val (p.injective (hy.trans (ey.trans hv.symm)))

def Paired {n g : ℕ} (E : Rooks n g) (x y : Fin n) : Prop :=
  E.arc x y ∨ E.arc y x

theorem paired_symm {n g : ℕ} {E : Rooks n g} {x y : Fin n} (h : Paired E x y) :
    Paired E y x := h.symm

theorem partner_unique {n d : ℕ} (hd : 0 < d) (hn : n ≤ 2 * d) (E : Rooks n (d - 1))
    {x y z : Fin n} (hy : Paired E x y) (hz : Paired E x z) : y = z := by
  rcases hy with a | a <;> rcases hz with b | b
  · exact Fin.ext (E.row a b)
  · have ha := E.bound a; have hb := E.bound b; omega
  · have ha := E.bound a; have hb := E.bound b; omega
  · exact Fin.ext (E.col a b)

noncomputable def partner {n g : ℕ} (E : Rooks n g) (x : Fin n) : Fin n := by
  classical
  exact if h : ∃ y, Paired E x y then h.choose else x

theorem partner_of_paired {n d : ℕ} (hd : 0 < d) (hn : n ≤ 2 * d)
    (E : Rooks n (d - 1)) {x y : Fin n} (h : Paired E x y) : partner E x = y := by
  classical
  have hex : ∃ z, Paired E x z := ⟨y,h⟩
  simpa [partner, dif_pos hex] using partner_unique hd hn E hex.choose_spec h

theorem partner_spec {n g : ℕ} (E : Rooks n g) (x : Fin n) :
    partner E x = x ∨ Paired E x (partner E x) := by
  classical
  by_cases h : ∃ y, Paired E x y
  · right
    simpa [partner, dif_pos h] using h.choose_spec
  · exact Or.inl (by simp [partner, h])

theorem partner_involutive {n d : ℕ} (hd : 0 < d) (hn : n ≤ 2 * d)
    (E : Rooks n (d - 1)) : Function.Involutive (partner E) := by
  intro x
  rcases partner_spec E x with he | he
  · rw [he, he]
  · exact partner_of_paired hd hn E (paired_symm he)

noncomputable def diagramPerm {n d : ℕ} (hd : 0 < d) (hn : n ≤ 2 * d)
    (E : Rooks n (d - 1)) : Equiv.Perm (Fin n) :=
  ⟨partner E, partner E, partner_involutive hd hn E, partner_involutive hd hn E⟩

theorem diagramPerm_regular {n d : ℕ} (hd : 0 < d) (hn : n ≤ 2 * d)
    (E : Rooks n (d - 1)) : Regular d (diagramPerm hd hn E) := by
  intro x y hxy hcycle
  rcases sameCycle_involution _ (partner_involutive hd hn E) hcycle with he | he
  · exact (hxy he).elim
  · change partner E x = y at he
    rcases partner_spec E x with hs | hs
    · exact (hxy (hs.symm.trans he)).elim
    · rw [he] at hs
      rcases hs with h | h <;> have hb := E.bound h <;> unfold Separated <;> omega

noncomputable def regularEquiv {n d : ℕ} (hd : 0 < d) (hn : n ≤ 2 * d) :
    {p : Equiv.Perm (Fin n) // Regular d p} ≃ Rooks n (d - 1) where
  toFun p := ofPerm hd p.val p.property
  invFun E := ⟨diagramPerm hd hn E, diagramPerm_regular hd hn E⟩
  left_inv := by
    rintro ⟨p, hp⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change partner (ofPerm hd p hp) x = p x
    rcases lt_trichotomy x (p x) with lt | eq | gt
    · apply partner_of_paired hd hn
      exact Or.inl ⟨x, p x, rfl, rfl, lt, rfl⟩
    · rcases partner_spec (ofPerm hd p hp) x with he | he
      · exact he.trans eq
      · rcases he with ⟨u,v,ux,_,lt,pv⟩ | ⟨u,v,_,vx,lt,pv⟩
        · have hu : u = x := Fin.ext ux
          have hv : u = v := by simpa [hu, ← eq] using pv
          exact (lt.ne hv).elim
        · have hv : v = x := Fin.ext vx
          have hu : u = v := p.injective (by simpa [hv, ← eq] using pv)
          exact (lt.ne hu).elim
    · apply partner_of_paired hd hn
      exact Or.inr ⟨p x, x, rfl, rfl, gt, involution_of_le_twice p hp hn x⟩
  right_inv E := by
    ext i j
    constructor
    · rintro ⟨x,y,rfl,rfl,lt,hy⟩
      change partner E x = y at hy
      rcases partner_spec E x with he | he
      · exact (lt.ne (he.symm.trans hy)).elim
      · rw [hy] at he
        rcases he with he | he
        · exact he
        · have hb := E.bound he
          change x.val < y.val at lt
          omega
    · intro h
      have hb := E.bound h
      let x : Fin n := ⟨i, by omega⟩
      let y : Fin n := ⟨j, hb.2⟩
      have lt : x < y := by change i < j; omega
      exact ⟨x, y, rfl, rfl, lt, partner_of_paired hd hn E (Or.inl h : Paired E x y)⟩

/-- The full high-spacing counting bijection, including empty ground sets. -/
theorem number_of_regular {n d : ℕ} (hd : 0 < d) (hn : n ≤ 2 * d) :
    Nat.card {p : Equiv.Perm (Fin n) // Regular d p} = Nat.card (Rooks (n - (d - 1)) 0) :=
  Nat.card_congr ((regularEquiv hd hn).trans (compressEquiv n (d - 1)))

end SpacedCycles

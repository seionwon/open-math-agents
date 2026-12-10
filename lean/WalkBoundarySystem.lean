import WalkHarmonicBasis

namespace OMA.IntervalWalk
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
open Companion
variable {a b : ℕ} [NeZero (a+b)]

noncomputable def boundaryMap (a : ℕ) {d : ℕ} [NeZero d]
    (c : V d) (hc : c 0≠0) (n : ℤ) : V d →ₗ[ℝ] V d :=
  LinearMap.pi fun i => eval c hc (boundarySite a n i)

theorem injective_boundary {p : PMF ℤ} {n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0)
    (hc : stepCoeffs p a b 0≠0) :
    Function.Injective (boundaryMap a (stepCoeffs p a b) hc n) := by
  let c := stepCoeffs p a b
  suffices hz : ∀ v : V (a+b), boundaryMap a c hc n v=0 → v=0 by
    intro v w he
    exact sub_eq_zero.mp (hz (v-w) (by rw [map_sub,he,sub_self]))
  intro v hv
  let g (x : ℤ) := eval c hc x v
  have hz : ∀ i : Fin (a+b), g (boundarySite a n i)=(if i.val<a then (0 : ℝ) else 0) := by
    intro i
    rw [ite_self]
    change boundaryMap a c hc n v i=(0 : V (a+b)) i
    exact congrFun hv i
  obtain ⟨hl,hr⟩ := (boundary_iff g 0 0).1 hz
  have hg (x : ℤ) : g x = ∑ j ∈ band a b, (p j).toReal*g (x+j) := eval_harmonic hb hpb hc x v
  have hle := sub_max hn hb hp hpb g 0 (fun x h => (hl x h).le) (fun x h => (hr x h).le)
    (fun x _ => (hg x).le)
  have hge := sub_max hn hb hp hpb (fun x => -g x) 0 (fun x h => by simp [hl x h])
    (fun x h => by simp [hr x h]) (fun x _ => by simp only [mul_neg,Finset.sum_neg_distrib,←hg x,le_refl])
  let start : ℤ := 1-n-a
  have h0 : (transfer c hc ^ start) v=0 := by
    funext i
    rw [←eval_add]
    have hi := i.isLt
    have hw : start+i.val ∈ window a b n := Finset.mem_Icc.mpr ⟨by dsimp [start]; omega,by dsimp [start]; omega⟩
    exact le_antisymm (hle _ hw) (neg_nonpos.mp (hge _ hw))
  apply (transfer c hc ^ start).injective
  simpa using h0

def harmonicTest (p : PMF ℤ) (a b n : ℕ) : Prop :=
  ∃ h : ℤ → ℝ, h 0=0 ∧
    (∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), h x= -1) ∧
    (∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), h x=1) ∧
    (∀ x ∈ Ioo (-(n : ℤ)) n, h x=∑ j ∈ band a b, (p j).toReal*h (x+j))

theorem test_iff_vector {p : PMF ℤ} {n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0)
    (hc : stepCoeffs p a b 0≠0) :
    harmonicTest p a b n ↔ ∃ v : V (a+b),
      (∀ i : Fin (a+b), eval (stepCoeffs p a b) hc (boundarySite a n i) v=boundarySign a i) ∧
      eval (stepCoeffs p a b) hc 0 v=0 := by
  let c := stepCoeffs p a b
  constructor
  · rintro ⟨h,h0,hl,hr,hi⟩
    have hs := (LinearMap.injective_iff_surjective (f := boundaryMap a c hc n)).mp
      (injective_boundary hn hb hp hpb hc)
    obtain ⟨v,hv⟩ := hs (boundarySign a)
    have hg : ∀ i : Fin (a+b), eval c hc (boundarySite a n i) v=boundarySign a i := congrFun hv
    refine ⟨v,hg,?_⟩
    have hh := (boundary_iff (fun z => eval c hc z v) (-1) 1).1 hg
    have hw : (0 : ℤ) ∈ window a b n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hg0 := harmonic_unique hn hb hp hpb _ hh.1 hh.2 (fun x _ => eval_harmonic hb hpb hc x v) 0 hw
    exact hg0.trans ((harmonic_unique hn hb hp hpb h hl hr hi 0 hw).symm.trans h0)
  · rintro ⟨v,hv,h0⟩
    have hh := (boundary_iff (fun z => eval c hc z v) (-1) 1).1 hv
    exact ⟨_,h0,hh.1,hh.2,fun x _ => eval_harmonic hb hpb hc x v⟩

omit [NeZero (a+b)] in
theorem test_iff_fair {p : PMF ℤ} {n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) :
    harmonicTest p a b n ↔ law p (event n 1 0)=law p (event n (-1) 0) := by
  constructor
  · rintro ⟨h,h0,hl,hr,hi⟩
    exact fair_of_dirichlet hn hb hp hpb h hl hr hi h0
  · intro he
    exact ⟨signed p n,(signed_zero_iff _ _).2 he,fun x hx => signed_left hn p hx.2,
      fun x hx => signed_right hn p hx.1,fun x hx => signed_step hp hx.1 hx.2⟩

section Matrix
variable {d : ℕ} [NeZero d]
abbrev Aug (d : ℕ) := Option (Fin d)

omit [NeZero d] in
theorem linear_coords (f : V d →ₗ[ℝ] ℝ) (v : V d) :
    (∑ j : Fin d, f (Pi.single j 1)*v j)=f v := by
  classical
  have hs : ∑ j : Fin d, v j • Pi.single j (1 : ℝ)=v := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = ∑ j : Fin d, f (v j • Pi.single j 1) := by simp [mul_comm]
    _ = _ := by rw [←map_sum,hs]

noncomputable def augMatrix (a : ℕ) (c : V d) (hc : c 0≠0) (n : ℤ) : Matrix (Aug d) (Aug d) ℝ :=
  fun i j => match i,j with
  | none,none => 0
  | none,some k => eval c hc 0 (Pi.single k 1)
  | some k,none => -boundarySign a k
  | some k,some l => eval c hc (boundarySite a n k) (Pi.single l 1)

theorem aug_none (a : ℕ) (c : V d) (hc : c 0≠0) (n : ℤ) (v : Aug d → ℝ) :
    (augMatrix a c hc n *ᵥ v) none = eval c hc 0 (fun i => v (some i)) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,augMatrix,zero_mul,zero_add]
  exact linear_coords _ _

theorem aug_some (a : ℕ) (c : V d) (hc : c 0≠0) (n : ℤ) (v : Aug d → ℝ) (i : Fin d) :
    (augMatrix a c hc n *ᵥ v) (some i) =
      -boundarySign a i*v none+eval c hc (boundarySite a n i) (fun j => v (some j)) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,augMatrix]
  rw [linear_coords]

end Matrix

theorem det_iff_test {p : PMF ℤ} {n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (hc : stepCoeffs p a b 0≠0) :
    (augMatrix a (stepCoeffs p a b) hc n).det=0 ↔ harmonicTest p a b n := by
  classical
  let c := stepCoeffs p a b
  let A := augMatrix a c hc n
  rw [←Matrix.exists_mulVec_eq_zero_iff,test_iff_vector hn hb hp hpb hc]
  constructor
  · rintro ⟨w,hw,hAw⟩
    let v (i : Fin (a+b)) := w (some i)
    have hw0 : eval c hc 0 v=0 := (aug_none a c hc n w).symm.trans (congrFun hAw none)
    have he (i : Fin (a+b)) : eval c hc (boundarySite a n i) v = boundarySign a i*w none := by
      have hh := congrFun hAw (some i)
      rw [aug_some] at hh
      change -boundarySign a i*w none+eval c hc (boundarySite a n i) v=0 at hh
      linarith
    have hnz : w none≠0 := by
      intro hz
      have hv : boundaryMap a c hc n v=0 := by
        funext i
        change eval c hc (boundarySite a n i) v=0
        simpa [hz] using he i
      have hv' : v=0 := (injective_boundary hn hb hp hpb hc) (by simpa using hv)
      apply hw
      funext k
      cases k with
      | none => exact hz
      | some i => exact congrFun hv' i
    refine ⟨(w none)⁻¹ • v,fun i => ?_,?_⟩
    · rw [map_smul,smul_eq_mul,he]; field_simp
    · rw [map_smul,hw0,smul_zero]
  · rintro ⟨v,hv,h0⟩
    let w : Aug (a+b) → ℝ := fun k => k.elim 1 v
    refine ⟨w,?_,?_⟩
    · intro hz; have : (1 : ℝ)=0 := congrFun hz none; norm_num at this
    · funext k
      cases k with
      | none => rw [aug_none]; exact h0
      | some i =>
        rw [aug_some]
        change -boundarySign a i*1+eval c hc (boundarySite a n i) v=0
        rw [hv]; ring

end OMA.IntervalWalk

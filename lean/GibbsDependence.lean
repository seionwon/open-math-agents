import Mathlib

/-!
Finite-temperature redundancy for the cyclic inhibitory binary Gibbs field.
The state probabilities are proportional to z^e, where e counts adjacent pairs
of ones and z=exp(-2/T). Credit: @seionwon. Source: MathOverflow 111568.
-/
open Finset Real
namespace GibbsDependence

abbrev Word (N : ℕ) := Fin N → Bool

def invert {N : ℕ} (s : Word N) : Word N := fun i => !(s i)

theorem invert_injective {N : ℕ} : Function.Injective (@invert N) := by
  intro a b e
  funext i
  have h := congrFun e i
  simpa [invert] using h

def energy {n : ℕ} (s : Word (n+2)) : ℕ :=
  (univ.filter (fun i => s i=true ∧ s (i+1)=true)).card

theorem energy_ones (n : ℕ) : energy (fun _ : Fin (n+2) => true)=n+2 := by simp [energy]

theorem energy_zeroes (n : ℕ) : energy (fun _ : Fin (n+2) => false)=0 := by simp [energy]

def single (n : ℕ) : Word (n+2) := fun i => decide (i=0)

theorem energy_single (n : ℕ) : energy (single n)=0 := by
  unfold energy
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (mem_filter.mp hi).2
  simp only [single,decide_eq_true_eq] at h
  obtain ⟨rfl,bad⟩ := h
  simp at bad

theorem single_ne_zero (n : ℕ) : single n ≠ (fun _ => false) := by
  intro e
  have h := congrFun e 0
  simp [single] at h

theorem energy_lt {n : ℕ} (s : Word (n+2)) (hs : s≠(fun _ => true)) : energy s<n+2 := by
  classical
  have a : (univ.filter (fun i => s i=true ∧ s (i+1)=true)) ⊂ univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro e
    apply hs
    funext i
    have h : i ∈ univ.filter (fun i => s i=true ∧ s (i+1)=true) := by rw [e]; exact mem_univ _
    exact (mem_filter.mp h).2.1
  simpa [energy] using card_lt_card a

noncomputable def normalizer (n : ℕ) (z : ℝ) := ∑ s : Word (n+2),z^energy s
noncomputable def weight {n : ℕ} (z : ℝ) (s : Word (n+2)) := z^energy s/normalizer n z

theorem normalizer_pos (n : ℕ) {z : ℝ} (hz : 0<z) : 0<normalizer n z :=
  sum_pos (fun _ _ => pow_pos hz _) univ_nonempty

theorem weight_pos {n : ℕ} {z : ℝ} (hz : 0<z) (s : Word (n+2)) : 0<weight z s :=
  div_pos (pow_pos hz _) (normalizer_pos n hz)

theorem weight_sum (n : ℕ) {z : ℝ} (hz : 0<z) : ∑ s : Word (n+2),weight z s=1 := by
  simp only [weight,←sum_div]
  exact div_self (normalizer_pos n hz).ne'

noncomputable def prodWeight {N : ℕ} (r : Fin N → ℝ) (s : Word N) :=
  ∏ i,if s i then r i else 1-r i

theorem complementary_product {N : ℕ} (r : Fin N → ℝ) (s : Word N) :
    prodWeight r s*prodWeight r (invert s)=∏ i,r i*(1-r i) := by
  rw [prodWeight,prodWeight,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases h : s i <;> simp [invert,h,mul_comm]

theorem no_product {n : ℕ} {z : ℝ} (hz : 0<z) (hz1 : z<1)
    (code : Equiv.Perm (Word (n+2))) (r : Fin (n+2) → ℝ) :
    ¬∀ y,weight z (code.symm y)=prodWeight r y := by
  intro same
  let empty : Word (n+2) := fun _ => false
  let ones : Word (n+2) := fun _ => true
  let partner (s : Word (n+2)) := code.symm (invert (code s))
  have pinj : Function.Injective partner := code.symm.injective.comp (invert_injective.comp code.injective)
  have choose : ∃ a : Word (n+2),energy a=0 ∧ partner a≠ones := by
    by_cases h : partner empty=ones
    · refine ⟨single n,energy_single n,?_⟩
      exact fun e => single_ne_zero n (pinj (e.trans h.symm))
    · exact ⟨empty,energy_zeroes n,h⟩
  obtain ⟨a,ha,hb⟩ := choose
  have pc (s : Word (n+2)) : weight z s*weight z (partner s)=∏ i,r i*(1-r i) := by
    have h := complementary_product r (code s)
    rw [←same,←same] at h
    simpa [partner] using h
  have eq := (pc a).trans (pc ones).symm
  have lt : z^(n+2)<z^energy (partner a) := pow_right_strictAnti₀ hz hz1 (energy_lt _ hb)
  have small : z^energy (partner ones)≤1 := pow_le_one₀ hz.le hz1.le
  have hZ := (normalizer_pos n hz).ne'
  dsimp only [weight] at eq
  rw [ha,energy_ones,pow_zero] at eq
  field_simp [hZ] at eq
  nlinarith [mul_nonneg (pow_pos hz (n+2)).le (sub_nonneg.mpr small)]

noncomputable def bitMass {N : ℕ} (P : Word N → ℝ) (i : Fin N) :=
  ∑ s,if s i then P s else 0

theorem bit_pos {N : ℕ} {P : Word N → ℝ} (hP : ∀ s,0<P s) (i : Fin N) : 0<bitMass P i := by
  apply sum_pos'
  · intro s _
    split <;> first | exact (hP _).le | exact le_rfl
  · exact ⟨fun _ => true,mem_univ _,hP _⟩

theorem other_mass {N : ℕ} {P : Word N → ℝ} (hP : ∑ s,P s=1) (i : Fin N) :
    (∑ s : Word N,if s i then 0 else P s)=1-bitMass P i := by
  apply eq_sub_of_add_eq
  rw [bitMass,←sum_add_distrib,←hP]
  exact sum_congr rfl (fun s _ => by cases s i <;> simp)

theorem bit_lt_one {N : ℕ} {P : Word N → ℝ} (hp : ∀ s,0<P s) (hs : ∑ s,P s=1)
    (i : Fin N) : bitMass P i<1 := by
  have h : 0<∑ s : Word N,if s i then 0 else P s := by
    apply sum_pos'
    · intro s _
      split <;> first | exact (hp _).le | exact le_rfl
    · exact ⟨fun _ => false,mem_univ _,hp _⟩
  rw [other_mass hs] at h
  linarith

theorem product_sum {N : ℕ} (r : Fin N → ℝ) : (∑ s,prodWeight r s)=1 := by
  unfold prodWeight
  rw [←Fintype.prod_sum (fun i (b : Bool) => if b then r i else 1-r i)]
  simp

theorem product_pos {N : ℕ} {r : Fin N → ℝ} (h0 : ∀ i,0<r i) (h1 : ∀ i,r i<1) (s : Word N) :
    0<prodWeight r s := by
  apply prod_pos
  intro i _
  cases s i <;> simp [h0,sub_pos.mpr (h1 i)]

theorem strict_relative {A : Type} [Fintype A] (P Q : A → ℝ)
    (hp : ∀ a,0<P a) (hq : ∀ a,0<Q a) (sp : ∑ a,P a=1) (sq : ∑ a,Q a=1)
    (diff : ¬∀ a,P a=Q a) : 0<∑ a,P a*(log (P a)-log (Q a)) := by
  classical
  push Not at diff
  obtain ⟨a,ha⟩ := diff
  have point (x : A) : P x-Q x ≤ P x*(log (P x)-log (Q x)) := by
    have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hq x) (hp x))) (hp x).le
    rw [log_div (hq x).ne' (hp x).ne'] at l
    have cancel : P x*(Q x/P x-1)=Q x-P x := by field_simp [(hp x).ne']
    rw [cancel] at l
    nlinarith
  have strict : P a-Q a < P a*(log (P a)-log (Q a)) := by
    have rat : Q a/P a ≠ 1 := by intro h;apply ha; linarith [(div_eq_one_iff_eq (hp a).ne').mp h]
    have l := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (hq a) (hp a)) rat) (hp a)
    rw [log_div (hq a).ne' (hp a).ne'] at l
    have cancel : P a*(Q a/P a-1)=Q a-P a := by field_simp [(hp a).ne']
    rw [cancel] at l
    nlinarith
  have h := sum_lt_sum (s:=univ) (fun x _ => point x) ⟨a,mem_univ _,strict⟩
  simpa only [sum_sub_distrib,sp,sq,sub_self] using h

theorem cross_entropy {N : ℕ} (P : Word N → ℝ) (hp : ∀ s,0<P s) (hs : ∑ s,P s=1) :
    (∑ s,P s*log (prodWeight (bitMass P) s)) = -∑ i,binEntropy (bitMass P i) := by
  have h0 := bit_pos hp
  have h1 := bit_lt_one hp hs
  have logFactor (s : Word N) :
      log (prodWeight (bitMass P) s)=∑ i,if s i then log (bitMass P i) else log (1-bitMass P i) := by
    rw [prodWeight,log_prod]
    · apply sum_congr rfl
      intro i _
      cases s i <;> simp
    · intro i _
      cases s i <;> simp [(h0 i).ne',ne_of_gt (sub_pos.mpr (h1 i))]
  simp_rw [logFactor,mul_sum]
  rw [sum_comm,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have term (s : Word N) : P s*(if s i then log (bitMass P i) else log (1-bitMass P i))=
      (if s i then P s else 0)*log (bitMass P i)+(if s i then 0 else P s)*log (1-bitMass P i) := by
    cases s i <;> simp
  simp_rw [term,sum_add_distrib,←sum_mul]
  rw [other_mass hs]
  change bitMass P i*log (bitMass P i)+(1-bitMass P i)*log (1-bitMass P i)=_
  unfold binEntropy
  simp only [log_inv]
  ring

theorem strict_entropy_gap {n : ℕ} {z : ℝ} (hz : 0<z) (hz1 : z<1)
    (code : Equiv.Perm (Word (n+2))) :
    let P := fun y => weight z (code.symm y);
    -(∑ y,P y*log (P y)) < (∑ i,binEntropy (bitMass P i)) := by
  let P := fun y => weight z (code.symm y)
  have sp : (∑ y,P y)=1 := (code.symm.sum_comp (weight z)).trans (weight_sum n hz)
  have hp (y) : 0<P y := weight_pos hz _
  have h := strict_relative P (prodWeight (bitMass P)) hp
    (product_pos (bit_pos hp) (bit_lt_one hp sp)) sp (product_sum _) (no_product hz hz1 code _)
  simp_rw [mul_sub,sum_sub_distrib] at h
  rw [cross_entropy P hp sp] at h
  change -(∑ y,P y*log (P y)) < ∑ i,binEntropy (bitMass P i)
  linarith

end GibbsDependence

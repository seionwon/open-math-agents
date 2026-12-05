import Mathlib

/-!
# Infinite-time ruin for a Poisson-clocked random walk

Source: https://mathoverflow.net/questions/279167
Credit: @seionwon

Strict ruin means that the reserve becomes negative. A clock visiting every
jump index preserves this event for every path. Independent atomless premiums
cannot realize an atomic jump law as premium minus claim. For the finite
atomic laws emphasized in the question the adjustment equation yields the
logarithmic ruin asymptotic and a certified finite-horizon approximation.
-/

namespace OMA.S_mo_279167
open MeasureTheory
open scoped NNReal
noncomputable section

def reserve (a : ℝ) (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  a + ∑ i ∈ Finset.range n, X i

structure Law (m : ℕ) where
  p : Fin m → ℝ
  step : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def transform {m : ℕ} (L : Law m) (t : ℝ) : ℝ :=
  ∑ i, L.p i * Real.exp (-t * L.step i)

/-- Finite-horizon ruin probability, obtained by conditioning on the first jump. -/
def ruin {m : ℕ} (L : Law m) : ℕ → ℝ → ℝ
  | 0, a => if a < 0 then 1 else 0
  | n + 1, a => if a < 0 then 1 else ∑ i, L.p i * ruin L n (a + L.step i)

def ultimate {m : ℕ} (L : Law m) (a : ℝ) := ⨆ n : ℕ, ruin L n a

end
end OMA.S_mo_279167
open OMA.S_mo_279167 Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace OMA.P_mo_279167

private theorem atom (μ ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν] (x : ℝ) :
    (μ.prod ν) {w : ℝ × ℝ | w.2 - w.1 = x} = 0 := by
  have hm : MeasurableSet {w : ℝ × ℝ | w.2 - w.1 = x} :=
    measurableSet_singleton x |>.preimage (measurable_snd.sub measurable_fst)
  rw [Measure.prod_apply hm]
  have hf (z : ℝ) : Prod.mk z ⁻¹' {w : ℝ × ℝ | w.2 - w.1 = x} = {x+z} := by
    ext u
    change u - z = x ↔ u = x + z
    constructor <;> intro h <;> linarith
  simp [hf]

variable {m : ℕ} (L : Law m)

private theorem tr_nonneg (t : ℝ) : 0 ≤ transform L t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (L.nonneg i) (Real.exp_pos _).le

private theorem root (hm : 0 < ∑ i, L.p i * L.step i)
    (hn : ∃ i, 0 < L.p i ∧ L.step i < 0) :
    ∃ s r, 0 < s ∧ s < r ∧ transform L s < 1 ∧ transform L r = 1 := by
  have hz : transform L 0 = 1 := by simp [transform,L.total]
  have hd : HasDerivAt (transform L) (∑ i, L.p i * (-L.step i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have h : HasDerivAt (fun t : ℝ => -t * L.step i) (-L.step i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).neg.mul_const (L.step i))
    simpa using (h.exp.const_mul (L.p i))
  have hneg : (∑ i, L.p i * (-L.step i)) < 0 := by simpa [Finset.sum_neg_distrib] using neg_lt_zero.mpr hm
  obtain ⟨s,hs,hf⟩ : ∃ s : ℝ, 0 < s ∧ transform L s < 1 := by
    have hlim := hd.tendsto_slope_zero_right.eventually_lt_const hneg
    have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s, hs, hx⟩ := (hp.and hlim).exists
    refine ⟨s,hs,?_⟩
    simp only [zero_add, hz, smul_eq_mul] at hx
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr hs).le (sub_nonneg.mpr h))) hx
  obtain ⟨j,hj,hdj⟩ := hn
  let T := max s ((1 / L.p j) / (-L.step j))
  have hst : s ≤ T := le_max_left _ _
  have hT : 1 / L.p j ≤ T * (-L.step j) := (div_le_iff₀ (neg_pos.mpr hdj)).mp (le_max_right _ _)
  have hp : 1 ≤ L.p j * (T * (-L.step j)) := by
    simpa only [mul_comm (L.p j) _] using (div_le_iff₀ hj).mp hT
  have hbig : 1 ≤ transform L T := by
    calc
      1 ≤ L.p j * Real.exp (-T * L.step j) := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-T * L.step j)) hj.le
        nlinarith
      _ ≤ _ := Finset.single_le_sum (f := fun i => L.p i * Real.exp (-T*L.step i))
        (fun i _ => mul_nonneg (L.nonneg i) (Real.exp_pos _).le) (Finset.mem_univ j)
  have hc : Continuous (transform L) := by unfold transform; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hst hc.continuousOn ⟨hf.le,hbig⟩
  exact ⟨s,r,hs,lt_of_le_of_ne hr.1 (by rintro rfl; linarith),hf,he⟩

private theorem average_exp (t x : ℝ) :
    ∑ i, L.p i * Real.exp (-t * (x + L.step i)) = transform L t * Real.exp (-t*x) := by
  simp only [transform,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,Real.exp_add]
  ring

private theorem upper {r : ℝ} (hr : 0 ≤ r) (he : transform L r = 1) (n : ℕ) (a : ℝ) :
    ruin L n a ≤ Real.exp (-r*a) := by
  induction n generalizing a with
  | zero =>
    by_cases ha : a < 0
    · simpa [ruin,ha] using Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr) ha.le)
    · simpa [ruin,ha] using (Real.exp_pos (-r*a)).le
  | succ n ih =>
    by_cases ha : a < 0
    · simpa [ruin,ha] using Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr) ha.le)
    · simp only [ruin,ha,if_false]
      calc
        _ ≤ ∑ i, L.p i * Real.exp (-r * (a + L.step i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (L.nonneg i)
        _ = _ := by rw [average_exp,he,one_mul]

private theorem lower {r s b : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (he : transform L r = 1)
    (hb : ∀ i, -b ≤ L.step i) (n : ℕ) (a : ℝ) (ha : -b ≤ a) :
    Real.exp (-r*(a+b)) - transform L s ^ n * Real.exp (-s*(a+b)) ≤ ruin L n a := by
  have hshift : 0 ≤ a+b := by linarith
  induction n generalizing a with
  | zero =>
    have h : Real.exp (-r*(a+b)) ≤ Real.exp (-s*(a+b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hsr) hshift)
    simp only [ruin,pow_zero,one_mul]
    split <;> linarith
  | succ n ih =>
    by_cases hx : a < 0
    · simp only [ruin,hx,if_true]
      have h1 : Real.exp (-r*(a+b)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs.trans hsr)) hshift)
      have h2 := mul_nonneg (pow_nonneg (tr_nonneg L s) (n+1)) (Real.exp_pos (-s*(a+b))).le
      linarith
    · simp only [ruin,hx,if_false]
      calc
        _ = ∑ i, L.p i * (Real.exp (-r*((a+L.step i)+b))
            - transform L s ^ n * Real.exp (-s*((a+L.step i)+b))) := by
          simp_rw [show ∀ i, (a+L.step i)+b=(a+b)+L.step i by intro i; ring, mul_sub]
          rw [Finset.sum_sub_distrib, average_exp, he, one_mul]
          simp_rw [show ∀ i, L.p i * (transform L s ^ n * Real.exp (-s*((a+b)+L.step i))) =
              transform L s ^ n * (L.p i * Real.exp (-s*((a+b)+L.step i))) by intro i; ring]
          rw [← Finset.mul_sum,average_exp,pow_succ]
          ring
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih _ (by linarith [hb i]) (by linarith [hb i])) (L.nonneg i)

private theorem nonneg_ruin (n : ℕ) (a : ℝ) : 0 ≤ ruin L n a := by
  induction n generalizing a with
  | zero => simp only [ruin]; split <;> norm_num
  | succ n ih =>
    simp only [ruin]
    split
    · norm_num
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (L.nonneg i) (ih _)

private theorem approx {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (he : transform L r = 1)
    (n k : ℕ) (a : ℝ) :
    ruin L (k+n) a ≤ ruin L n a + transform L s ^ n * Real.exp (-s*a) := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.add_zero,pow_zero,one_mul,ruin]
    by_cases hx : a < 0
    · cases k <;> simp [ruin,hx,(Real.exp_pos _).le]
    · simp only [hx,if_false,zero_add]
      exact (upper L (hs.trans hsr) he k a).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hsr) (le_of_not_gt hx)))
  | succ n ih =>
    simp only [Nat.add_succ,ruin]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (tr_nonneg L s) _) (Real.exp_pos _).le)
    · calc
        _ ≤ ∑ i, L.p i * (ruin L n (a+L.step i) + transform L s ^ n * Real.exp (-s*(a+L.step i))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (L.nonneg i)
        _ = _ := by
          have hf (i) : L.p i * (ruin L n (a+L.step i) + transform L s ^ n * Real.exp (-s*(a+L.step i))) =
              L.p i * ruin L n (a+L.step i) + transform L s ^ n * (L.p i * Real.exp (-s*(a+L.step i))) := by ring
          simp_rw [hf]
          rw [Finset.sum_add_distrib,←Finset.mul_sum,average_exp,pow_succ]
          ring

private theorem mono (a : ℝ) : Monotone (fun n => ruin L n a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a with
  | zero =>
    by_cases h : a < 0
    · simp [ruin,h]
    · simpa only [ruin,h,if_false] using nonneg_ruin L 1 a
  | succ n ih =>
    by_cases h : a < 0
    · simp [ruin,h]
    · simp only [ruin,h,if_false]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (L.nonneg i)

private theorem ultimate_bounds {r s b a : ℝ} (hs : 0 < s) (hsr : s < r)
    (hsmall : transform L s < 1) (he : transform L r = 1)
    (hb : 0 ≤ b) (hstep : ∀ i, -b ≤ L.step i) (ha : 0 ≤ a) :
    Real.exp (-r*(a+b)) ≤ ultimate L a ∧ ultimate L a ≤ Real.exp (-r*a) ∧
    ∀ n, 0 ≤ ultimate L a - ruin L n a ∧
      ultimate L a - ruin L n a ≤ transform L s ^ n * Real.exp (-s*a) := by
  have hup (n : ℕ) := upper L (hs.trans hsr).le he n a
  have hbd : BddAbove (Set.range fun n => ruin L n a) :=
    ⟨_, by rintro _ ⟨n,rfl⟩; exact hup n⟩
  have hle (n : ℕ) : ruin L n a ≤ ultimate L a := le_ciSup hbd n
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (tr_nonneg L s) hsmall).mul_const
    (Real.exp (-s*(a+b)))
  have ht' : Tendsto (fun n : ℕ => Real.exp (-r*(a+b)) - transform L s ^ n *
      Real.exp (-s*(a+b))) atTop (𝓝 (Real.exp (-r*(a+b)))) := by
    simpa using (tendsto_const_nhds (x := Real.exp (-r*(a+b)))).sub ht
  refine ⟨le_of_tendsto ht' (Eventually.of_forall fun n =>
    (lower L hs.le hsr.le he hstep n a (by linarith)).trans (hle n)), ciSup_le hup, ?_⟩
  intro n
  refine ⟨sub_nonneg.mpr (hle n), sub_le_iff_le_add'.mpr (ciSup_le ?_)⟩
  intro k
  by_cases hk : k ≤ n
  · exact ((mono L a) hk).trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg (tr_nonneg L s) _) (Real.exp_pos _).le))
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
    simpa only [Nat.add_comm n l] using approx L hs.le hsr.le he n l a

end OMA.P_mo_279167
open OMA.P_mo_279167

theorem OMA.compoundPoissonRuin :
    (∀ (N : ℝ≥0 → ℕ), Function.Surjective N → ∀ (X : ℕ → ℝ) (a : ℝ),
      (∀ t, 0 ≤ reserve a X (N t)) ↔ ∀ n, 0 ≤ reserve a X n) ∧
    (∀ (claim premium : Measure ℝ) [SFinite premium] [NullSingletonClass premium] (a : ℝ),
      (claim.prod premium) {w : ℝ × ℝ | w.2 - w.1 = a} = 0) ∧
    (∀ (m : ℕ) (L : Law m), 0 < ∑ i, L.p i * L.step i →
      (∃ j, 0 < L.p j ∧ L.step j < 0) →
      ∃ s r : ℝ, 0 < s ∧ s < r ∧ transform L s < 1 ∧ transform L r = 1 ∧
        ∀ (b : ℝ), 0 ≤ b → (∀ i, -b ≤ L.step i) → ∀ a : ℝ, 0 ≤ a →
          Real.exp (-r * (a+b)) ≤ ultimate L a ∧ ultimate L a ≤ Real.exp (-r*a) ∧
          ∀ n, 0 ≤ ultimate L a - ruin L n a ∧
            ultimate L a - ruin L n a ≤ transform L s ^ n * Real.exp (-s*a)) := by
  refine ⟨?_, fun μ ν _ _ a => atom μ ν a, ?_⟩
  · intro N hN X a
    constructor
    · intro h n
      obtain ⟨t,rfl⟩ := hN n
      exact h t
    · exact fun h t => h (N t)
  · intro m L hm hn
    obtain ⟨s,r,hs,hsr,ht,he⟩ := root L hm hn
    exact ⟨s,r,hs,hsr,ht,he,fun _ hb hl _ ha => ultimate_bounds L hs hsr ht he hb hl ha⟩

end

import Mathlib

/-! Exact elimination of a state from a generalized PageRank chain.
The link subkernel Q and its missing row mass b are sufficient input.
One formula simultaneously preserves the censored transitions and the
restriction of every stationary measure. MathOverflow 394189. -/
namespace PageRankCensor

variable {ι : Type*} [Fintype ι]

/-- The removed state is stored separately from the retained finite index type. -/
structure Data (ι : Type*) [Fintype ι] where
  link : ι → ι → ℝ
  enter : ι → ℝ
  leave : ι → ℝ
  loop : ℝ
  reset : ι → ℝ
  resetV : ℝ
  law : ι → ℝ
  lawV : ℝ
  link_nonneg : ∀ i j, 0 ≤ link i j
  enter_nonneg : ∀ i, 0 ≤ enter i
  leave_nonneg : ∀ j, 0 ≤ leave j
  loop_nonneg : 0 ≤ loop
  reset_nonneg : ∀ i, 0 ≤ reset i
  resetV_nonneg : 0 ≤ resetV
  law_nonneg : ∀ j, 0 ≤ law j
  lawV_nonneg : 0 ≤ lawV
  kept_sum : ∀ i, (∑ j, link i j) + enter i + reset i = 1
  gone_sum : (∑ j, leave j) + loop + resetV = 1
  law_sum : (∑ j, law j) + lawV = 1

variable (D : Data ι)

def staying (i j : ι) := D.link i j + D.reset i * D.law j
def entering (i : ι) := D.enter i + D.reset i * D.lawV
def leaving (j : ι) := D.leave j + D.resetV * D.law j
def holding := D.loop + D.resetV * D.lawV

noncomputable def newLink (i j : ι) := D.link i j + D.enter i * D.leave j / (1-D.loop)
noncomputable def newReset (i : ι) := D.reset i + D.enter i * D.resetV / (1-D.loop)
noncomputable def newLaw (j : ι) := ((1-D.loop)*D.law j + D.lawV*D.leave j)/(1-holding D)
noncomputable def trace (i j : ι) := staying D i j + entering D i * leaving D j/(1-holding D)

/-- These two positive denominators are the escape probabilities under
unrestricted and pure-link transitions, respectively (with "reset" an escape). -/
lemma loop_lt (h : holding D < 1) : D.loop < 1 := by
  unfold holding at h
  linarith [mul_nonneg D.resetV_nonneg D.lawV_nonneg]

lemma trace_factor (h : holding D < 1) (i j : ι) :
    trace D i j = newLink D i j + newReset D i * newLaw D j := by
  have he : 1-holding D ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have hd : 1-D.loop ≠ 0 := ne_of_gt (sub_pos.mpr (loop_lt D h))
  unfold trace newLaw newLink newReset staying entering leaving
  field_simp [he,hd]
  unfold holding
  ring

lemma factors_nonneg (h : holding D < 1) (i j : ι) :
    0 ≤ newLink D i j ∧ 0 ≤ newReset D i ∧ 0 ≤ newLaw D j := by
  have hd := (sub_pos.mpr (loop_lt D h)).le
  have he := (sub_pos.mpr h).le
  exact ⟨add_nonneg (D.link_nonneg i j)
           (div_nonneg (mul_nonneg (D.enter_nonneg i) (D.leave_nonneg j)) hd),
    add_nonneg (D.reset_nonneg i)
           (div_nonneg (mul_nonneg (D.enter_nonneg i) D.resetV_nonneg) hd),
    div_nonneg (add_nonneg (mul_nonneg hd (D.law_nonneg j))
           (mul_nonneg D.lawV_nonneg (D.leave_nonneg j))) he⟩

lemma factors_sum (h : holding D < 1) :
    (∀ i, (∑ j, newLink D i j)+newReset D i = 1) ∧ (∑ j, newLaw D j) = 1 := by
  have hd : 1-D.loop ≠ 0 := ne_of_gt (sub_pos.mpr (loop_lt D h))
  have he : 1-holding D ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have sumL : ∑ j, D.leave j = 1-D.loop-D.resetV := by linarith [D.gone_sum]
  have sumP : ∑ j, D.law j = 1-D.lawV := by linarith [D.law_sum]
  constructor
  · intro i
    unfold newLink newReset
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, sumL]
    have sumK : ∑ j, D.link i j = 1-D.enter i-D.reset i := by linarith [D.kept_sum i]
    rw [sumK]
    field_simp [hd]
    ring
  · unfold newLaw
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sumL, sumP]
    apply (div_eq_iff he).mpr
    unfold holding
    ring

lemma supported (i j : ι) (noDirect : D.link i j = 0)
    (noVia : D.enter i = 0 ∨ D.leave j = 0) : newLink D i j = 0 := by
  rcases noVia with h | h <;> simp [newLink, noDirect, h]

/-- Restriction and lifting form a bijection of stationary measures with arbitrary
mass normalization. The deleted-coordinate balance determines its unique mass. -/
theorem stationary_iff (h : holding D < 1) (u : ι → ℝ) (z : ℝ) :
    ((∀ j, (∑ i, u i * staying D i j)+z*leaving D j = u j) ∧
      (∑ i, u i * entering D i)+z*holding D = z) ↔
    ((∀ j, (∑ i, u i * trace D i j) = u j) ∧
      z = (∑ i, u i * entering D i)/(1-holding D)) := by
  have he : 1-holding D ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have sumT (j : ι) : (∑ i, u i * trace D i j) =
      (∑ i, u i * staying D i j) + ((∑ i, u i*entering D i)/(1-holding D))*leaving D j := by
    unfold trace
    simp_rw [mul_add, show ∀ i, u i*(entering D i*leaving D j/(1-holding D)) =
      (u i*entering D i)*(leaving D j/(1-holding D)) by intro i; ring]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  constructor
  · rintro ⟨hk,hv⟩
    have hz : z=(∑ i, u i*entering D i)/(1-holding D) := by
      apply (eq_div_iff he).mpr
      linarith
    exact ⟨fun j => by rw [sumT, ← hz, hk],hz⟩
  · rintro ⟨hk,hz⟩
    refine ⟨fun j => ?_, ?_⟩
    · simpa only [sumT, ← hz] using hk j
    · have hu := (eq_div_iff he).mp hz
      linarith

/-- If v is absorbing, incoming mass vanishes under stationarity. All positive-mass
retained rows have zero probability of entering v. -/
lemma no_stationary_inflow (h : holding D = 1) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (z : ℝ) (hz : (∑ i, u i*entering D i)+z*holding D = z) (i : ι) :
    u i = 0 ∨ entering D i = 0 := by
  have hen (j : ι) : 0 ≤ entering D j :=
    add_nonneg (D.enter_nonneg j) (mul_nonneg (D.reset_nonneg j) D.lawV_nonneg)
  have hab : (∑ j, u j*entering D j) = 0 := by rw [h] at hz; linarith
  have hone : u i*entering D i ≤ ∑ j, u j*entering D j :=
    Finset.single_le_sum (f := fun j => u j*entering D j) (fun j _ => mul_nonneg (hu j) (hen j)) (Finset.mem_univ i)
  exact mul_eq_zero.mp (le_antisymm (hone.trans hab.le) (mul_nonneg (hu i) (hen i)))

/-- On a row with positive followed-link mass, recover the source's normalized
edge weights. A zero-mass row can use any allowed probability row. -/
theorem normalized_link (h : holding D < 1) (i : ι) (ha : 0 < 1-newReset D i) :
    (∑ j, newLink D i j/(1-newReset D i)) = 1 ∧
    ∀ j, (1-newReset D i)*(newLink D i j/(1-newReset D i)) +
      newReset D i*newLaw D j = trace D i j := by
  obtain ⟨hr,_⟩ := factors_sum D h
  constructor
  · rw [← Finset.sum_div, div_eq_iff (ne_of_gt ha)]
    linarith [hr i]
  · intro j
    rw [trace_factor D h]
    field_simp [ne_of_gt ha]

theorem trace_stochastic (h : holding D < 1) (i : ι) :
    (∀ j, 0 ≤ trace D i j) ∧ (∑ j, trace D i j) = 1 := by
  obtain ⟨hr,hp⟩ := factors_sum D h
  constructor
  · intro j
    obtain ⟨hq,hb,hl⟩ := factors_nonneg D h i j
    rw [trace_factor D h]
    exact add_nonneg hq (mul_nonneg hb hl)
  · simp_rw [trace_factor D h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one, hr]

/-- A fresh probability distribution L on the retained vertices is valid in the
absorbing case when (1-P_v)L=P_R. This condition includes P_v=1 with arbitrary L.
Only the support of a stationary restriction has to agree with original rows. -/
theorem absorbing_restriction (h : holding D = 1) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (z : ℝ) (hz : (∑ i, u i*entering D i)+z*holding D = z)
    (hk : ∀ j, (∑ i, u i*staying D i j)+z*leaving D j = u j)
    (L : ι → ℝ) (hL : ∀ j, (1-D.lawV)*L j = D.law j) (j : ι) :
    (∑ i, u i*(D.link i j+(D.reset i+D.enter i)*L j)) = u j := by
  have leftSum : (∑ k, leaving D k) + holding D = 1 := by
    unfold leaving holding
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [D.gone_sum,D.law_sum,
      congrArg (fun x : ℝ => D.resetV*x) D.law_sum]
  have pos (k : ι) : 0 ≤ leaving D k :=
    add_nonneg (D.leave_nonneg k) (mul_nonneg D.resetV_nonneg (D.law_nonneg k))
  have small : leaving D j ≤ ∑ k, leaving D k :=
    Finset.single_le_sum (f := leaving D) (fun k _ => pos k) (Finset.mem_univ j)
  have zero : leaving D j = 0 := by linarith [pos j]
  have point (i : ι) : u i*(D.link i j+(D.reset i+D.enter i)*L j) = u i*staying D i j := by
    rcases no_stationary_inflow D h u hu z hz i with hi | hi
    · simp [hi]
    · unfold entering at hi
      have hn := mul_nonneg (D.reset_nonneg i) D.lawV_nonneg
      have he : D.enter i = 0 := by linarith [D.enter_nonneg i]
      have hx : D.reset i * D.lawV = 0 := by linarith
      unfold staying
      rw [he, add_zero]
      rcases mul_eq_zero.mp hx with hb | hv
      · simp [hb]
      · have hl := hL j
        rw [hv,sub_zero,one_mul] at hl
        rw [hl]
  simp only [point]
  simpa [zero] using hk j

end PageRankCensor

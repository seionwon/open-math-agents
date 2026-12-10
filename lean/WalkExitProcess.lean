import Mathlib

/-!
# First exits of an integer-valued random walk

Split the infinite product of independent increments into its first coordinate
and the whole tail. This gives a finite Dirichlet equation at every interior point.
-/
namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped ENNReal BigOperators

abbrev Path := ℕ → ℤ
noncomputable def law (p : PMF ℤ) : Measure Path :=
  Measure.infinitePi fun _ : ℕ => p.toMeasure
instance (p : PMF ℤ) : IsProbabilityMeasure (law p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def prepend (z : ℤ × Path) : Path
  | 0 => z.1
  | i+1 => z.2 i

theorem measurable_prepend : Measurable prepend := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

def tailFin (s : Finset ℕ) := (s.erase 0).image Nat.pred
@[simp] theorem mem_tailFin (i : ℕ) (s : Finset ℕ) : i ∈ tailFin s ↔ i+1 ∈ s := by
  simp only [tailFin,Finset.mem_image,Finset.mem_erase,ne_eq]
  constructor
  · rintro ⟨j,⟨hj,hs⟩,he⟩
    cases j with
    | zero => exact False.elim (hj rfl)
    | succ j => change j=i at he; simpa [he] using hs
  · intro hi
    exact ⟨i+1,⟨by omega,hi⟩,rfl⟩

private def succEmb : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
theorem map_tailFin (s : Finset ℕ) : (tailFin s).map succEmb=s.erase 0 := by
  ext i
  cases i with
  | zero => simp [succEmb]
  | succ i => simp [succEmb]

theorem preimage_cylinder (s : Finset ℕ) (t : ℕ → Set ℤ) :
    prepend ⁻¹' (Set.pi (s : Set ℕ) t) =
    (if 0∈s then t 0 else Set.univ) ×ˢ
      Set.pi (tailFin s : Set ℕ) (fun i => t (i+1)) := by
  ext z
  simp only [mem_preimage,mem_pi,Finset.mem_coe,mem_prod,mem_tailFin]
  constructor
  · intro h
    refine ⟨?_,fun i hi => h (i+1) hi⟩
    split_ifs with hz
    · exact h 0 hz
    · trivial
  · rintro ⟨h,g⟩ i hi
    cases i with
    | zero => simpa [hi,prepend] using h
    | succ i => exact g i hi

theorem map_prepend (p : PMF ℤ) : (p.toMeasure.prod (law p)).map prepend=law p := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply measurable_prepend (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
      preimage_cylinder,Measure.prod_prod]
  change _ * Measure.infinitePi (fun _ : ℕ => p.toMeasure)
    (Set.pi (tailFin s : Set ℕ) (fun i => t (i+1))) = _
  rw [Measure.infinitePi_pi _ (fun i _ => ht (i+1))]
  have hprod : (∏ i ∈ tailFin s, p.toMeasure (t (i+1))) =
      ∏ i ∈ s.erase 0, p.toMeasure (t i) := by
    rw [←map_tailFin,Finset.prod_map]; rfl
  rw [hprod]
  split_ifs with h
  · exact Finset.mul_prod_erase s (fun i => p.toMeasure (t i)) h
  · simp [Finset.erase_eq_of_notMem h]

def pos (w : Path) (t : ℕ) := ∑ i ∈ Finset.range t, w i
@[simp] theorem pos_zero (w : Path) : pos w 0=0 := by simp [pos]
theorem pos_prepend (z : ℤ × Path) (t : ℕ) :
    pos (prepend z) (t+1)=z.1+pos z.2 t := by
  rw [pos,Finset.sum_range_succ']; change _+z.1=_
  exact add_comm _ _

/-- A first exit at the signed side, permitting either boundary to be overshot. -/
def event (n : ℕ) (side x : ℤ) : Set Path :=
  {w | ∃ t : ℕ, (n : ℤ) ≤ side*(x+pos w t) ∧
    ∀ k<t, (x+pos w k).natAbs<n}

theorem measurable_pos (t : ℕ) : Measurable (fun w : Path => pos w t) := by
  unfold pos; fun_prop

theorem measurable_event (n : ℕ) (s x : ℤ) : MeasurableSet (event n s x) := by
  change MeasurableSet {w : Path | ∃ t : ℕ, _}
  simp only [ofPred_exists,ofPred_and,ofPred_forall]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (measurable_const.mul (measurable_const.add (measurable_pos _)))
  · apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    apply measurableSet_lt _ measurable_const
    exact (measurable_of_countable Int.natAbs).comp (measurable_const.add (measurable_pos _))

theorem prep_mem {n : ℕ} {s x : ℤ} (hx : x.natAbs<n) (hx' : s*x < n) (z : ℤ × Path) :
    prepend z ∈ event n s x ↔ z.2 ∈ event n s (x+z.1) := by
  constructor
  · rintro ⟨t,he,hb⟩
    cases t with
    | zero => simp at he; omega
    | succ t =>
      refine ⟨t,?_,?_⟩
      · simpa [pos_prepend,add_assoc] using he
      · intro k hk
        simpa [pos_prepend,add_assoc] using hb (k+1) (by omega)
  · rintro ⟨t,he,hb⟩
    refine ⟨t+1,?_,?_⟩
    · simpa [pos_prepend,add_assoc] using he
    · intro k hk
      cases k with
      | zero => simpa using hx
      | succ k => simpa [pos_prepend,add_assoc] using hb k (by omega)


noncomputable def prob (p : PMF ℤ) (n : ℕ) (s x : ℤ) : ℝ≥0∞ :=
  law p (event n s x)

theorem prob_step {n : ℕ} (p : PMF ℤ) {s x : ℤ} (hx : x.natAbs<n) (hx' : s*x<n) :
    prob p n s x = ∑' j : ℤ, p j * prob p n s (x+j) := by
  have he := measurable_event n s x
  change law p (event n s x) = _
  rw [←map_prepend p,Measure.map_apply measurable_prepend he,
    Measure.prod_apply (he.preimage measurable_prepend)]
  simp_rw [show ∀ j : ℤ, (fun w : Path => (j,w)) ⁻¹' (prepend ⁻¹' event n s x) =
      event n s (x+j) from fun j => Set.ext fun w => prep_mem hx hx' (j,w)]
  rw [lintegral_countable']
  apply tsum_congr
  intro j
  rw [p.toMeasure_apply_singleton j (measurableSet_singleton _),mul_comm]
  rfl

noncomputable def band (a b : ℕ) : Finset ℤ := Finset.Icc (-(a : ℤ)) (b : ℤ)
theorem outside_support {p : PMF ℤ} {a b : ℕ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {j : ℤ} (hj : j ∉ band a b) : p j=0 := by
  by_contra hn
  exact hj (Finset.mem_Icc.mpr (hp hn))

theorem band_total {p : PMF ℤ} {a b : ℕ} (hp : p.support ⊆ Icc (-(a : ℤ)) b) :
    ∑ j ∈ band a b, (p j).toReal = 1 := by
  have h : ∑ j ∈ band a b, p j = 1 := by
    rw [←p.tsum_coe]
    exact (tsum_eq_sum fun j hj => outside_support hp hj).symm
  have hh := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_sum (fun j _ => p.apply_ne_top j)] using hh

theorem prob_ne_top (p : PMF ℤ) (n : ℕ) (s x : ℤ) : prob p n s x ≠ ∞ :=
  measure_ne_top _ _

theorem real_step {n a b : ℕ} {p : PMF ℤ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {s x : ℤ} (hx : x.natAbs<n) (hx' : s*x<n) :
    (prob p n s x).toReal = ∑ j ∈ band a b, (p j).toReal * (prob p n s (x+j)).toReal := by
  rw [prob_step p hx hx',tsum_eq_sum (s := band a b) (fun j hj => by
    simp only [outside_support hp hj,zero_mul])]
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (p.apply_ne_top j) (prob_ne_top _ _ _ _))]
  simp only [ENNReal.toReal_mul]

theorem event_all {n : ℕ} {s x : ℤ} (ho : (n : ℤ) ≤ s * x) :
    event n s x=univ := by
  apply eq_univ_of_forall
  intro w
  refine ⟨0,by simpa using ho,?_⟩; omega

theorem event_empty {n : ℕ} {s x : ℤ} (ho : s*x<n) (hx : n≤x.natAbs) :
    event n s x=∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro w ⟨t,he,hb⟩
  cases t with
  | zero => simp at he; omega
  | succ t =>
    have := hb 0 (by omega)
    simp at this; omega

noncomputable def signed (p : PMF ℤ) (n : ℕ) (x : ℤ) : ℝ :=
  (prob p n 1 x).toReal - (prob p n (-1) x).toReal

theorem signed_left {n : ℕ} (hn : 0<n) (p : PMF ℤ) {x : ℤ} (hx : x≤-(n : ℤ)) :
    signed p n x = -1 := by
  have hx' : n≤x.natAbs := by omega
  simp only [signed,prob,event_empty (s := 1) (by omega : (1 : ℤ)*x<n) hx',
    event_all (s := -1) (by omega : (n : ℤ)≤(-1)*x),measure_univ,measure_empty,
    ENNReal.toReal_one,ENNReal.toReal_zero,zero_sub]

theorem signed_right {n : ℕ} (hn : 0<n) (p : PMF ℤ) {x : ℤ} (hx : (n : ℤ)≤x) :
    signed p n x = 1 := by
  have hx' : n≤x.natAbs := by omega
  simp only [signed,prob,event_empty (s := -1) (by omega : (-1 : ℤ)*x<n) hx',
    event_all (s := 1) (by omega : (n : ℤ)≤1*x),measure_univ,measure_empty,
    ENNReal.toReal_one,ENNReal.toReal_zero,sub_zero]

theorem signed_step {a b n : ℕ} {p : PMF ℤ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {x : ℤ} (hl : -(n : ℤ)<x) (hr : x<(n : ℤ)) :
    signed p n x=∑ j ∈ band a b, (p j).toReal*signed p n (x+j) := by
  have hx : x.natAbs<n := by omega
  simp only [signed,mul_sub,Finset.sum_sub_distrib]
  rw [real_step hp hx (by omega : (1 : ℤ)*x<n),real_step hp hx (by omega : (-1 : ℤ)*x<n)]

end OMA.IntervalWalk

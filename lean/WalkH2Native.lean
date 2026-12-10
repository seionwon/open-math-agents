import OMAReductions.R_mo_195198_R1

/-! Finite first-exit tests for a bounded integer random walk. Credit: @seionwon. -/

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

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def window (a b n : ℕ) : Finset ℤ :=
  Finset.Icc (1-(n : ℤ)-a) ((n : ℤ)+b-1)

theorem sub_max {p : PMF ℤ} {a b n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (g : ℤ → ℝ) (B : ℝ)
    (hl : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), g x ≤ B)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), g x ≤ B)
    (hi : ∀ x ∈ Ioo (-(n : ℤ)) n, g x ≤ ∑ j ∈ band a b, (p j).toReal*g (x+j)) :
    ∀ x ∈ window a b n, g x≤B := by
  classical
  let I := window a b n
  have hzI : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image I g ⟨0,hzI⟩
  let J := I.filter (fun i => g i = g u)
  have huJ : u∈J := Finset.mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨w,hw,hlast⟩ := Finset.exists_max_image J id ⟨u,huJ⟩
  obtain ⟨hwI,hew⟩ := Finset.mem_filter.mp hw
  have hwab := Finset.mem_Icc.mp hwI
  suffices hB : g w ≤ B by
    intro x hx
    exact (hmax x hx).trans (hew ▸ hB)
  by_contra! hB
  have hwi : w ∈ Ioo (-(n : ℤ)) n := by
    constructor
    · by_contra! h
      exact (not_le_of_gt hB) (hl w ⟨hwab.1,h⟩)
    · by_contra! h
      exact (not_le_of_gt hB) (hr w ⟨h,hwab.2⟩)
  have hwl := hwi.1
  have hwr := hwi.2
  have hnext : ∀ j ∈ band a b, w+j ∈ I := by
    intro j hj
    have hjs := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hle : ∀ j ∈ band a b, g (w+j)≤g w := fun j hj => hew ▸ hmax _ (hnext j hj)
  have hbl : (b : ℤ)∈band a b := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hlt : g (w+b)<g w := by
    apply lt_of_le_of_ne (hle _ hbl)
    intro h
    have hnJ : w+b∈J := Finset.mem_filter.mpr ⟨hnext _ hbl,h.trans hew⟩
    have hbound : w+(b : ℤ)≤w := hlast _ hnJ
    omega
  have hgt := Finset.sum_lt_sum (s:=band a b) (f:=fun j => (p j).toReal*g (w+j))
    (g:=fun j => (p j).toReal*g w)
    (fun j hj => mul_le_mul_of_nonneg_left (hle j hj) ENNReal.toReal_nonneg)
    ⟨(b : ℤ),hbl,mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos hpb (p.apply_ne_top _))⟩
  rw [←Finset.sum_mul,band_total hp,one_mul] at hgt
  exact (not_lt_of_ge (hi w hwi)) hgt

theorem harmonic_unique {a b n : ℕ} {p : PMF ℤ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (h : ℤ → ℝ)
    (hl : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), h x= -1)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), h x=1)
    (hi : ∀ x ∈ Ioo (-(n : ℤ)) n, h x=∑ j ∈ band a b, (p j).toReal*h (x+j)) :
    ∀ x ∈ window a b n, h x=signed p n x := by
  have hs := fun x (hx : x ∈ Ioo (-(n : ℤ)) n) => signed_step hp hx.1 hx.2
  have hle (f g : ℤ → ℝ)
      (hf : ∀ x ∈ Ioo (-(n : ℤ)) n, f x=∑ j ∈ band a b, (p j).toReal*f (x+j))
      (hg : ∀ x ∈ Ioo (-(n : ℤ)) n, g x=∑ j ∈ band a b, (p j).toReal*g (x+j))
      (h₁ : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), f x=g x)
      (h₂ : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), f x=g x) :
      ∀ x ∈ window a b n, f x ≤ g x := by
    have he := sub_max hn hb hp hpb (fun x => f x-g x) 0
      (fun x hx => by simp [h₁ x hx]) (fun x hx => by simp [h₂ x hx]) (by
        intro x hx
        simp only [mul_sub,Finset.sum_sub_distrib,←hf x hx,←hg x hx,le_refl])
    exact fun x hx => sub_nonpos.mp (he x hx)
  have he₁ := fun x (hx : x∈Icc (1-(n : ℤ)-a) (-(n : ℤ))) =>
    (hl x hx).trans (signed_left hn p hx.2).symm
  have he₂ := fun x (hx : x∈Icc (n : ℤ) ((n : ℤ)+b-1)) =>
    (hr x hx).trans (signed_right hn p hx.1).symm
  intro x hx
  exact le_antisymm (hle _ _ hi hs he₁ he₂ x hx)
    (hle _ _ hs hi (fun i h => (he₁ i h).symm) (fun i h => (he₂ i h).symm) x hx)

theorem signed_zero_iff (p : PMF ℤ) (n : ℕ) :
    signed p n 0=0 ↔ law p (event n 1 0)=law p (event n (-1) 0) := by
  rw [signed,sub_eq_zero,ENNReal.toReal_eq_toReal_iff' (prob_ne_top _ _ _ _) (prob_ne_top _ _ _ _)]
  rfl

/-- The finite boundary data suffice to identify the two infinite-path exit measures. -/
theorem fair_of_dirichlet {a b n : ℕ} {p : PMF ℤ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (h : ℤ → ℝ)
    (hl : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), h x= -1)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), h x=1)
    (hi : ∀ x ∈ Ioo (-(n : ℤ)) n, h x=∑ j ∈ band a b, (p j).toReal*h (x+j))
    (h0 : h 0=0) : law p (event n 1 0)=law p (event n (-1) 0) := by
  apply (signed_zero_iff p n).1
  have hh := harmonic_unique hn hb hp hpb h hl hr hi 0 (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  exact hh.symm.trans h0

end OMA.IntervalWalk

/-! A reversible companion map realizes all integer shifts of a finite harmonic recurrence. -/
namespace OMA.IntervalWalk.Companion
open scoped BigOperators

variable {d : ℕ} [NeZero d]
abbrev V (d : ℕ) := Fin d → ℝ

def shift (c : V d) : V d →ₗ[ℝ] V d := (LinearRecurrence.mk d c).tupleSucc

omit [NeZero d] in
theorem shift_low (c x : V d) (i : Fin d) (h : i.val+1<d) :
    shift c x i = x ⟨i.val+1,h⟩ := by simp [shift,LinearRecurrence.tupleSucc,h]
omit [NeZero d] in
theorem shift_high (c x : V d) (i : Fin d) (h : d ≤ i.val+1) :
    shift c x i=∑ j, c j*x j := by simp [shift,LinearRecurrence.tupleSucc,not_lt.mpr h]

def lastIndex (d : ℕ) [NeZero d] : Fin d := ⟨d-1,by have := NeZero.pos d; omega⟩

theorem injective_shift (c : V d) (hc : c 0≠0) : Function.Injective (shift c) := by
  intro x y h
  have he (i : Fin d) (hi : i≠0) : x i=y i := by
    have hpos : 0 < i.val := by
      by_contra! hp; exact hi (Fin.ext (by simpa using hp))
    let j : Fin d := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : j.val+1<d := by dsimp [j]; have := i.isLt; omega
    have hh := congrFun h j
    rw [shift_low _ _ _ hj,shift_low _ _ _ hj] at hh
    have hi' : (⟨j.val+1,hj⟩ : Fin d)=i := Fin.ext (by dsimp [j]; omega)
    simpa only [hi'] using hh
  have hd := NeZero.pos d
  have hh := congrFun h (lastIndex d)
  have hlast : d ≤ (lastIndex d).val+1 := by dsimp [lastIndex]; omega
  rw [shift_high _ _ _ hlast,shift_high _ _ _ hlast] at hh
  have hzero : ∑ i, c i*(x i-y i)=0 := by simpa [mul_sub,Finset.sum_sub_distrib] using sub_eq_zero.mpr hh
  have hz : c 0*(x 0-y 0)=0 := by
    rw [←hzero]
    symm
    apply Finset.sum_eq_single 0
    · intro i _ hi; simp [he i hi]
    · simp
  have hp := (mul_eq_zero.mp hz).resolve_left hc
  funext i
  by_cases hi : i=0
  · simpa [hi] using sub_eq_zero.mp hp
  · exact he i hi

noncomputable def transfer (c : V d) (hc : c 0≠0) : V d ≃ₗ[ℝ] V d :=
  LinearEquiv.ofBijective (shift c) ⟨injective_shift c hc,
    (LinearMap.injective_iff_surjective (f := shift c)).mp (injective_shift c hc)⟩

theorem navigate (c : V d) (hc : c 0≠0) (x : V d) (k : ℕ) (i : Fin d)
    (h : i.val+k<d) :
    ((transfer c hc)^k) x i = x ⟨i.val+k,h⟩ := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',LinearEquiv.mul_apply]
    change shift c _ i=_
    have hi : i.val+1<d := by omega
    rw [shift_low _ _ _ hi,ih ⟨i.val+1,hi⟩ (by dsimp; omega)]
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- The solution evaluated at an integer site, as a linear form on its d initial coordinates. -/
noncomputable def eval (c : V d) (hc : c 0≠0) (z : ℤ) : V d →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0).comp ((transfer c hc)^z).toLinearMap

theorem eval_add (c : V d) (hc : c 0≠0) (z : ℤ) (i : Fin d) (x : V d) :
    eval c hc (z+i.val) x=((transfer c hc)^z) x i := by
  change ((transfer c hc)^(z+i.val)) x 0=_
  rw [add_comm,zpow_add,LinearEquiv.mul_apply,zpow_natCast]
  have h := navigate c hc (((transfer c hc)^z) x) i.val 0 (by simp)
  simpa only [Fin.val_zero,zero_add,Fin.eta] using h

theorem eval_recurrence (c : V d) (hc : c 0≠0) (z : ℤ) (x : V d) :
    eval c hc (z+d) x = ∑ i : Fin d, c i*eval c hc (z+i.val) x := by
  have hd := NeZero.pos d
  have ht : z+(d : ℤ)=(z+1)+(lastIndex d).val := by dsimp [lastIndex]; omega
  rw [ht,eval_add,add_comm z 1,zpow_add,zpow_one,LinearEquiv.mul_apply]
  change shift c _ (lastIndex d)=_
  rw [shift_high _ _ _ (by dsimp [lastIndex]; omega)]
  simp_rw [eval_add]

theorem eval_translate (c : V d) (hc : c 0≠0) (z s : ℤ) (x : V d) :
    eval c hc (z+s) x = eval c hc z (((transfer c hc)^s) x) := by
  change ((transfer c hc)^(z+s)) x 0=_
  rw [zpow_add,LinearEquiv.mul_apply]; rfl

end OMA.IntervalWalk.Companion

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped BigOperators ENNReal
open Companion

theorem sum_band_coords {a b : ℕ} (f : ℤ → ℝ) :
    (∑ i : Fin (a+b+1), f ((i.val : ℤ)-a))=∑ j ∈ band a b, f j := by
  apply Finset.sum_bij (fun i _ => (i.val : ℤ)-a)
  · intro i _
    have := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro j hj
    have hh := Finset.mem_Icc.mp hj
    let i : Fin (a+b+1) := ⟨(j+a).toNat,by omega⟩
    exact ⟨i,Finset.mem_univ _,by dsimp [i]; omega⟩
  · intros; rfl

noncomputable def stepCoeffs (p : PMF ℤ) (a b : ℕ) (i : Fin (a+b)) : ℝ :=
  ((if i.val=a then 1 else 0) - (p ((i.val : ℤ)-a)).toReal)/(p b).toReal

variable {a b : ℕ} [NeZero (a+b)]
theorem step_coeff_zero {p : PMF ℤ} (ha : 0<a) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0) :
    stepCoeffs p a b 0≠0 := by
  have hal : 0≠a := by omega
  simp only [stepCoeffs,Fin.val_zero,hal,↓reduceIte,Nat.cast_zero,zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr (ENNReal.toReal_pos hpa (p.apply_ne_top _)).ne')
    (ENNReal.toReal_pos hpb (p.apply_ne_top _)).ne'

theorem eval_harmonic {p : PMF ℤ} (hb : 0<b) (hpb : p b≠0)
    (hc : stepCoeffs p a b 0≠0) (x : ℤ) (v : V (a+b)) :
    eval (stepCoeffs p a b) hc x v =
      ∑ j ∈ band a b, (p j).toReal*eval (stepCoeffs p a b) hc (x+j) v := by
  let H z := eval (stepCoeffs p a b) hc z v
  let idx (i : Fin (a+b)) := (i.val : ℤ)-a
  let w (j : ℤ) := (p j).toReal
  have hwb : w b≠0 := (ENNReal.toReal_pos hpb (p.apply_ne_top _)).ne'
  have hrec := eval_recurrence (stepCoeffs p a b) hc (x-a) v
  change H (x-a+(a+b : ℕ))=∑ i : Fin (a+b), stepCoeffs p a b i*H (x-a+i.val) at hrec
  have hx1 : x-a+(a+b : ℕ)=x+b := by omega
  rw [hx1] at hrec
  have heval : ∀ i : Fin (a+b), x-a+i.val=x+idx i := fun i => by dsimp [idx]; ring
  simp_rw [heval] at hrec
  let i₀ : Fin (a+b) := ⟨a,by omega⟩
  have hdelta : (∑ i : Fin (a+b), (if i.val=a then (1 : ℝ) else 0)*H (x+idx i)) = H x := by
    rw [Finset.sum_eq_single i₀]
    · simp [i₀,idx]
    · intro i _ hi
      have hne : i.val≠a := fun he => hi (Fin.ext he)
      simp [hne]
    · simp
  have hlast : w b*H (x+b) = H x-∑ i : Fin (a+b), w (idx i)*H (x+idx i) := by
    calc
      _ = ∑ i : Fin (a+b), ((if i.val=a then (1 : ℝ) else 0)-w (idx i))*H (x+idx i) := by
        rw [hrec,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change w b * ((((if i.val=a then (1 : ℝ) else 0)-w (idx i))/w b)*_) = _
        field_simp
      _ = _ := by simp only [sub_mul,Finset.sum_sub_distrib,hdelta]
  change H x=∑ j ∈ band a b, w j*H (x+j)
  rw [←sum_band_coords,Fin.sum_univ_castSucc]
  change H x=(∑ i : Fin (a+b), w (idx i)*H (x+idx i)) +
      w ((a+b : ℕ)- (a : ℤ))*H (x+((a+b : ℕ)-(a : ℤ)))
  have he : ((a+b : ℕ) : ℤ)-(a : ℤ)=b := by omega
  rw [he]; linarith only [hlast]

/-- Index the a left and b right rows without placing an interior row in either block. -/
def boundarySite (a : ℕ) (n : ℤ) {d : ℕ} (i : Fin d) : ℤ :=
  if i.val<a then 1-n-a+i.val else n+i.val-a
def boundarySign (a : ℕ) {d : ℕ} (i : Fin d) : ℝ :=
  if i.val<a then -1 else 1

omit [NeZero (a+b)] in
theorem boundary_iff {n : ℕ} (g : ℤ → ℝ) (l r : ℝ) :
    (∀ i : Fin (a+b), g (boundarySite a n i)=(if i.val<a then l else r)) ↔
      (∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), g x=l) ∧
      (∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), g x=r) := by
  constructor
  · intro h
    constructor
    · intro x hx
      let i : Fin (a+b) := ⟨(x-1+n+a).toNat,by have := hx.1; have := hx.2; omega⟩
      have hi : i.val<a := by dsimp [i]; have := hx.1; have := hx.2; omega
      have hh := h i
      simp only [boundarySite,hi,↓reduceIte] at hh
      convert hh using 2
      dsimp [i]; have := hx.1; omega
    · intro x hx
      let i : Fin (a+b) := ⟨(x-n+a).toNat,by have := hx.1; have := hx.2; omega⟩
      have hi : ¬i.val<a := by dsimp [i]; have := hx.1; omega
      have hh := h i
      simp only [boundarySite,hi,↓reduceIte] at hh
      convert hh using 2
      dsimp [i]; have := hx.1; omega
  · rintro ⟨hl,hr⟩ i
    have := i.isLt
    unfold boundarySite
    split_ifs with hi
    · exact hl _ ⟨by omega,by omega⟩
    · exact hr _ ⟨by omega,by omega⟩

end OMA.IntervalWalk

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

namespace OMA.IntervalWalk
open MeasureTheory Set Matrix Equiv
open scoped BigOperators ENNReal
open Companion

section Cayley
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Vanishing of a scalar observation on a full dimension's worth of iterates propagates. -/
theorem linear_sequence_zero (L : E →ₗ[ℝ] E) (obs : E →ₗ[ℝ] ℝ) (v : ℕ → E)
    (hstep : ∀ k, v (k+1)=L (v k))
    (hinit : ∀ k<Module.finrank ℝ E, obs (v k)=0) : ∀ n, obs (v n)=0 := by
  let D := Module.finrank ℝ E
  let P := L.charpoly
  have hc : (∑ i ∈ Finset.range (D+1),P.coeff i • (L^i))=0 := by
    calc
      _ = Polynomial.aeval L P := by
        rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
        simp only [P,LinearMap.charpoly_natDegree,D,Algebra.smul_def]
      _ = 0 := L.aeval_self_charpoly
  have htop : P.coeff D=1 := by
    simpa only [P,D,LinearMap.charpoly_natDegree] using L.charpoly_monic.coeff_natDegree
  have iter (t i : ℕ) : (L^i) (v t)=v (t+i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,←hstep]; rfl
  have hrec (t : ℕ) : (∑ i ∈ Finset.range D,P.coeff i*obs (v (t+i)))+obs (v (t+D))=0 := by
    have he := congrArg (fun A : Module.End ℝ E => obs (A (v t))) hc
    simp only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_sum,map_smul,one_smul,smul_eq_mul,
      LinearMap.zero_apply,map_zero,iter,Finset.sum_range_succ,htop] at he
    exact he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<D
    · exact hinit n hn
    · let t := n-D
      have htn : t+D=n := by dsimp [t]; omega
      have h := hrec t
      have hz : ∑ i ∈ Finset.range D,P.coeff i*obs (v (t+i))=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hil := Finset.mem_range.mp hi
        rw [ih _ (by omega),mul_zero]
      simpa only [hz,zero_add,htn] using h

end Cayley

section Product
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
noncomputable def packedRows (r : I → K → ℝ) (k : I → K) : ℝ := ∏ i, r i (k i)

noncomputable def tensorAdvance (A : I → Matrix K K ℝ) : ((I → K) → ℝ) →ₗ[ℝ] ((I → K) → ℝ) :=
  Matrix.toLin' (fun f g : I → K => ∏ i, A i (f i) (g i))

theorem packed_step (A : I → Matrix K K ℝ) (old new : I → K → ℝ)
    (hr : ∀ i k, new i k=∑ j : K, A i k j*old i j) :
    packedRows new=tensorAdvance A (packedRows old) := by
  classical
  funext f
  change (∏ i : I, new i (f i))=∑ g : I → K, (∏ i, A i (f i) (g i))*(∏ i, old i (g i))
  simp_rw [hr]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact Finset.prod_mul_distrib

end Product

section Rows
variable {d : ℕ} [NeZero d]

noncomputable def detObserve (u : Aug d → ℝ) : ((Fin d → Aug d) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ σ : Perm (Aug d), (((Perm.sign σ : ℤ) : ℝ)*u (σ none)) •
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin d → Aug d => ℝ) (fun i => σ (some i))

omit [NeZero d] in
theorem det_observe_apply (M : Matrix (Aug d) (Aug d) ℝ) :
    M.det=detObserve (M none) (packedRows (fun i => M (some i))) := by
  classical
  rw [←Matrix.det_transpose,Matrix.det_apply']
  simp only [detObserve,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    packedRows,Matrix.transpose_apply,Fintype.prod_option,mul_assoc]

noncomputable def rowAdvance (c : V d) (hc : c 0≠0) (dir : ℤ) : Matrix (Aug d) (Aug d) ℝ :=
  fun k j => match k,j with
    | none,none => 1
    | none,some _ => 0
    | some _,none => 0
    | some k,some j => ((transfer c hc)^dir) (Pi.single k 1) j

def heading (a : ℕ) (i : Fin d) (s : ℤ) : ℤ := if i.val<a then -s else s

omit [NeZero d] in
theorem boundary_move (a : ℕ) (i : Fin d) (n s : ℤ) :
    boundarySite a (n+s) i=boundarySite a n i+heading a i s := by
  unfold boundarySite heading
  split_ifs <;> ring

noncomputable def orbitRows (a : ℕ) (c : V d) (hc : c 0≠0) (n : ℤ) : (Fin d → Aug d) → ℝ :=
  packedRows (fun i => augMatrix a c hc n (some i))

theorem orbit_step (a : ℕ) (c : V d) (hc : c 0≠0) (n s : ℤ) :
    orbitRows a c hc (n+s)=tensorAdvance (fun i => rowAdvance c hc (heading a i s)) (orbitRows a c hc n) := by
  classical
  apply packed_step
  intro i k
  rw [Fintype.sum_option]
  cases k with
  | none => simp [augMatrix,rowAdvance]
  | some k =>
    simp only [augMatrix,rowAdvance,zero_mul,zero_add]
    rw [boundary_move,eval_translate,←linear_coords]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem det_observe_fixed (a : ℕ) (c : V d) (hc : c 0≠0) (n : ℤ) :
    (augMatrix a c hc n).det=detObserve (augMatrix a c hc 0 none) (orbitRows a c hc n) := by
  have hrow : augMatrix a c hc n none=augMatrix a c hc 0 none := by
    funext k; cases k <;> rfl
  rw [det_observe_apply,hrow]
  rfl

theorem det_propagates (a : ℕ) (c : V d) (hc : c 0≠0) (start s : ℤ)
    (h : ∀ j : ℕ, j<(d+1)^d → (augMatrix a c hc (start+(j : ℤ)*s)).det=0) :
    ∀ j : ℕ, (augMatrix a c hc (start+(j : ℤ)*s)).det=0 := by
  classical
  let L := tensorAdvance (fun i : Fin d => rowAdvance c hc (heading a i s))
  let obs := detObserve (augMatrix a c hc 0 none)
  let v (j : ℕ) := orbitRows a c hc (start+(j : ℤ)*s)
  have dim : Module.finrank ℝ ((Fin d → Aug d) → ℝ)=(d+1)^d := by
    simp [Aug]
  have hv (j : ℕ) : v (j+1)=L (v j) := by
    dsimp [v,L]
    convert orbit_step a c hc (start+(j : ℤ)*s) s using 2
    ring
  have hz (j : ℕ) (hj : j<Module.finrank ℝ ((Fin d → Aug d) → ℝ)) : obs (v j)=0 := by
    exact (det_observe_fixed a c hc _).symm.trans (h _ (dim ▸ hj))
  intro j
  exact (det_observe_fixed a c hc _).trans (linear_sequence_zero L obs v hv hz j)

end Rows
end OMA.IntervalWalk

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped BigOperators ENNReal
open Companion

theorem finite_test {a b : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∀ n : ℕ, 0<n → n≤(a+b+1)^(a+b) → harmonicTest p a b n) :
    ∀ n : ℕ, 0<n → harmonicTest p a b n := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  let c := stepCoeffs p a b
  have hc : c 0≠0 := step_coeff_zero ha hpa hpb
  have hl (j : ℕ) (hj : j<(a+b+1)^(a+b)) : (augMatrix a c hc (1+(j : ℤ)*1)).det=0 := by
    have h₀ := (det_iff_test (p:=p) (n:=j+1) (by omega) hb hp hpb hc).2
      (h (j+1) (by omega) (by omega))
    convert h₀ using 3; push_cast; ring
  have hprop := det_propagates a c hc 1 1 hl
  intro n hn
  apply (det_iff_test hn hb hp hpb hc).1
  convert hprop (n-1) using 3; omega

theorem eventual_det_all {a b : ℕ} [NeZero (a+b)] {p : PMF ℤ} (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (hc : stepCoeffs p a b 0≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0)) :
    ∀ x : ℤ, (augMatrix a (stepCoeffs p a b) hc x).det=0 := by
  obtain ⟨N,hN⟩ := h
  intro x
  let D := (a+b+1)^(a+b)
  let start := N+D+x.toNat+1
  let c := stepCoeffs p a b
  have hl (j : ℕ) (hj : j<D) : (augMatrix a c hc ((start : ℤ)+(j : ℤ)*(-1))).det=0 := by
    have hn : 0 < start-j := by dsimp [start]; omega
    have hge : N ≤ start-j := by dsimp [start]; omega
    have ht := (test_iff_fair hn hb hp hpb).2 (hN _ hge)
    have he := (det_iff_test hn hb hp hpb hc).2 ht
    have hsite : (start : ℤ)+(j : ℤ)*(-1)=(start-j : ℕ) := by omega
    rw [hsite]; exact he
  have he := det_propagates a c hc start (-1) hl ((start-x).toNat)
  have hsite : (start : ℤ)+(((start : ℤ)-x).toNat : ℤ)*(-1)=x := by dsimp [start]; omega
  rwa [hsite] at he

theorem eventual_fair_all {a b : ℕ} {p : PMF ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpa : p (-(a : ℤ))≠0) (hpb : p b≠0)
    (h : ∃ N : ℕ, ∀ n≥N, law p (event n 1 0)=law p (event n (-1) 0)) :
    ∀ n : ℕ, 0<n → law p (event n 1 0)=law p (event n (-1) 0) := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  have hc := step_coeff_zero ha hpa hpb
  intro n hn
  apply (test_iff_fair hn hb hp hpb).1
  exact (det_iff_test hn hb hp hpb hc).1 (eventual_det_all hb hp hpb hc h _)

end OMA.IntervalWalk

/-- The integer-shift determinant test in the proposed reduction of MathOverflow 195198. -/
theorem OMA.IntervalWalk.reduction_H2 : OMA.R_mo_195198_R1.H2 := by
  intro p a b ha hb hp hpa hpb
  exact OMA.IntervalWalk.finite_test ha hb hp hpa hpb

theorem OMA.solution : OMA.R_mo_195198_R1.H2 := OMA.IntervalWalk.reduction_H2

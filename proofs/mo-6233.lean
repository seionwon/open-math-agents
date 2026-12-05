import OMAStatements.S_mo_6233
import Mathlib

-- Credit: @seionwon
open MeasureTheory Set Filter Metric OMA.S_mo_6233
open scoped ENNReal Topology Pointwise
noncomputable section
namespace OMA.P_mo_6233

open BoxIntegral.unitPartition

private def energy {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i)^2
private def cone (n k : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {v | energy v < 1 ∧ k ≤ above (x^2*energy v) (fun i => (v i)^2)}

private def good {n : ℕ} (k : ℕ) (x : ℝ) (m : ℕ) (z : Fin n → ℤ) : Prop :=
  upperEnergy m z < 1 ∧ k ≤ above (x^2*upperEnergy m z) (lowerEnergy m z)

private def tile {n : ℕ} (k : ℕ) (x : ℝ) (m : ℕ) (z : Fin n → ℤ) :
    Set (Fin n → ℝ) := by
  classical
  exact if good k x m z then (box (m+1) z : Set _) else ∅

private theorem mesh_pos (m : ℕ) : 0 < mesh m := by unfold mesh; positivity

private theorem corner_error {n m : ℕ} {z : Fin n → ℤ} {v : Fin n → ℝ}
    (h : v ∈ box (m+1) z) (i : Fin n) :
    |corner m z i - v i| ≤ mesh m := by
  have ht := mem_box_iff.mp h i
  unfold corner mesh
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2), add_div]
  linarith [ht.1]

private theorem energy_bounds {n m : ℕ} {z : Fin n → ℤ} {v : Fin n → ℝ}
    (h : v ∈ box (m+1) z) :
    (∀ i, lowerEnergy m z i ≤ (v i)^2) ∧ energy v ≤ upperEnergy m z := by
  have hp := (mesh_pos m).le
  have hd (i : Fin n) := (abs_sub_abs_le_abs_sub (corner m z i) (v i)).trans (corner_error h i)
  have he (i : Fin n) : |v i| - |corner m z i| ≤ mesh m := by
    calc |v i| - |corner m z i| ≤ |v i - corner m z i| := abs_sub_abs_le_abs_sub _ _
         _ ≤ mesh m := by simpa [abs_sub_comm] using corner_error h i
  constructor
  · intro i
    have hl : max 0 (|corner m z i|-mesh m) ≤ |v i| := max_le (abs_nonneg _) (by linarith [hd i])
    unfold lowerEnergy
    calc _ ≤ |v i|^2 := pow_le_pow_left₀ (le_max_left _ _) hl 2
         _ = _ := sq_abs _
  · apply Finset.sum_le_sum
    intro i _
    calc (v i)^2 = |v i|^2 := (sq_abs _).symm
         _ ≤ (|corner m z i|+mesh m)^2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith [he i]) _

private theorem tile_subset {n k m : ℕ} {x : ℝ} (z : Fin n → ℤ) :
    tile k x m z ⊆ cone n k x := by
  classical
  unfold tile
  split_ifs with hg
  · intro v hv
    obtain ⟨hl,hu⟩ := energy_bounds hv
    refine ⟨hu.trans_lt hg.1, hg.2.trans (Finset.card_le_card ?_)⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hu (sq_nonneg x)) ((Finset.mem_filter.mp hi).2.trans_le (hl i))⟩
  · exact empty_subset _

private theorem mesh_lim : Tendsto mesh atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => 1 / ((m+1 : ℕ) : ℝ)) atTop (𝓝 0)
  simpa [one_div,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))

private theorem corner_lim {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun m => corner m (index (m+1) v) i) atTop (𝓝 (v i)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) mesh_lim
  rw [Real.dist_eq]
  exact corner_error (mem_box_iff_index.mpr rfl) i

private theorem upper_lim {n : ℕ} (v : Fin n → ℝ) :
    Tendsto (fun m => upperEnergy m (index (m+1) v)) atTop (𝓝 (energy v)) := by
  unfold upperEnergy energy
  apply tendsto_finsetSum
  intro i _
  simpa only [add_zero,sq_abs] using (((corner_lim v i).abs.add mesh_lim).pow 2)

private theorem lower_lim {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun m => lowerEnergy m (index (m+1) v) i) atTop (𝓝 ((v i)^2)) := by
  simpa [lowerEnergy, max_eq_right (abs_nonneg (v i))] using
    ((tendsto_const_nhds (x := (0:ℝ))).max ((corner_lim v i).abs.sub mesh_lim)).pow 2

private theorem eventually_tile {n k : ℕ} {x : ℝ} {v : Fin n → ℝ}
    (h : v ∈ cone n k x) : ∀ᶠ m in atTop, good k x m (index (m+1) v) := by
  classical
  let s := Finset.univ.filter (fun i => x^2*energy v < (v i)^2)
  have h₁ := (upper_lim v).eventually_lt_const h.1
  have h₂ : ∀ᶠ m : ℕ in atTop, ∀ i ∈ s,
      x^2*upperEnergy m (index (m+1) v) < lowerEnergy m (index (m+1) v) i :=
    s.eventually_all.mpr fun i hi =>
      (tendsto_const_nhds.mul (upper_lim v)).eventually_lt (lower_lim v i) (Finset.mem_filter.mp hi).2
  filter_upwards [h₁,h₂] with m hm hmi
  refine ⟨hm, h.2.trans (Finset.card_le_card ?_)⟩
  exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi i hi⟩


private def cube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Icc (-1:ℝ) 1

private theorem cube_compact (n : ℕ) : IsCompact (cube n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem cone_cube {n k : ℕ} {x : ℝ} : cone n k x ⊆ cube n := by
  intro v hv i _
  have h : (v i)^2 ≤ energy v := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hi := h.trans_lt hv.1
  constructor <;> nlinarith [sq_nonneg (v i+1),sq_nonneg (v i-1)]

private theorem tile_measurable {n k m : ℕ} {x : ℝ} (z : Fin n → ℤ) :
    MeasurableSet (tile k x m z) := by
  unfold tile
  split_ifs
  · exact (box (m+1) z).measurableSet_coe
  · exact MeasurableSet.empty

private theorem tile_volume (n k m : ℕ) (x : ℝ) :
    volume.real (⋃ z : Fin n → ℤ, tile k x m z) = gridMass n k x m := by
  classical
  let cells := tile (n:=n) k x m
  have h (z : Fin n → ℤ) : cells z ⊆ box (m+1) z := by
    dsimp [cells,tile]
    split_ifs <;> simp
  have hd : Pairwise (fun z w => Disjoint (cells z) (cells w)) :=
    fun z w hzw => (BoxIntegral.unitPartition.disjoint.mp hzw).mono (h z) (h w)
  unfold Measure.real gridMass
  rw [measure_iUnion hd (fun z => tile_measurable z)]
  congr 1
  apply tsum_congr
  intro z
  change volume (tile k x m z) = _
  unfold tile good
  split_ifs <;> simp [volume_box]

private theorem grid_lim (n k : ℕ) (x : ℝ) :
    Tendsto (gridMass n k x) atTop (𝓝 (volume.real (cone n k x))) := by
  classical
  let cells (m : ℕ) := ⋃ z : Fin n → ℤ, tile k x m z
  have hsub (m : ℕ) : cells m ⊆ cone n k x := iUnion_subset fun z => tile_subset z
  have hlim (v : Fin n → ℝ) : ∀ᶠ m in atTop, v ∈ cells m ↔ v ∈ cone n k x := by
    by_cases h : v ∈ cone n k x
    · filter_upwards [eventually_tile h] with m hm
      refine ⟨fun _ => h, fun _ => mem_iUnion.mpr ⟨index (m+1) v, ?_⟩⟩
      simpa [tile,hm] using (mem_box_iff_index.mpr rfl : v ∈ box (m+1) (index (m+1) v))
    · exact Eventually.of_forall fun m => ⟨fun hv => hsub m hv, fun hv => (h hv).elim⟩
  have hc := (cube_compact n).measure_lt_top (μ := volume)
  have hmeas := tendsto_measure_of_tendsto_indicator atTop
    (fun m => MeasurableSet.iUnion fun z => tile_measurable (k:=k) (x:=x) (m:=m) z)
    (cube_compact n).measurableSet hc.ne
    (Eventually.of_forall fun m => (hsub m).trans cone_cube) hlim
  have hfin : volume (cone n k x) ≠ ⊤ := (lt_of_le_of_lt (measure_mono cone_cube) hc).ne
  have hr := (ENNReal.continuousAt_toReal hfin).tendsto.comp hmeas
  change Tendsto (gridMass n k x) atTop (𝓝 (volume (cone n k x)).toReal)
  apply hr.congr
  intro m
  exact tile_volume n k m x


private theorem count_meas {α : Type*} [MeasurableSpace α] {n : ℕ} {a : α → ℝ}
    {f : Fin n → α → ℝ} (ha : Measurable a) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun y => above (a y) (fun i => f i y)) := by
  classical
  simp only [above, Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt ha (hf i)) measurable_const measurable_const

private theorem cone_meas (n k : ℕ) (x : ℝ) : MeasurableSet (cone n k x) := by
  have he : Measurable (energy (n:=n)) := by unfold energy; fun_prop
  exact (measurableSet_lt he measurable_const).inter
    (measurableSet_le measurable_const (count_meas (measurable_const.mul he) (fun i => (measurable_pi_apply i).pow_const 2)))

private def cap (n k : ℕ) (x : ℝ) : Set (UnitSphere n) :=
  {u | k ≤ above (x^2) (fun i => ((u : Vec n) i)^2)}

private theorem cap_meas (n k : ℕ) (x : ℝ) : MeasurableSet (cap n k x) := by
  apply measurableSet_le measurable_const
  apply count_meas measurable_const
  intro i
  exact (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).pow 2).measurable

private theorem radial_count {n : ℕ} (u : UnitSphere n) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    above (x^2*‖r • (u : Vec n)‖ ^ 2) (fun i => ((r • (u : Vec n)) i)^2) =
    above (x^2) (fun i => ((u : Vec n) i)^2) := by
  unfold above
  congr 1
  apply Finset.filter_congr
  intro i _
  have hu := mem_sphere_zero_iff_norm.mp u.property
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one,
    PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [mul_comm (x^2), mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)]

private theorem cone_identity {n k : ℕ} (hk : 0 < k) (x : ℝ) :
    Ioo (0:ℝ) 1 • ((Subtype.val : UnitSphere n → Vec n) '' cap n k x) =
      WithLp.ofLp ⁻¹' cone n k x := by
  ext v
  change _ ↔ energy (WithLp.ofLp v) < 1 ∧ _
  have en (w : Vec n) : energy (WithLp.ofLp w) = ‖w‖^2 := (EuclideanSpace.real_norm_sq_eq w).symm
  simp only [en]
  constructor
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    have hn : ‖(u : Vec n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    refine ⟨?_, ?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
      nlinarith [hr.1,hr.2,sq_nonneg (1-r),mul_pos hr.1 (sub_pos.mpr hr.2)]
    · change k ≤ above (x^2*‖r • (u : Vec n)‖^2) (fun i => ((r • (u : Vec n)) i)^2)
      rwa [radial_count u hr.1 x]
  · rintro ⟨hv,hc⟩
    have hn : 0 < ‖v‖ := by
      by_contra! h
      have hz : v = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg v))
      subst v
      simp [above] at hc
      omega
    let u : UnitSphere n := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])⟩
    have hu : ‖v‖ • (u : Vec n) = v := by simp [u, smul_smul, hn.ne']
    have hcap : u ∈ cap n k x := by
      change k ≤ above (x^2) (fun i => ((u : Vec n) i)^2)
      rw [← radial_count u hn x, hu]
      exact hc
    exact ⟨‖v‖,⟨hn,by nlinarith [sq_nonneg (‖v‖-1)]⟩,u,⟨u,hcap,rfl⟩,hu⟩

private theorem cone_zero_preimage (n : ℕ) (x : ℝ) :
    WithLp.ofLp ⁻¹' cone n 0 x = ball (0 : Vec n) 1 := by
  ext v
  change energy (WithLp.ofLp v) < 1 ∧ _ ↔ _
  rw [show energy (WithLp.ofLp v) = ‖v‖^2 from (EuclideanSpace.real_norm_sq_eq v).symm,
      mem_ball_zero_iff]
  simp only [Nat.zero_le,and_true]
  constructor <;> intro h <;> nlinarith [norm_nonneg v,sq_nonneg (‖v‖-1),
    mul_self_nonneg ‖v‖,mul_nonneg (norm_nonneg v) (show 0 ≤ (1:ℝ) by norm_num)]


/-- A deterministic lattice formula for the entire CDF, at every admissible
dimension, rank and threshold, including both endpoints. -/
theorem latticeCDF (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) (_hkn : k ≤ n)
    (x : ℝ) (_hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun m => 1 - gridMass n k x m / gridMass n 0 x m) atTop
      (𝓝 (sphericalCDF n k x)) := by
  have hvol (j : ℕ) := (PiLp.volume_preserving_ofLp (Fin n)).measureReal_preimage
    (cone_meas n j x).nullMeasurableSet
  have hball : volume.real (cone n 0 x) = volume.real (ball (0 : Vec n) 1) := by
    rw [← hvol 0, cone_zero_preimage]
  have hb : volume.real (ball (0 : Vec n) 1) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ball_lt_top.ne)).mpr (measure_ball_pos volume _ one_pos).ne'
  have hc : (volume : Measure (Vec n)).toSphere.real (cap n k x) =
      n * volume.real (cone n k x) := by
    rw [← hvol k, ← cone_identity hk x, measureReal_def,
      Measure.toSphere_apply' _ (cap_meas n k x)]
    simp [measureReal_def]
  have hu : (volume : Measure (Vec n)).toSphere.real univ =
      n * volume.real (ball (0 : Vec n) 1) := by
    simp [Measure.toSphere_real_apply_univ]
  have hs : {u : UnitSphere n | above (x^2) (fun i => ((u : Vec n) i)^2) < k} = (cap n k x)ᶜ := by
    ext u
    simp [cap]
  have hprob : sphericalCDF n k x = 1-volume.real (cone n k x)/volume.real (cone n 0 x) := by
    dsimp only [sphericalCDF]
    rw [hs,measureReal_compl (cap_meas n k x),hu,hc,hball]
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [hprob]
  exact tendsto_const_nhds.sub ((grid_lim n k x).div (grid_lim n 0 x) (hball ▸ hb))

end OMA.P_mo_6233

theorem OMA.solution : type_of% @OMA.S_mo_6233.main := OMA.P_mo_6233.latticeCDF

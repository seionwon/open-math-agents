import OMAStatements.S_mo_488780

/-! Reduction of MO 488780. Credit: @seionwon. Arbitrary polygonal vertices can be rounded to the expanding dyadic grids. Development bounds length from below, and a one-dimensional calibration computes every real-axis distance. -/

open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
open OMA.S_mo_488780
namespace OMA.R_mo_488780_R1


theorem chord_ends (p q : ℂ) : chord p q 0 = p ∧ chord p q 1 = q := by simp [chord]

theorem chord_smooth (p q : ℂ) : ContDiff ℝ 1 (chord p q) := by
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)

theorem chord_deriv (p q : ℂ) (t : ℝ) : deriv (chord p q) t = q-p := by
  apply HasDerivAt.deriv
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  change HasDerivAt (fun x : ℝ => p + (x:ℂ)*(q-p)) (q-p) t
  have hh := ((h.mul_const (q-p)).const_add p)
  rw [one_mul] at hh
  exact hh

theorem cost_chord_realizes (s : ℂ → ℂ → ℝ) (p q : ℂ) :
    PathCost s p q (arcCost s (chord p q)) := by
  have h := PathCost.cons (speed := s) (chord p q) (chord_smooth p q)
    (PathCost.nil (speed := s) (chord p q 1))
  simpa only [(chord_ends p q).1, (chord_ends p q).2, add_zero] using h

theorem path_triangle {s : ℂ → ℂ → ℝ} {p q r : ℂ} {a b : ℝ≥0∞}
    (ha : PathCost s p q a) (hb : PathCost s q r b) : PathCost s p r (a+b) := by
  induction ha with
  | nil => simpa using hb
  | cons γ hγ _ ih =>
    rw [add_assoc]
    exact PathCost.cons γ hγ (ih hb)

theorem calibration_arc (W : ℂ → ℝ) (w : ℝ → ℝ) (hW : Continuous W) (hw : Continuous w)
    (proj : ∀ z : ℂ, |w z.re| ≤ W z) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) :
    ENNReal.ofReal |(∫ t in (0:ℝ)..(γ 1).re, w t) - (∫ t in (0:ℝ)..(γ 0).re, w t)| ≤
      arcCost (fun z v => W z * ‖v‖) γ := by
  let P := fun x : ℝ => ∫ t in (0:ℝ)..x, w t
  have der (t : ℝ) : HasDerivAt (fun t => P (γ t).re) (w (γ t).re * (deriv γ t).re) t := by
    have hr : HasDerivAt (fun t => (γ t).re) (deriv γ t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by norm_num) t).hasDerivAt
    exact (hw.integral_hasStrictDerivAt 0 (γ t).re).hasDerivAt.comp t hr
  have hc : Continuous (fun t => w (γ t).re * (deriv γ t).re) :=
    (hw.comp (Complex.continuous_re.comp hγ.continuous)).mul
      (Complex.continuous_re.comp (hγ.continuous_deriv (by norm_num)))
  have hv : Continuous (fun t => W (γ t) * ‖deriv γ t‖) :=
    (hW.comp hγ.continuous).mul (hγ.continuous_deriv (by norm_num)).norm
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => der t) (hc.intervalIntegrable _ _)
  change ENNReal.ofReal |P (γ 1).re - P (γ 0).re| ≤ _
  rw [← he, arcCost]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ) ≤ 1))
  apply intervalIntegral.integral_mono_on (by norm_num) (hc.abs.intervalIntegrable _ _)
    (hv.intervalIntegrable _ _)
  intro t _
  rw [abs_mul]
  exact mul_le_mul (proj _) (Complex.abs_re_le_norm _) (abs_nonneg _) (le_trans (abs_nonneg _) (proj _))

theorem calibration_lower (W : ℂ → ℝ) (w : ℝ → ℝ) (hW : Continuous W) (hw : Continuous w)
    (proj : ∀ z : ℂ, |w z.re| ≤ W z) (p q : ℂ) :
    ENNReal.ofReal |(∫ t in (0:ℝ)..q.re, w t) - (∫ t in (0:ℝ)..p.re, w t)| ≤
      pathDistance (fun z v => W z * ‖v‖) p q := by
  let P := fun z : ℂ => ∫ t in (0:ℝ)..z.re, w t
  apply le_sInf
  intro c hc
  change PathCost _ p q c at hc
  induction hc with
  | nil => simp
  | @cons q c γ hs rest ih =>
    have ht : |P q - P (γ 0)| ≤ |P (γ 1) - P (γ 0)| + |P q - P (γ 1)| := by
      rw [add_comm]
      exact abs_sub_le _ _ _
    calc ENNReal.ofReal |P q - P (γ 0)| ≤
         ENNReal.ofReal (|P (γ 1) - P (γ 0)| + |P q - P (γ 1)|) := ENNReal.ofReal_le_ofReal ht
         _ = _ + _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
         _ ≤ _ := add_le_add (calibration_arc W w hW hw proj γ hs) ih

theorem real_projection (z : ℂ) : |z.re^2-1| ≤ ‖z^2-1‖ := by
  rw [show z.re^2-1=(z.re-1)*(z.re+1) by ring, abs_mul,
    show z^2-1=(z-1)*(z+1) by ring, norm_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (norm_nonneg _)
  · simpa using Complex.abs_re_le_norm (z-1)
  · simpa using Complex.abs_re_le_norm (z+1)



theorem polygon_realizes (s : ℂ → ℂ → ℝ) (points : List ℂ) (p q : ℂ) :
    PathCost s p q (routeCost (fun u v => arcCost s (chord u v)) p points q) := by
  induction points generalizing p with
  | nil => exact cost_chord_realizes s p q
  | cons a t ih => exact path_triangle (cost_chord_realizes s p a) (ih a)

theorem distance_le_grid (g : Tensor) (k : ℕ) (p q : ℂ) :
    pathDistance (tensorSpeed g) p q ≤ gridDistance g k p q := by
  apply le_iInf
  intro points
  exact sInf_le (polygon_realizes _ points.val p q)

theorem grid_succ {k : ℕ} {z : ℂ} (hz : gridPoint k z) : gridPoint (k+1) z := by
  obtain ⟨a,b,ha,hb,hr,hi⟩ := hz
  refine ⟨2*a, 2*b, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<2), pow_succ]
    push_cast
    have h : (0:ℤ) ≤ 2^k := by positivity
    nlinarith
  · rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<2), pow_succ]
    push_cast
    have h : (0:ℤ) ≤ 2^k := by positivity
    nlinarith
  · rw [hr, pow_succ]
    push_cast
    field_simp
  · rw [hi, pow_succ]
    push_cast
    field_simp

theorem grid_antitone (g : Tensor) (p q : ℂ) : Antitone (fun k => gridDistance g k p q) := by
  apply antitone_nat_of_succ_le
  intro k
  apply le_iInf
  intro v
  exact iInf_le_of_le (⟨v.val, fun z hz => grid_succ (v.property z hz)⟩ :
    {xs : List ℂ // ∀ z ∈ xs, gridPoint (k+1) z}) le_rfl



theorem real_chord_cost (a b : ℝ) :
    arcCost cubicSpeed (chord (a:ℂ) (b:ℂ)) =
      ENNReal.ofReal |(∫ t in (0:ℝ)..b, |t^2-1|) - (∫ t in (0:ℝ)..a, |t^2-1|)| := by
  let w := fun x : ℝ => |x^2-1|
  let P := fun x : ℝ => ∫ t in (0:ℝ)..x, w t
  let u := fun t : ℝ => a+t*(b-a)
  have hu (t : ℝ) : HasDerivAt u (b-a) t := by
    simpa only [u, id_eq, one_mul] using (((hasDerivAt_id t).mul_const (b-a)).const_add a)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hc : Continuous (fun t => w (u t)) := hw.comp (by dsimp [u]; fun_prop)
  have der (t : ℝ) : HasDerivAt (fun t => P (u t)) (w (u t)*(b-a)) t :=
    (hw.integral_hasStrictDerivAt 0 (u t)).hasDerivAt.comp t (hu t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => der t) ((hc.mul continuous_const).intervalIntegrable _ _)
  have hu0 : u 0 = a := by simp [u]
  have hu1 : u 1 = b := by simp [u]
  rw [hu0,hu1] at he
  change _ = ENNReal.ofReal |P b - P a|
  rw [← he, intervalIntegral.integral_mul_const, abs_mul]
  have hn : 0 ≤ ∫ t in (0:ℝ)..1, w (u t) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)
  rw [abs_of_nonneg hn, ← intervalIntegral.integral_mul_const]
  unfold arcCost
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have hh : chord (a:ℂ) (b:ℂ) t = (u t : ℂ) := by simp [chord,u]
  change cubicSpeed _ _ = w (u t) * |b-a|
  rw [chord_deriv, hh]
  unfold cubicSpeed
  have hfirst : (u t : ℂ)^2 - 1 = ((u t^2-1 : ℝ):ℂ) := by push_cast; rfl
  have hsecond : (b:ℂ)-(a:ℂ) = ((b-a:ℝ):ℂ) := by push_cast; rfl
  rw [hfirst,hsecond,Complex.norm_real,Complex.norm_real]
  rfl

theorem cubic_real_distance (a b : ℝ) : pathDistance cubicSpeed (a:ℂ) (b:ℂ) =
      ENNReal.ofReal |(∫ t in (0:ℝ)..b, |t^2-1|) - (∫ t in (0:ℝ)..a, |t^2-1|)| := by
  apply le_antisymm
  · rw [← real_chord_cost]
    exact sInf_le (cost_chord_realizes _ _ _)
  · have h := calibration_lower (fun z : ℂ => ‖z^2-1‖) (fun x : ℝ => |x^2-1|)
      (by fun_prop) (by fun_prop) (fun z => by simpa only [abs_abs] using real_projection z) (a:ℂ) (b:ℂ)
    exact h



theorem continuous_chord_cost (g : Tensor) (hg : regularOffFinite g) :
    Continuous (fun p : ℂ × ℂ => arcCost (tensorSpeed g) (chord p.1 p.2)) := by
  have h1 := hg.1
  have h2 := hg.2.1
  have h3 := hg.2.2.1
  simp only [arcCost, chord_deriv]
  apply ENNReal.continuous_ofReal.comp
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry tensorSpeed form chord
  fun_prop (disch := assumption)

theorem dyadic_coordinate (x : ℝ) :
    (Tendsto (fun k : ℕ => (⌊x*2^k⌋ : ℝ)/2^k) atTop (𝓝 x)) ∧
    ∀ᶠ k : ℕ in atTop, |⌊x*2^k⌋| ≤ ((k:ℤ)+1)*2^k := by
  have hpos (k : ℕ) : (0:ℝ) < 2^k := by positivity
  have hi : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lo (k : ℕ) : x-(1/2:ℝ)^k ≤ (⌊x*2^k⌋:ℝ)/2^k := by
    rw [one_div,inv_pow, le_div_iff₀ (hpos k), sub_mul, inv_mul_cancel₀ (hpos k).ne']
    linarith [Int.lt_floor_add_one (x*2^k)]
  have up (k : ℕ) : (⌊x*2^k⌋:ℝ)/2^k ≤ x := (div_le_iff₀ (hpos k)).2 (Int.floor_le _)
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hi)
      tendsto_const_nhds lo up
  obtain ⟨N,hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with k hk
  have hNk : (N:ℝ) ≤ k := by exact_mod_cast hk
  have down : -(k:ℝ) ≤ x := by linarith [neg_abs_le x]
  have top : x ≤ (k:ℝ) := by linarith [le_abs_self x]
  have flo := Int.floor_le (x*2^k)
  have flo' := Int.lt_floor_add_one (x*2^k)
  have one : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have top' := mul_le_mul_of_nonneg_right top (hpos k).le
  have down' := mul_le_mul_of_nonneg_right down (hpos k).le
  have bound : |(⌊x*2^k⌋:ℝ)| ≤ ((k:ℝ)+1)*2^k := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  exact_mod_cast bound

theorem exists_grid_approximations (z : ℂ) :
    ∃ f : ℕ → ℂ, Tendsto f atTop (𝓝 z) ∧ ∀ᶠ k in atTop, gridPoint k (f k) := by
  obtain ⟨hR,hre⟩ := dyadic_coordinate z.re
  obtain ⟨hI,him⟩ := dyadic_coordinate z.im
  let f := fun k : ℕ => Complex.ofReal ((⌊z.re*2^k⌋:ℝ)/2^k) + Complex.ofReal ((⌊z.im*2^k⌋:ℝ)/2^k)*Complex.I
  refine ⟨f, ?_, ?_⟩
  · have h := (Complex.continuous_ofReal.tendsto _ |>.comp hR).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp hI).mul_const Complex.I)
    convert h using 1 <;> simp [f,Complex.re_add_im]
  · filter_upwards [hre,him] with k hr hi
    refine ⟨⌊z.re*2^k⌋,⌊z.im*2^k⌋,hr,hi,?_,?_⟩ <;> simp only [f,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]

theorem round_route_tendsto (g : Tensor) (hg : regularOffFinite g) (u : ℕ → ℂ → ℂ)
    (hu : ∀ z, Tendsto (fun k => u k z) atTop (𝓝 z)) (xs : List ℂ)
    {a b : ℕ → ℂ} {p q : ℂ} (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q)) :
    Tendsto (fun k => routeCost (fun x y => arcCost (tensorSpeed g) (chord x y))
       (a k) (xs.map (u k)) (b k)) atTop
       (𝓝 (routeCost (fun x y => arcCost (tensorSpeed g) (chord x y)) p xs q)) := by
  have single {v w : ℕ → ℂ} {s t : ℂ} (hv : Tendsto v atTop (𝓝 s)) (hw : Tendsto w atTop (𝓝 t)) :
      Tendsto (fun k => arcCost (tensorSpeed g) (chord (v k) (w k))) atTop
        (𝓝 (arcCost (tensorSpeed g) (chord s t))) :=
    by
      have hprod : Tendsto (fun k => (v k,w k)) atTop (𝓝 (s,t)) := hv.prodMk_nhds hw
      have hh := ((continuous_chord_cost g hg).tendsto (s,t)).comp hprod
      exact hh
  induction xs generalizing a p with
  | nil => simpa only [List.map_nil,routeCost] using single ha hb
  | cons c cs ih =>
    simp only [List.map_cons,routeCost]
    exact (single ha (hu c)).add (ih (hu c))

theorem all_polygon_bound (g : Tensor) (hg : regularOffFinite g) (xs : List ℂ) (p q : ℂ) :
    (⨅ k, gridDistance g k p q) ≤ routeCost (fun x y => arcCost (tensorSpeed g) (chord x y)) p xs q := by
  choose u hu hgrid using exists_grid_approximations
  let f := fun k : ℕ => fun z : ℂ => u z k
  have ev (ys : List ℂ) : ∀ᶠ k in atTop, ∀ z ∈ ys, gridPoint k (f k z) := by
    induction ys with
    | nil => simp
    | cons c cs ih =>
      filter_upwards [hgrid c,ih] with k hc hcs z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hc
      · exact hcs z hz
  apply ge_of_tendsto (round_route_tendsto g hg f hu xs (a:=fun _ => p) (b:=fun _ => q)
    tendsto_const_nhds tendsto_const_nhds)
  filter_upwards [ev xs] with k hk
  apply (iInf_le (fun k => gridDistance g k p q) k).trans
  apply iInf_le_of_le (⟨xs.map (f k), ?_⟩ : {ys : List ℂ // ∀ z ∈ ys, gridPoint k z}) le_rfl
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact hk y hy



theorem developed_arc (γ : ℝ → ℂ) (h : ContDiff ℝ 1 γ) :
    edist (F (γ 0)) (F (γ 1)) ≤ arcCost cubicSpeed γ := by
  let v := fun t : ℝ => (γ t^2-1)*deriv γ t
  have hd (t : ℝ) : HasDerivAt (fun t => F (γ t)) (v t) t := by
    have d := (h.differentiable (by norm_num) t).hasDerivAt
    have dd := ((d.pow 3).div_const 3).sub d
    have hr : (↑(3:ℕ):ℂ) * γ t^(3-1:ℕ) * deriv γ t / 3 - deriv γ t = v t := by
      dsimp [v]
      ring
    rw [hr] at dd
    exact dd
  have hc : Continuous v := ((h.continuous.pow 2).sub continuous_const).mul (h.continuous_deriv (by norm_num))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [edist_dist, dist_eq_norm, norm_sub_rev, ← he, arcCost]
  apply ENNReal.ofReal_le_ofReal
  convert intervalIntegral.norm_integral_le_integral_norm (f := v) (μ := volume)
    (by norm_num : (0:ℝ) ≤ 1) using 1
  simp only [v,cubicSpeed,norm_mul]

theorem developed_lower (p q : ℂ) : edist (F p) (F q) ≤ pathDistance cubicSpeed p q := by
  apply le_sInf
  intro c hc
  change PathCost _ p q c at hc
  induction hc with
  | nil => simp
  | @cons q c γ h _ ih =>
    exact (edist_triangle _ (F (γ 1)) _).trans (add_le_add (developed_arc γ h) ih)



/-- Local polygonal approximation of a single smooth arc, with unrestricted vertices. -/
def H1 : Prop := ∀ g : Tensor, regularOffFinite g → ∀ γ : ℝ → ℂ, ContDiff ℝ 1 γ →
  (⨅ xs : List ℂ, routeCost (fun a b => arcCost (tensorSpeed g) (chord a b)) (γ 0) xs (γ 1))
    ≤ arcCost (tensorSpeed g) γ

/-- Lift a chord through its one or two designated half-plane charts. -/
def H2 : Prop := ∀ p q : ℂ, visible p q →
  PathCost cubicSpeed p q (edist (F p) (F q))

/-- A shortest path splits at each of the two ramification points at most once.
    Each intervening subpath has visible endpoints. -/
def H3 : Prop := ∀ p q : ℂ, ∃ xs ∈ ([[],[-1],[1],[-1,1],[1,-1]] : List (List ℂ)),
  ((p :: xs) ++ [q]).IsChain visible ∧
  routeCost (pathDistance cubicSpeed) p xs q ≤ pathDistance cubicSpeed p q

theorem route_append (e : ℂ → ℂ → ℝ≥0∞) (p q z : ℂ) (xs ys : List ℂ) :
    routeCost e p (xs ++ q :: ys) z = routeCost e p xs q + routeCost e q ys z := by
  induction xs generalizing p with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append,routeCost,ih,add_assoc]

theorem polygon_triangle (e : ℂ → ℂ → ℝ≥0∞) (p q z : ℂ) :
    (⨅ xs : List ℂ, routeCost e p xs z) ≤
      (⨅ xs : List ℂ, routeCost e p xs q) + (⨅ ys : List ℂ, routeCost e q ys z) := by
  apply ENNReal.le_iInf_add_iInf
  intro xs ys
  rw [← route_append]
  exact iInf_le _ _

theorem distance_triangle (s : ℂ → ℂ → ℝ) (p q z : ℂ) :
    pathDistance s p z ≤ pathDistance s p q + pathDistance s q z := by
  simp only [pathDistance,sInf_eq_iInf]
  apply ENNReal.le_iInf₂_add_iInf₂
  intro a ha b hb
  exact iInf₂_le_of_le (a+b) (path_triangle ha hb) le_rfl

theorem grid_limit (h : H1) (g : Tensor) (hg : regularOffFinite g) (p q : ℂ) :
    (⨅ k, gridDistance g k p q) = pathDistance (tensorSpeed g) p q := by
  let e := fun x y => arcCost (tensorSpeed g) (chord x y)
  apply le_antisymm _ (le_iInf (fun k => distance_le_grid g k p q))
  apply (le_iInf (fun xs => all_polygon_bound g hg xs p q)).trans
  apply le_sInf
  intro c hc
  change PathCost _ p q c at hc
  induction hc with
  | nil p =>
    apply iInf_le_of_le ([] : List ℂ)
    simp [routeCost,arcCost,chord_deriv,tensorSpeed,form]
  | @cons q c γ hs _ ih =>
    exact (polygon_triangle e (γ 0) (γ 1) q).trans (add_le_add (h g hg γ hs) ih)

theorem through_edges (h : H2) (p q : ℂ) (xs : List ℂ) : pathDistance cubicSpeed p q ≤ routeCost edge p xs q := by
  have single (x y : ℂ) : pathDistance cubicSpeed x y ≤ edge x y := by
    by_cases hv : visible x y
    · rw [edge, if_pos hv]
      exact sInf_le (h x y hv)
    · simp [edge,hv]
  induction xs generalizing p with
  | nil => exact single p q
  | cons a t ih => exact (distance_triangle _ p a q).trans (add_le_add (single p a) (ih a))

theorem visible_lower (p q : ℂ) (xs : List ℂ) (hc : ((p::xs)++[q]).IsChain visible) :
    routeCost edge p xs q ≤ routeCost (pathDistance cubicSpeed) p xs q := by
  have single (x y : ℂ) (h : visible x y) : edge x y ≤ pathDistance cubicSpeed x y := by
    simpa [edge,h] using developed_lower x y
  induction xs generalizing p with
  | nil => exact single p q (List.isChain_pair.mp hc)
  | cons a t ih =>
    obtain ⟨h,hr⟩ := List.isChain_cons_cons.mp hc
    exact add_le_add (single p a h) (ih a hr)

theorem choose_branch_route (p q : ℂ) (xs : List ℂ)
    (hx : xs ∈ ([[],[-1],[1],[-1,1],[1,-1]] : List (List ℂ))) :
    cubicAnswer p q ≤ routeCost edge p xs q := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [cubicAnswer]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_488780.main := by
  intro h1 h2 h3
  constructor
  · intro g hg p q
    have ha := grid_antitone g p q
    exact ⟨ha, grid_limit h1 g hg p q ▸ tendsto_atTop_iInf ha⟩
  · intro p q
    obtain ⟨xs,hx,hc,hl⟩ := h3 p q
    apply le_antisymm
    · unfold cubicAnswer
      repeat' apply le_min
      all_goals exact through_edges h2 p q _
    · exact (choose_branch_route p q xs hx).trans ((visible_lower p q xs hc).trans hl)

end OMA.R_mo_488780_R1

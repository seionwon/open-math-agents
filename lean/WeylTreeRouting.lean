import Mathlib

/-! The planar three-radius splitting law and the change of mass at a split of a tree. -/
namespace WeylTreeRouting
open Real MeasureTheory
open scoped EuclideanGeometry

noncomputable def aperture (a b c : ℝ) : ℝ := arccos ((b^2+c^2-a^2)/(2*b*c))

theorem aperture_swap (a b c : ℝ) : aperture a b c = aperture a c b := by
  unfold aperture
  congr 1
  ring

theorem aperture_far {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : b+c ≤ a) :
    aperture a b c = π ∧ aperture b c a = 0 ∧ aperture c a b = 0 := by
  have hab := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+(b+c) by linarith)
  have hbc := mul_nonneg (show 0 ≤ a-c-b by linarith) (show 0 ≤ a-c+b by linarith)
  have hca := mul_nonneg (show 0 ≤ a-b-c by linarith) (show 0 ≤ a-b+c by linarith)
  unfold aperture
  refine ⟨Real.arccos_eq_pi.mpr ((div_le_iff₀ (by positivity)).mpr ?_),
    Real.arccos_eq_zero.mpr ((le_div_iff₀ (by positivity)).mpr ?_),
    Real.arccos_eq_zero.mpr ((le_div_iff₀ (by positivity)).mpr ?_)⟩ <;> nlinarith

theorem aperture_dist (x y z : ℂ) (h₁ : 0 < dist x y) (h₂ : 0 < dist z y) :
    aperture (dist x z) (dist x y) (dist z y) = EuclideanGeometry.angle x y z := by
  have hc := EuclideanGeometry.law_cos x y z
  unfold aperture
  have eq : (dist x y^2+dist z y^2-dist x z^2)/(2*dist x y*dist z y) =
      cos (EuclideanGeometry.angle x y z) := by
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hc]
  rw [eq,Real.arccos_cos (EuclideanGeometry.angle_nonneg x y z) (EuclideanGeometry.angle_le_pi x y z)]

/-- The formula includes triangles with an unattainable side:
one radius then has aperture π and its two competitors have aperture zero. -/
theorem aperture_sum {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    aperture a b c + aperture b c a + aperture c a b = π := by
  by_cases A : b+c ≤ a
  · obtain ⟨h,j,k⟩ := aperture_far ha hb hc A
    simp [h,j,k]
  by_cases B : c+a ≤ b
  · obtain ⟨h,j,k⟩ := aperture_far hb hc ha B
    simp [h,j,k]
  by_cases C : a+b ≤ c
  · obtain ⟨h,j,k⟩ := aperture_far hc ha hb C
    simp [h,j,k]
  let u := (b^2+c^2-a^2)/(2*c)
  have prod₁ := mul_nonneg (show 0 ≤ b+c-a by linarith) (show 0 ≤ b+c+a by linarith)
  have prod₂ := mul_nonneg (show 0 ≤ a+b-c by linarith) (show 0 ≤ a+c-b by linarith)
  have lo : -b ≤ u := (le_div_iff₀ (by positivity : 0<2*c)).mpr (by nlinarith only [prod₁])
  have hi : u ≤ b := (div_le_iff₀ (by positivity : 0<2*c)).mpr (by nlinarith only [prod₂])
  have V : 0 ≤ b^2-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤b+u by linarith)]
  have V' := Real.sq_sqrt V
  have U : u*(2*c)=b^2+c^2-a^2 := by dsimp [u]; field_simp
  let z : ℂ := ⟨u,√(b^2-u^2)⟩
  have d₁ : dist z 0 = b := by
    rw [dist_zero_right]
    have h : ‖z‖^2=b^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [z]; nlinarith
    nlinarith [norm_nonneg z]
  have d₂ : dist z (c:ℂ) = a := by
    have h : dist z (c:ℂ)^2=a^2 := by
      rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
      dsimp [z]
      nlinarith only [U,V']
    nlinarith [dist_nonneg (x:=z) (y:=(c:ℂ))]
  have d₃ : dist (c:ℂ) 0 = c := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  have d₄ : dist 0 z = b := by rwa [dist_comm]
  have d₅ : dist (c:ℂ) z = a := by rwa [dist_comm]
  have d₆ : dist 0 (c:ℂ) = c := by rwa [dist_comm]
  have e₁ := aperture_dist z 0 (c:ℂ) (by rwa [d₁]) (by rwa [d₃])
  have e₂ := aperture_dist (c:ℂ) z 0 (by rwa [d₅]) (by rwa [d₄])
  have e₃ := aperture_dist 0 (c:ℂ) z (by rwa [d₆]) (by rwa [d₂])
  rw [d₂,d₁,d₃] at e₁
  rw [d₃,d₅,d₄] at e₂
  rw [d₄,d₆,d₂] at e₃
  rw [e₁,e₃,e₂]
  have H := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (c:ℂ) (p₁:=z)
    (p₂:=(0:ℂ)) (by intro e; rw [← e,dist_self] at d₁; linarith)
  linarith

/-- The mass reaching a child, tested against any bounded observable of its
outside radius. The hypotheses are also valid at inaccessible children
where all the associated integrals vanish. -/
theorem split_observable {a b child weight test : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 < weight)
    (hchild : child = weight*a) (empty : a = 0 → test = 0) :
    (child+b) * (child/(child+b)) * (test/a) = weight*test := by
  subst child
  by_cases H : a=0
  · simp [H,empty H]
  · have hp : 0 < weight*a+b := by positivity
    field_simp

/-- A correctness step for the law of arbitrary test functions. The factor
q is the child's outside-cap mass, other is the sibling's weighted mass,
and f is the unnormalized integral of the chosen test on that cap. -/
theorem integrated_split {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w q other f : X → ℝ) (hw : ∀ x, 0 < w x) (hq : ∀ x, 0 ≤ q x)
    (ho : ∀ x, 0 ≤ other x) (hz : ∀ x, q x=0 → f x=0) :
    (∫ x, (w x*q x+other x) * (w x*q x/(w x*q x+other x)) * (f x/q x) ∂μ) =
      ∫ x, w x*f x ∂μ := by
  apply integral_congr_ae
  filter_upwards with x
  exact split_observable (hq x) (ho x) (hw x) rfl (hz x)

end WeylTreeRouting

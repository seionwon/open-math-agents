import Mathlib

/-!
# An exact boundary test for multiaffine polynomial zeros

The dense coefficient array is represented as a binary tree: the two
children A and B at each node mean A(z') + t B(z'). A point is a tuple in
the same order. The tests inspect one torus in each dimension below n.
Open polydisks follow by exhaustion by smaller closed polydisks.
-/

namespace PolydiskTorus
noncomputable section

def Coefficients : ℕ → Type
  | 0 => ℂ
  | n+1 => Coefficients n × Coefficients n

def Point : ℕ → Type
  | 0 => Unit
  | n+1 => Point n × ℂ

def value : (n : ℕ) → Coefficients n → Point n → ℂ
  | 0, p, _ => p
  | n+1, p, x => value n p.1 x.1 + value n p.2 x.1 * x.2

def closed : (n : ℕ) → ℝ → Point n → Prop
  | 0, _, _ => True
  | n+1, r, x => closed n r x.1 ∧ ‖x.2‖ ≤ r

def inside : (n : ℕ) → ℝ → Point n → Prop
  | 0, _, _ => True
  | n+1, r, x => inside n r x.1 ∧ ‖x.2‖ < r

def torus : (n : ℕ) → ℝ → Point n → Prop
  | 0, _, _ => True
  | n+1, r, x => torus n r x.1 ∧ ‖x.2‖ = r

private def specialize : (n : ℕ) → Coefficients n → Coefficients n → ℂ → Coefficients n
  | 0, a, b, t => (show ℂ from a)+(show ℂ from b)*t
  | n+1, a, b, t => (specialize n a.1 b.1 t, specialize n a.2 b.2 t)

private theorem value_specialize (n : ℕ) (a b : Coefficients n) (t : ℂ) (x : Point n) :
    value n (specialize n a b t) x = value n a x + value n b x * t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [specialize,value,ih]
    ring

private theorem torus_closed (n : ℕ) (r : ℝ) (x : Point n) (h : torus n r x) : closed n r x := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih x.1 h.1,h.2.le⟩

private theorem linear_peak (r : ℝ) (hr : 0<r) (a b c d z : ℂ)
    (den : ∀ t : ℂ, ‖t‖ ≤ r → c+d*t ≠ 0) (hz : ‖z‖ ≤ r) :
    ∃ w : ℂ, ‖w‖ = r ∧ ‖(a+b*z)/(c+d*z)‖ ≤ ‖(a+b*w)/(c+d*w)‖ := by
  let f := fun u : ℂ => (a+b*u)/(c+d*u)
  have hd : DiffContOnCl ℂ f (Metric.ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro u hu
    have nz := den u (by simpa [Metric.mem_closedBall] using hu)
    have hnum : DifferentiableAt ℂ (fun t : ℂ => a+b*t) u := by fun_prop
    have hden : DifferentiableAt ℂ (fun t : ℂ => c+d*t) u := by fun_prop
    exact (hnum.div hden nz).differentiableWithinAt
  obtain ⟨w,hw,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    Metric.isBounded_ball (Metric.nonempty_ball.mpr hr) hd
  rw [frontier_ball _ hr.ne'] at hw
  refine ⟨w,by simpa [Metric.mem_sphere] using hw,?_⟩
  apply (isMaxOn_iff.mp hm) z
  rwa [closure_ball _ hr.ne',Metric.mem_closedBall,dist_zero_right]

/-- A zero-free denominator lets a rational multiaffine quotient attain
a modulus at least as large on the distinguished boundary as at any point. -/
theorem quotient_peak (n : ℕ) (r : ℝ) (hr : 0<r) (p q : Coefficients n)
    (den : ∀ x, closed n r x → value n q x ≠ 0) (x : Point n) (hx : closed n r x) :
    ∃ y, torus n r y ∧ ‖value n p x / value n q x‖ ≤ ‖value n p y / value n q y‖ := by
  induction n with
  | zero => exact ⟨(),trivial,le_rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,step⟩ := linear_peak r hr (value k p.1 x.1) (value k p.2 x.1)
      (value k q.1 x.1) (value k q.2 x.1) x.2 (fun t ht => den (x.1,t) ⟨hx.1,ht⟩) hx.2
    have noPole (u : Point k) (hu : closed k r u) : value k (specialize k q.1 q.2 v) u ≠ 0 := by
      rw [value_specialize]
      exact den (u,v) ⟨hu,hv.le⟩
    obtain ⟨y,hy,bound⟩ := ih (specialize k p.1 p.2 v) (specialize k q.1 q.2 v) noPole x.1 hx.1
    simp only [value_specialize] at bound
    exact ⟨(y,v),⟨hy,hv⟩,step.trans bound⟩

private theorem linear_zero_free (r : ℝ) (hr : 0≤r) (a b : ℂ) :
    (∀ t : ℂ, ‖t‖ ≤ r → a+b*t ≠ 0) ↔ r*‖b‖ < ‖a‖ := by
  constructor
  · intro no
    by_cases hb : b=0
    · subst b
      have ha := no 0 (by simpa using hr)
      simpa using ha
    · by_contra! bad
      have t : ‖-a/b‖ ≤ r := by
        rw [norm_div,norm_neg]
        exact (div_le_iff₀ (norm_pos_iff.mpr hb)).2 bad
      apply no (-a/b) t
      rw [mul_div_cancel₀ _ hb]
      ring
  · intro bound t ht eq
    have h : a=-(b*t) := by linear_combination eq
    have he := congrArg norm h
    rw [norm_neg,norm_mul] at he
    nlinarith [mul_nonneg (norm_nonneg b) (sub_nonneg.mpr ht)]

def zeroFree (n : ℕ) (r : ℝ) (p : Coefficients n) : Prop :=
  ∀ x, closed n r x → value n p x ≠ 0

theorem zeroFree_step (n : ℕ) (r : ℝ) (hr : 0<r) (a b : Coefficients n) :
    zeroFree (n+1) r (a,b) ↔ zeroFree n r a ∧
      ∀ z, torus n r z → r*‖value n b z‖ < ‖value n a z‖ := by
  constructor
  · intro h
    constructor
    · intro x hx
      have e := h (x,0) ⟨hx,by simpa using hr.le⟩
      simpa [value] using e
    · intro y hy
      apply (linear_zero_free r hr.le _ _).1
      exact fun t ht => h (y,t) ⟨torus_closed n r y hy,ht⟩
  · rintro ⟨h,bound⟩ x hx
    apply (linear_zero_free r hr.le _ _).2 _ x.2 hx.2
    obtain ⟨y,hy,peak⟩ := quotient_peak n r hr b a h x.1 hx.1
    have nz := norm_pos_iff.mpr (h x.1 hx.1)
    have ny := norm_pos_iff.mpr (h y (torus_closed n r y hy))
    rw [norm_div,norm_div] at peak
    have bly : r*(‖value n b y‖/‖value n a y‖) < 1 := by
      rw [← mul_div_assoc,div_lt_one ny]
      exact bound y hy
    have blx := (mul_le_mul_of_nonneg_left peak hr.le).trans_lt bly
    rwa [← mul_div_assoc,div_lt_one nz] at blx

/-- One strict torus inequality per nonconstant level of the coefficient tree. -/
def boundaryTests : (n : ℕ) → ℝ → Coefficients n → Prop
  | 0, _, p => (show ℂ from p) ≠ 0
  | n+1, r, p => boundaryTests n r p.1 ∧
      ∀ z, torus n r z → r*‖value n p.2 z‖ < ‖value n p.1 z‖

theorem closed_criterion (n : ℕ) (r : ℝ) (hr : 0<r) (p : Coefficients n) :
    zeroFree n r p ↔ boundaryTests n r p := by
  induction n with
  | zero =>
    constructor
    · exact fun h => h () trivial
    · exact fun h _ _ => h
  | succ k ih =>
    obtain ⟨a,b⟩ := p
    rw [zeroFree_step k r hr]
    change (_ ∧ _) ↔ boundaryTests k r a ∧ _
    exact and_congr_left fun _ => ih a

private theorem closed_mono (n : ℕ) (r s : ℝ) (le : r ≤ s) (x : Point n) (h : closed n r x) :
    closed n s x := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih x.1 h.1,h.2.trans le⟩

private theorem closed_inside (n : ℕ) (r s : ℝ) (lt : r<s) (x : Point n) (h : closed n r x) :
    inside n s x := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih x.1 h.1,h.2.trans_lt lt⟩

private theorem smaller_radius (n : ℕ) (r : ℝ) (hr : 0<r) (x : Point n) (h : inside n r x) :
    ∃ s : ℝ, 0<s ∧ s<r ∧ closed n s x := by
  induction n with
  | zero => exact ⟨r/2,by linarith,by linarith,trivial⟩
  | succ k ih =>
    obtain ⟨s,hs,hsr,prev⟩ := ih x.1 h.1
    exact ⟨max s ‖x.2‖,hs.trans_le (le_max_left ..),max_lt hsr h.2,
      closed_mono _ _ _ (le_max_left ..) _ prev,le_max_right ..⟩

theorem open_criterion (n : ℕ) (r : ℝ) (hr : 0<r) (p : Coefficients n) :
    (∀ x, inside n r x → value n p x ≠ 0) ↔ ∀ s : ℝ, 0<s → s<r → boundaryTests n s p := by
  constructor
  · intro h s hs hsr
    exact (closed_criterion n s hs p).1 (fun x hx => h x (closed_inside n s r hsr x hx))
  · intro h x hx
    obtain ⟨s,hs,hsr,small⟩ := smaller_radius n r hr x hx
    exact ((closed_criterion n s hs p).2 (h s hs hsr)) x small

end
end PolydiskTorus
#print axioms PolydiskTorus.closed_criterion
#print axioms PolydiskTorus.open_criterion

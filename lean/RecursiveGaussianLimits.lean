import RecursiveGaussianPrior

/-!
# Finite-schedule corrections for recursively fitted Gaussians

This appendix imports the proof of Left to Solve PR 183326 at
3957b603f34849e2c56b5f206ba1cdc8ff9a00da as `RecursiveGaussianPrior`.
That proof supplies the Gaussian/gamma moment table and the one-step
square-root remainder. Here we propagate it uniformly over all finite lists
of sample sizes. Lists put the newest fit first, as in the imported chain.
-/
noncomputable section
open OMA.S_mo_472380 MeasureTheory ProbabilityTheory Real
namespace RecursiveGaussianLimits

abbrev Moments := Fin 7 → ℝ

def h (n : ℕ) : ℝ := (samples n)⁻¹
def y (n : ℕ) : ℝ := (shape n)⁻¹
def a (n : ℕ) : ℝ := chiMoment (shape n) 1

def advance (x m b c : ℝ) (v : Moments) : Moments :=
  ![m*v 0, b*v 1, c*v 2, v 3+x, v 4+2*x*v 6+x^2*v 2,
    m*(v 5+x*v 1), v 6+x*v 2]

def step (n : ℕ) := advance (h n) (a n) ((1+y n/2)*a n) (1+y n)

def moments (ns : List ℕ) : Moments :=
  ![table ns 0 1, table ns 0 3, table ns 0 4, table ns 2 0,
    table ns 4 0 / 3, table ns 2 1, table ns 2 2]

def mean (v : Moments) : ℝ := v 3 + 2*(1-v 0)
def second (v : Moments) : ℝ :=
  3*v 4+2*(v 6-2*v 5+v 3)+v 2-4*v 1-4*v 0+7

theorem read_risk (ns : List ℕ) :
    (∫ u, loss u ∂chain ns) = mean (moments ns) ∧
    variance loss (chain ns) = second (moments ns) - (mean (moments ns))^2 := by
  obtain ⟨hl, hv⟩ := exact_risk ns
  obtain ⟨h₀, _, h₂, _⟩ := low_moments ns
  rw [hl, hv]
  simp [mean, second, moments, lossTerms, lossSquareTerms, evaluate, h₀, h₂]
  constructor <;> ring

theorem moments_cons (n : ℕ) (ns : List ℕ) :
    moments (n::ns) = step n (moments ns) := by
  obtain ⟨_, _, h₂, _⟩ := low_moments ns
  have t₃ := chi_step (shape_pos n) 1
  have t₄ := chi_step (shape_pos n) 2
  norm_num [chi_two (shape_pos n)] at t₃ t₄
  have b₃ : chiMoment (shape n) 3 = (1+y n/2)*a n := by
    rw [t₃]; unfold y a; field_simp [(shape_pos n).ne']
  have b₄ : chiMoment (shape n) 4 = 1+y n := by
    rw [t₄]; unfold y; field_simp [(shape_pos n).ne']
  have s₄ : stepScale n ^ 4 = h n ^ 2 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, scale_squared]; rfl
  funext i
  fin_cases i
  · change table (n::ns) 0 1 = a n * table ns 0 1
    simp [table,coefficient,a,mul_comm]
  · change table (n::ns) 0 3 = ((1+y n/2)*a n) * table ns 0 3
    simp [table,coefficient,b₃]; ring
  · change table (n::ns) 0 4 = (1+y n) * table ns 0 4
    simp [table,coefficient,b₄]; ring
  · change table (n::ns) 2 0 = table ns 2 0 + h n
    norm_num [table,coefficient,Finset.sum_range_succ,shape_pos,normalMoment_two,h₂,scale_squared,h]
  · change table (n::ns) 4 0/3 = table ns 4 0/3+2*h n*table ns 2 2+h n^2*table ns 0 4
    norm_num [table,coefficient,Finset.sum_range_succ,shape_pos,normalMoment_two,
      normal_three,normalMoment_four,Nat.choose,scale_squared,s₄,h]; ring
  · change table (n::ns) 2 1 = a n*(table ns 2 1+h n*table ns 0 3)
    norm_num [table,coefficient,Finset.sum_range_succ,shape_pos,normalMoment_two,scale_squared,h,a]; ring
  · change table (n::ns) 2 2 = table ns 2 2+h n*table ns 0 4
    norm_num [table,coefficient,Finset.sum_range_succ,shape_pos,normalMoment_two,scale_squared,h]

def squares : List ℕ → ℝ
  | [] => 0
  | n::ns => squares ns + h n ^ 2

theorem squares_bounds (ns : List ℕ) :
    0 ≤ squares ns ∧ squares ns ≤ (reciprocalSum ns)^2 := by
  induction ns with
  | nil => simp [squares, reciprocalSum]
  | cons n ns ih =>
    have hs := sum_nonnegative ns
    have hx : 0 ≤ h n := (sampling_bounds n).1.le
    change 0 ≤ squares ns+h n^2 ∧ squares ns+h n^2 ≤ (reciprocalSum ns+h n)^2
    exact ⟨add_nonneg ih.1 (sq_nonneg _), by nlinarith [ih.2, mul_nonneg hs hx]⟩

/-- The seven quadratic approximations use total reciprocal size and its sum of squares. -/
def jet (s d : ℝ) : Moments :=
  ![1-s/4+s^2/32-d/4, 1+3*s/4+9*s^2/32+d/4, 1+2*s+2*s^2,
    s, s^2, s+s^2/4-d/2, s+s^2-d]

def polyA (x : ℝ) := 1-x/4-7*x^2/32
def polyB (x : ℝ) := 1+3*x/4+17*x^2/32
def polyC (x : ℝ) := 1+2*x+2*x^2

/-- The three transition coefficients have uniformly bounded cubic remainders. -/
theorem coefficients (n : ℕ) :
    ∃ A B C : ℝ, |A| ≤ 30000 ∧ |B| ≤ 30000 ∧ |C| ≤ 30000 ∧
      a n = polyA (h n) + h n^3*A ∧
      (1+y n/2)*a n = polyB (h n) + h n^3*B ∧
      1+y n = polyC (h n) + h n^3*C := by
  let x := h n
  let v := y n
  let p := v/x
  let e := (a n-(1-v/8+v^2/128))/x^3
  let A := e-p/8+p*(p+2)/128
  let B := (1+v/2)*A+17*p/64
  obtain ⟨hx, _, hv, hv₂, hvx, heq⟩ := sampling_bounds n
  change 0 < x at hx
  change 0 < v at hv
  change v ≤ 2 at hv₂
  change v ≤ 4*x at hvx
  change v-2*x=x*v at heq
  have hpx : p*x=v := div_mul_cancel₀ _ hx.ne'
  have hp : 0 ≤ p := div_nonneg hv.le hx.le
  have hp₄ : p ≤ 4 := (div_le_iff₀ hx).mpr hvx
  have hχ : |a n-(1-v/8+v^2/128)| ≤ 200*v^3 := chi_second_error (shape_pos n) hv₂
  have he : |e| ≤ 12800 := by
    dsimp only [e]
    rw [abs_div, abs_of_pos (pow_pos hx 3), div_le_iff₀ (pow_pos hx 3)]
    calc
      _ ≤ 200*(4*x)^3 := hχ.trans (by gcongr)
      _ = _ := by ring
  have de : e*x^3=a n-(1-v/8+v^2/128) := div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')
  have hA : |A| ≤ 13000 := by
    have hpp : p*(p+2) ≤ 4*6 := mul_le_mul hp₄ (by linarith) (by linarith) (by norm_num)
    rw [abs_le] at he ⊢
    dsimp only [A]
    constructor <;> nlinarith [he.1,he.2,sq_nonneg p]
  have hB : |B| ≤ 30000 := by
    calc
      |B| ≤ |(1+v/2)*A|+|17*p/64| := abs_add_le _ _
      _ ≤ 2*13000+17*4/64 := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1+v/2 by positivity),
          abs_of_nonneg (show 0 ≤ 17*p/64 by positivity)]
        gcongr; linarith
      _ ≤ _ := by norm_num
  have hAx : a n = polyA x + x^3*A := by
    dsimp only [polyA,A]
    have hpow : v^2-4*x^2 = x*v*(v+2*x) := by
      linear_combination (v+2*x)*heq
    have hy₃ : v-2*x-2*x^2=x^2*v := by linear_combination (1+x)*heq
    linear_combination -de - hy₃/8 + hpow/128 + (x^2/8-x^2*(p+2)/128-x*v/128)*hpx
  refine ⟨A,B,p,by linarith,hB,by rw [abs_of_nonneg hp]; linarith,?_,?_,?_⟩
  · exact hAx
  · change (1+v/2)*a n = polyB x+x^3*B
    rw [hAx]
    dsimp only [B,polyA,polyB]
    linear_combination (1/2+3*x/8)*heq - (17*x^2/64)*hpx
  · change 1+v=polyC x+x^3*p
    unfold polyC
    linear_combination (1+x)*heq - x^2*hpx

/-- After rescaling s=r*x, h=r*t, d=r²*z, each local error is r³*t
times this polynomial. It stays bounded when the rescaled data do. -/
def defect (p : Moments) : Moments :=
  let r := p 0
  let x := p 1
  let t := p 2
  let z := p 3
  let A := p 4
  let B := p 5
  let C := p 6
  ![-(7*r*t*x^2-56*r*t*z-56*t*x+8*x^2-64*z)/1024+
      A*t^2*(r^2*x^2-8*r^2*z-8*r*x+32)/32,
    (153*r*t*x^2+136*r*t*z+408*t*x+216*x^2+192*z)/1024+
      B*t^2*(9*r^2*x^2+8*r^2*z+24*r*x+32)/32,
    4*x*(r*t*x+t+x)+C*t^2*(2*r^2*x^2+2*r*x+1), 0,
    2*(r*t*x^2+t*x+x^2-z),
    -(63*r^2*t^2*x^2+56*r^2*t^2*z+168*r*t^2*x+128*r*t*x^2-48*r*t*z+
        224*t^2+416*t*x-224*x^2-384*z)/1024+
      A*r*t^2*(9*r^2*t*x^2+8*r^2*t*z+24*r*t*x+8*r*x^2-16*r*z+32*t+32*x)/32,
    2*x^2]

theorem defect_identity (r x t z A B C : ℝ) (i : Fin 7) :
    advance (r*t) (polyA (r*t)+(r*t)^3*A) (polyB (r*t)+(r*t)^3*B)
      (polyC (r*t)+(r*t)^3*C) (jet (r*x) (r^2*z)) i -
      jet (r*x+r*t) (r^2*z+(r*t)^2) i =
      r^3*t*defect ![r,x,t,z,A,B,C] i := by
  fin_cases i <;>
    dsimp [advance, jet, polyA, polyB, polyC, defect, Matrix.cons_val] <;> ring

theorem local_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n s d, 0 ≤ s → 0 ≤ d → d ≤ s^2 → s+h n ≤ 1 →
      ∀ i, |step n (jet s d) i-jet (s+h n) (d+h n^2) i| ≤ K*h n*(s+h n)^2 := by
  let box : Set Moments := Set.Icc (fun _ => -30000) (fun _ => 30000)
  have hc : Continuous defect := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [defect, Matrix.cons_val] <;> fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact box).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro n s d hs hd hds hr₁ i
  obtain ⟨A,B,C,hA,hB,hC,ha,hb,hc'⟩ := coefficients n
  let r := s+h n
  let x := s/r
  let t := h n/r
  let z := d/r^2
  have hh : 0 < h n := (sampling_bounds n).1
  have hr : 0 < r := by dsimp [r]; linarith
  have hx : 0 ≤ x := div_nonneg hs hr.le
  have ht : 0 ≤ t := div_nonneg hh.le hr.le
  have hz : 0 ≤ z := div_nonneg hd (sq_nonneg _)
  have hx₁ : x ≤ 1 := (div_le_one hr).mpr (by dsimp [r]; linarith)
  have ht₁ : t ≤ 1 := (div_le_one hr).mpr (by dsimp [r]; linarith)
  have hz₁ : z ≤ 1 := (div_le_one (pow_pos hr 2)).mpr (hds.trans (by dsimp [r]; nlinarith [mul_nonneg hs hh.le,sq_nonneg (h n)]))
  let p : Moments := ![r,x,t,z,A,B,C]
  have hbox : p ∈ box := by
    change (∀ j, -30000 ≤ p j) ∧ (∀ j, p j ≤ 30000)
    rw [abs_le] at hA hB hC
    constructor <;> intro j <;> fin_cases j <;> dsimp [p,Matrix.cons_val] <;> linarith
  have bound : |defect p i| ≤ max K 0 :=
    (norm_le_pi_norm (defect p) i).trans ((hK p hbox).trans (le_max_left _ _))
  have rx : r*x=s := by dsimp only [x]; field_simp
  have rt : r*t=h n := by dsimp only [t]; field_simp
  have rz : r^2*z=d := by dsimp only [z]; field_simp
  have eq := defect_identity r x t z A B C i
  rw [rx,rt,rz,← ha,← hb,← hc'] at eq
  change |advance (h n) (a n) ((1+y n/2)*a n) (1+y n) (jet s d) i-_|
    ≤ max K 0*h n*r^2
  rw [eq,abs_mul,abs_of_nonneg (show 0 ≤ r^3*t by positivity)]
  calc
    _ ≤ r^3*t * max K 0 := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by linear_combination r^2*max K 0*rt

theorem stable_step (n : ℕ) (v w : Moments) {E : ℝ}
    (hE : 0 ≤ E) (H : ∀ j, |v j-w j| ≤ E) (i : Fin 7) :
    |step n v i-step n w i| ≤ (1+4*h n)*E := by
  let x := h n
  let m := a n
  let b := (1+y n/2)*m
  let c := 1+y n
  let L := (1+4*x)*E
  obtain ⟨hx,hx₂,hy,_,hyx,_⟩ := sampling_bounds n
  change 0 < x at hx
  change x ≤ 1/2 at hx₂
  change 0 < y n at hy
  change y n ≤ 4*x at hyx
  obtain ⟨hm,hm₁⟩ := chi_interval (shape_pos n)
  change 0 ≤ m at hm
  change m ≤ 1 at hm₁
  have pw (q : ℝ) (hq : 0 ≤ q) (j : Fin 7) :
      -(q*E) ≤ q*(v j-w j) ∧ q*(v j-w j) ≤ q*E := by
    have H' := abs_le.mp (H j)
    exact ⟨by simpa only [mul_neg] using mul_le_mul_of_nonneg_left H'.1 hq,
      mul_le_mul_of_nonneg_left H'.2 hq⟩
  have LE {q : ℝ} (hq : q ≤ 1+4*x) : q*E ≤ L := mul_le_mul_of_nonneg_right hq hE
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have b₁ : b ≤ 1+4*x := calc
    b ≤ (1+y n/2)*1 := mul_le_mul_of_nonneg_left hm₁ (by positivity)
    _ ≤ _ := by linarith
  have c₁ : c ≤ 1+4*x := by dsimp only [c]; linarith
  have xx : x^2 ≤ x := by nlinarith [mul_nonneg hx.le (show 0 ≤ 1-x by linarith)]
  have mx : m*(1+x) ≤ 1+4*x := calc
    _ ≤ 1*(1+x) := mul_le_mul_of_nonneg_right hm₁ (by positivity)
    _ ≤ _ := by linarith
  fin_cases i
  · change |m*v 0-m*w 0| ≤ L
    obtain ⟨l,u⟩ := pw m hm 0
    rw [abs_le]; constructor <;> linarith [LE (show m ≤ 1+4*x by linarith)]
  · change |b*v 1-b*w 1| ≤ L
    obtain ⟨l,u⟩ := pw b hb 1
    rw [abs_le]; constructor <;> linarith [LE b₁]
  · change |c*v 2-c*w 2| ≤ L
    obtain ⟨l,u⟩ := pw c hc 2
    rw [abs_le]; constructor <;> linarith [LE c₁]
  · change |v 3+x-(w 3+x)| ≤ L
    rw [show v 3+x-(w 3+x)=v 3-w 3 by ring]
    exact (H 3).trans (by simpa using LE (show (1:ℝ) ≤ 1+4*x by linarith))
  · change |v 4+2*x*v 6+x^2*v 2-(w 4+2*x*w 6+x^2*w 2)| ≤ L
    obtain ⟨l₁,u₁⟩ := abs_le.mp (H 4)
    obtain ⟨l₂,u₂⟩ := pw (2*x) (by positivity) 6
    obtain ⟨l₃,u₃⟩ := pw (x^2) (sq_nonneg _) 2
    have hl := LE (show 1+2*x+x^2 ≤ 1+4*x by linarith)
    rw [abs_le]; constructor <;> linarith
  · change |m*(v 5+x*v 1)-m*(w 5+x*w 1)| ≤ L
    obtain ⟨l₁,u₁⟩ := pw m hm 5
    obtain ⟨l₂,u₂⟩ := pw (m*x) (by positivity) 1
    have hl := LE mx
    rw [abs_le]; constructor <;> linarith
  · change |v 6+x*v 2-(w 6+x*w 2)| ≤ L
    obtain ⟨l₁,u₁⟩ := abs_le.mp (H 6)
    obtain ⟨l₂,u₂⟩ := pw x hx.le 2
    have hl := LE (show 1+x ≤ 1+4*x by linarith)
    rw [abs_le]; constructor <;> linarith

theorem uniform_moments :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ns, reciprocalSum ns ≤ 1 → ∀ i,
      |moments ns i-jet (reciprocalSum ns) (squares ns) i| ≤ K*(reciprocalSum ns)^3 := by
  obtain ⟨C,hC,localBound⟩ := local_error
  have globalBound (ns : List ℕ) (H : reciprocalSum ns ≤ 1) (i : Fin 7) :
      |moments ns i-jet (reciprocalSum ns) (squares ns) i| ≤
        C*exp (4*reciprocalSum ns)*(reciprocalSum ns)^3 := by
    induction ns generalizing i with
    | nil =>
      fin_cases i <;> norm_num [moments,jet,reciprocalSum,squares,table,monomial,Matrix.cons_val]
    | cons n ns ih =>
      let s := reciprocalSum ns
      let d := squares ns
      let x := h n
      have hs : 0 ≤ s := sum_nonnegative ns
      have hx : 0 ≤ x := (sampling_bounds n).1.le
      change s+x ≤ 1 at H
      have Hs : s ≤ 1 := by linarith
      obtain ⟨hd, hds⟩ := squares_bounds ns
      have hst := stable_step n (moments ns) (jet s d)
        (E:=C*exp (4*s)*s^3) (by positivity) (fun j => ih Hs j) i
      have hloc := localBound n s d hs hd hds H i
      rw [moments_cons]
      change |step n (moments ns) i-jet (s+x) (d+x^2) i| ≤ C*exp (4*(s+x))*(s+x)^3
      have e₁ : 1+4*x ≤ exp (4*x) := by linarith [Real.add_one_le_exp (4*x)]
      have e₂ : 1 ≤ exp (4*(s+x)) := Real.one_le_exp (by positivity)
      calc
        _ ≤ |step n (moments ns) i-step n (jet s d) i|+
              |step n (jet s d) i-jet (s+x) (d+x^2) i| := abs_sub_le _ _ _
        _ ≤ (1+4*x)*(C*exp (4*s)*s^3)+C*x*(s+x)^2 := add_le_add hst hloc
        _ ≤ exp (4*x)*(C*exp (4*s)*s^3)+C*x*(s+x)^2*exp (4*(s+x)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right e₁ (by positivity)
          · simpa using mul_le_mul_of_nonneg_left e₂ (show 0 ≤ C*x*(s+x)^2 by positivity)
        _ = C*exp (4*(s+x))*(s^3+x*(s+x)^2) := by
          rw [show 4*(s+x)=4*x+4*s by ring, Real.exp_add]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_nonneg hs (sq_nonneg x), mul_nonneg hx (sq_nonneg s)]
  refine ⟨C*exp 4,by positivity,?_⟩
  intro ns H i
  apply (globalBound ns H i).trans
  have hs := sum_nonnegative ns
  gcongr
  linarith

/-- Uniform second-order mean and variance, including schedules of unbounded
length and schedules with unequal sample sizes. The fixed constants do not
depend on the chosen list. The original squared W₂ loss is σ² times loss. -/
theorem uniform_risk :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ns, reciprocalSum ns ≤ 1 →
      let s := reciprocalSum ns
      let d := squares ns
      |(∫ u, loss u ∂chain ns)-(3*s/2+d/2-s^2/16)| ≤ K*s^3 ∧
      |variance loss (chain ns)-(5/2)*s^2| ≤ K*s^3 := by
  obtain ⟨C,hC,close⟩ := uniform_moments
  refine ⟨30*C+26080,by positivity,?_⟩
  intro ns hsum
  let s := reciprocalSum ns
  let d := squares ns
  let v := moments ns
  let E := C*s^3
  have hs : 0 ≤ s := sum_nonnegative ns
  have hs₁ : s ≤ 1 := hsum
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hj (i : Fin 7) := abs_le.mp (close ns hsum i)
  have μ := (read_risk ns).1
  have V := (read_risk ns).2
  change (∫ u, loss u ∂chain ns) = mean v at μ
  change variance loss (chain ns) = second v-(mean v)^2 at V
  have j₀ : -E ≤ v 0-(1-s/4+s^2/32-d/4) ∧ v 0-(1-s/4+s^2/32-d/4) ≤ E := hj 0
  have j₁ : -E ≤ v 1-(1+3*s/4+9*s^2/32+d/4) ∧ v 1-(1+3*s/4+9*s^2/32+d/4) ≤ E := hj 1
  have j₂ : -E ≤ v 2-(1+2*s+2*s^2) ∧ v 2-(1+2*s+2*s^2) ≤ E := hj 2
  have j₃ : -E ≤ v 3-s ∧ v 3-s ≤ E := hj 3
  have j₄ : -E ≤ v 4-s^2 ∧ v 4-s^2 ≤ E := hj 4
  have j₅ : -E ≤ v 5-(s+s^2/4-d/2) ∧ v 5-(s+s^2/4-d/2) ≤ E := hj 5
  have j₆ : -E ≤ v 6-(s+s^2-d) ∧ v 6-(s+s^2-d) ≤ E := hj 6
  have m : |mean v-(3*s/2+d/2-s^2/16)| ≤ 3*E := by
    unfold mean; rw [abs_le]; constructor <;> linarith only [j₀.1,j₀.2,j₃.1,j₃.2]
  have m₂ : |second v-19*s^2/4| ≤ 20*E := by
    unfold second; rw [abs_le]; constructor <;>
      linarith only [j₀.1,j₀.2,j₁.1,j₁.2,j₂.1,j₂.2,j₃.1,j₃.2,
        j₄.1,j₄.2,j₅.1,j₅.2,j₆.1,j₆.2]
  have f := expected_risk_error ns
  rw [μ] at f
  change |mean v-3/2*s| ≤ 160*s^2 at f
  have sq' : s^2 ≤ s := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  have mp : |mean v+3/2*s| ≤ 163*s := by
    rw [abs_le] at f ⊢
    constructor <;> linarith [f.1,f.2]
  have varianceError : |(mean v)^2-9*s^2/4| ≤ 26080*s^3 := by
    rw [show (mean v)^2-9*s^2/4=(mean v-3/2*s)*(mean v+3/2*s) by ring,abs_mul]
    calc
      _ ≤ (160*s^2)*(163*s) := mul_le_mul f mp (abs_nonneg _) (by positivity)
      _ = _ := by ring
  change |(∫ u, loss u ∂chain ns)-(3*s/2+d/2-s^2/16)| ≤ (30*C+26080)*s^3 ∧
    |variance loss (chain ns)-(5/2)*s^2| ≤ (30*C+26080)*s^3
  rw [μ,V]
  constructor
  · exact m.trans (by dsimp only [E] at he ⊢; nlinarith [pow_nonneg hs 3])
  · rw [show second v-(mean v)^2-5/2*s^2=(second v-19*s^2/4)-((mean v)^2-9*s^2/4) by ring]
    calc
      _ ≤ |second v-19*s^2/4|+|(mean v)^2-9*s^2/4| := abs_sub _ _
      _ ≤ 20*E+26080*s^3 := add_le_add m₂ varianceError
      _ ≤ _ := by dsimp only [E] at he ⊢; nlinarith


def flowFields (s g j k : ℝ) : Moments :=
  ![g,j,k,s,(k-1-2*s)/2,j-g,(k-1)/2]

/-- Closed solution of the seven limiting moment equations. -/
def flow (s : ℝ) : Moments := flowFields s (exp (-s/4)) (exp (3*s/4)) (exp (2*s))

def flowDefect (p : Fin 10 → ℝ) : Moments :=
  let x := p 0
  let g := p 1
  let j := p 2
  let k := p 3
  let A := p 4
  let B := p 5
  let C := p 6
  let P := p 7
  let Q := p 8
  let R := p 9
  ![g*(A-P),j*(B-Q),k*(C-R),0,k*(1-R/2),
    A*(j-g+x*j)-j/4-j*Q+g*P,-k*R/2]

theorem flow_identity (s x g j k A B C P Q R : ℝ) (i : Fin 7) :
    advance x (1-x/4+x^2*A) (1+3*x/4+x^2*B) (1+2*x+x^2*C) (flowFields s g j k) i-
      flowFields (s+x) (g*(1-x/4+x^2*P)) (j*(1+3*x/4+x^2*Q)) (k*(1+2*x+x^2*R)) i =
      x^2*flowDefect ![x,g,j,k,A,B,C,P,Q,R] i := by
  fin_cases i <;> dsimp [advance,flowDefect,flowFields,Matrix.cons_val] <;> ring

theorem exp_step {k x : ℝ} (hx : 0 < x) (hx₂ : x ≤ 1/2) (hk : |k| ≤ 2) :
    ∃ p : ℝ, |p| ≤ 4 ∧ exp (k*x) = 1+k*x+x^2*p := by
  let p := (exp (k*x)-1-k*x)/x^2
  have hsmall : |k*x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx]
    calc
      _ ≤ 2*x := mul_le_mul_of_nonneg_right hk hx.le
      _ ≤ _ := by linarith
  have hh := Real.abs_exp_sub_one_sub_id_le hsmall
  have kk : k^2 ≤ 4 := by
    rw [abs_le] at hk
    nlinarith [mul_nonneg (show 0 ≤ 2-k by linarith [hk.2]) (show 0 ≤ 2+k by linarith [hk.1])]
  refine ⟨p,?_,?_⟩
  · dsimp only [p]
    rw [abs_div, abs_of_pos (pow_pos hx _), div_le_iff₀ (pow_pos hx _)]
    exact hh.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right kk (sq_nonneg _))
  · dsimp only [p]; field_simp; ring

theorem flow_local_error (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n s, 0 ≤ s → s ≤ T → ∀ i,
      |step n (flow s) i-flow (s+h n) i| ≤ K*h n^2 := by
  let M := max 30005 (exp (2*T))
  let box : Set (Fin 10 → ℝ) := Set.Icc (fun _ => -M) (fun _ => M)
  have cont : Continuous flowDefect := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [flowDefect,Matrix.cons_val] <;> fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact box).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro n s hs hsT i
  let x := h n
  let g := exp (-s/4)
  let j := exp (3*s/4)
  let k := exp (2*s)
  have hx : 0 < x := (sampling_bounds n).1
  have hx₂ : x ≤ 1/2 := (sampling_bounds n).2.1
  obtain ⟨a₃,b₃,c₃,ba,bb,bc,ea,eb,ec⟩ := coefficients n
  let A := -7/32+x*a₃
  let B := 17/32+x*b₃
  let C := 2+x*c₃
  have ha : a n=1-x/4+x^2*A := by rw [ea]; change polyA x+_=1-x/4+x^2*A; unfold polyA; dsimp only [A]; ring
  have hb : (1+y n/2)*a n=1+3*x/4+x^2*B := by rw [eb]; change polyB x+_=1+3*x/4+x^2*B; unfold polyB; dsimp only [B]; ring
  have hc : 1+y n=1+2*x+x^2*C := by rw [ec]; change polyC x+_=1+2*x+x^2*C; unfold polyC; dsimp only [C]; ring
  obtain ⟨P,hP,eP⟩ := exp_step hx hx₂ (by norm_num : |(-1/4:ℝ)| ≤ 2)
  obtain ⟨Q,hQ,eQ⟩ := exp_step hx hx₂ (by norm_num : |(3/4:ℝ)| ≤ 2)
  obtain ⟨R,hR,eR⟩ := exp_step hx hx₂ (by norm_num : |(2:ℝ)| ≤ 2)
  have eg : exp (-(s+x)/4)=g*(1-x/4+x^2*P) := by
    rw [show -(s+x)/4= -s/4+(-1/4)*x by ring,exp_add,eP]; dsimp only [g]; ring
  have ej : exp (3*(s+x)/4)=j*(1+3*x/4+x^2*Q) := by
    rw [show 3*(s+x)/4=3*s/4+(3/4)*x by ring,exp_add,eQ]; dsimp only [j]; ring
  have ek : exp (2*(s+x))=k*(1+2*x+x^2*R) := by rw [mul_add,exp_add,eR]
  let p : Fin 10 → ℝ := ![x,g,j,k,A,B,C,P,Q,R]
  have u₀ : (30005:ℝ) ≤ M := le_max_left _ _
  have u₁ : exp (2*T) ≤ M := le_max_right _ _
  have hg : 0 ≤ g := (exp_pos _).le
  have hj : 0 ≤ j := (exp_pos _).le
  have hk : 0 ≤ k := (exp_pos _).le
  have bg : g ≤ M := (exp_le_exp.mpr (show -s/4 ≤ 2*T by linarith)).trans u₁
  have bj : j ≤ M := (exp_le_exp.mpr (show 3*s/4 ≤ 2*T by linarith)).trans u₁
  have bk : k ≤ M := (exp_le_exp.mpr (show 2*s ≤ 2*T by linarith)).trans u₁
  have prod (v : ℝ) (hv : |v| ≤ 30000) : |x*v| ≤ 15000 := by
    rw [abs_mul,abs_of_pos hx]
    exact (mul_le_mul hx₂ hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have za := abs_le.mp (prod a₃ ba)
  have zb := abs_le.mp (prod b₃ bb)
  have zc := abs_le.mp (prod c₃ bc)
  have inside : p ∈ box := by
    change (∀ i, -M ≤ p i) ∧ (∀ i, p i ≤ M)
    rw [abs_le] at hP hQ hR
    constructor <;> intro ι <;> fin_cases ι <;> dsimp [p,A,B,C,Matrix.cons_val] <;> linarith
  have normBound : |flowDefect p i| ≤ max K 0 :=
    (norm_le_pi_norm (flowDefect p) i).trans ((hK p inside).trans (le_max_left _ _))
  change |advance x (a n) ((1+y n/2)*a n) (1+y n) (flowFields s g j k) i -
    flowFields (s+x) (exp (-(s+x)/4)) (exp (3*(s+x)/4)) (exp (2*(s+x))) i| ≤ max K 0*x^2
  rw [hb,ha,hc,eg,ej,ek,flow_identity,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (max K 0)]
  exact mul_le_mul_of_nonneg_left normBound (sq_nonneg _)

/-- Error in the continuum moment formula on any fixed time interval. -/
theorem flow_error (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ns, reciprocalSum ns ≤ T → ∀ i,
      |moments ns i-flow (reciprocalSum ns) i| ≤ K*squares ns := by
  obtain ⟨C,hC,hlocal⟩ := flow_local_error T
  have globalBound (ns : List ℕ) (H : reciprocalSum ns ≤ T) (i : Fin 7) :
      |moments ns i-flow (reciprocalSum ns) i| ≤ C*exp (4*reciprocalSum ns)*squares ns := by
    induction ns generalizing i with
    | nil =>
      fin_cases i <;> norm_num [moments,flow,flowFields,reciprocalSum,squares,table,monomial,Matrix.cons_val]
    | cons n ns ih =>
      let s := reciprocalSum ns
      let x := h n
      have hs : 0 ≤ s := sum_nonnegative ns
      have hx : 0 ≤ x := (sampling_bounds n).1.le
      have hd := (squares_bounds ns).1
      change s+x ≤ T at H
      have hsT : s ≤ T := by linarith
      have st := stable_step n (moments ns) (flow s)
        (E:=C*exp (4*s)*squares ns) (by positivity) (fun j => ih hsT j) i
      have loc := hlocal n s hs hsT i
      rw [moments_cons]
      change |step n (moments ns) i-flow (s+x) i| ≤ C*exp (4*(s+x))*(squares ns+x^2)
      have e₁ : 1+4*x ≤ exp (4*x) := by linarith [Real.add_one_le_exp (4*x)]
      have e₂ : 1 ≤ exp (4*(s+x)) := Real.one_le_exp (by positivity)
      calc
        _ ≤ |step n (moments ns) i-step n (flow s) i|+
              |step n (flow s) i-flow (s+x) i| := abs_sub_le _ _ _
        _ ≤ (1+4*x)*(C*exp (4*s)*squares ns)+C*x^2 := add_le_add st loc
        _ ≤ exp (4*x)*(C*exp (4*s)*squares ns)+C*x^2*exp (4*(s+x)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right e₁ (by positivity)
          · simpa using mul_le_mul_of_nonneg_left e₂ (show 0 ≤ C*x^2 by positivity)
        _ = _ := by rw [show 4*(s+x)=4*x+4*s by ring,exp_add]; ring
  refine ⟨C*exp (4*T),by positivity,?_⟩
  intro ns H i
  apply (globalBound ns H i).trans
  have hd := (squares_bounds ns).1
  gcongr

open Filter
open scoped Topology

/-- The maximum mesh tending to zero on a bounded time interval suffices for
D₂→0, since D₂≤S max h. The statement uses D₂ directly. -/
theorem continuum_risk {α : Type*} {l : Filter α} (ns : α → List ℕ) {s : ℝ}
    (hs : Tendsto (fun t => reciprocalSum (ns t)) l (𝓝 s))
    (hd : Tendsto (fun t => squares (ns t)) l (𝓝 0)) :
    let μ := s+2*(1-exp (-s/4))
    let m₂ := (7*exp (2*s)+9)/2-s-8*exp (3*s/4)
    Tendsto (fun t => ∫ u, loss u ∂chain (ns t)) l (𝓝 μ) ∧
      Tendsto (fun t => variance loss (chain (ns t))) l (𝓝 (m₂-μ^2)) := by
  obtain ⟨K,_,hK⟩ := flow_error (s+1)
  have hT : ∀ᶠ t in l, reciprocalSum (ns t) ≤ s+1 :=
    (hs.eventually_lt_const (show s < s+1 by linarith)).mono fun _ z => z.le
  have hflow : Continuous flow := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [flow,flowFields,Matrix.cons_val] <;> fun_prop
  have flowLim := (hflow.tendsto s).comp hs
  have hmom : Tendsto (fun t => moments (ns t)) l (𝓝 (flow s)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have dlim : Tendsto (fun t => moments (ns t) i-flow (reciprocalSum (ns t)) i) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      refine squeeze_zero' (.of_forall fun t => abs_nonneg _) (hT.mono fun t h => hK (ns t) h i) ?_
      simpa using hd.const_mul K
    have coord := (tendsto_pi_nhds.mp flowLim) i
    simpa only [Function.comp_def,sub_add_cancel, zero_add] using dlim.add coord
  have mc : Continuous mean := by unfold mean; fun_prop
  have vc : Continuous (fun v => second v-(mean v)^2) := by unfold mean second; fun_prop
  have ml := (mc.tendsto (flow s)).comp hmom
  have vl := (vc.tendsto (flow s)).comp hmom
  have eqm : mean (flow s)=s+2*(1-exp (-s/4)) := rfl
  have eqv : second (flow s)=(7*exp (2*s)+9)/2-s-8*exp (3*s/4) := by
    dsimp [second,flow,flowFields,Matrix.cons_val]; ring
  change Tendsto _ _ (𝓝 (s+2*(1-exp (-s/4)))) ∧ Tendsto _ _ (𝓝 (_-(s+2*(1-exp (-s/4)))^2))
  rw [← eqm,← eqv]
  exact ⟨ml.congr (fun t => (read_risk (ns t)).1.symm),
    vl.congr (fun t => (read_risk (ns t)).2.symm)⟩

end RecursiveGaussianLimits
#print axioms RecursiveGaussianLimits.uniform_risk
#print axioms RecursiveGaussianLimits.continuum_risk

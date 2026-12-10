import OMAReductions.R_mo_387490_R1_H1_R1

noncomputable section

/-! Four changes of sign and matching moments order bilateral Laplace transforms.
We differentiate exponentially tilted signed moments. This proof permits
coincident crossings, including an empty or touching component. -/
namespace CramerCrossings
open MeasureTheory Real ProbabilityTheory Set Filter
open scoped Topology

def poly : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a::r, x => (x-a)*poly r x

def moments (μ : Measure ℝ) : List ℝ → ℕ → ℝ → ℝ
  | [], n, t => ∫ x, x^n * exp (t*x) ∂μ
  | a::r, n, t => moments μ r (n+1) t - a*moments μ r n t

theorem tilt_deriv (μ : Measure ℝ) {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id μ)) (r : List ℝ) (n : ℕ) :
    HasDerivAt (moments μ r n) (moments μ r (n+1) t) t := by
  induction r generalizing n with
  | nil => exact hasDerivAt_integral_pow_mul_exp_real ht n
  | cons a r ih => exact (ih (n+1)).sub ((ih n).const_mul a)

theorem tilt_integrable (μ : Measure ℝ) {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id μ)) (r : List ℝ) (n : ℕ) :
    Integrable (fun x => poly r x*x^n*exp (t*x)) μ := by
  induction r generalizing n with
  | nil => simpa [poly] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht n
  | cons a r ih =>
    convert (ih (n+1)).sub ((ih n).const_mul a) using 1
    ext x
    dsimp [poly];ring

theorem tilt_integral (μ : Measure ℝ) {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id μ)) (r : List ℝ) (n : ℕ) :
    moments μ r n t = ∫ x, poly r x*x^n*exp (t*x) ∂μ := by
  induction r generalizing n with
  | nil => simp [moments,poly]
  | cons a r ih =>
    unfold moments
    rw [ih (n+1),ih n,←integral_const_mul,←integral_sub (tilt_integrable μ ht r (n+1))
      ((tilt_integrable μ ht r n).const_mul a)]
    apply integral_congr_ae
    exact ae_of_all μ (fun x => by dsimp [poly];ring)

def diff (μ ν : Measure ℝ) (r : List ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  moments μ r n t - moments ν r n t

theorem diff_zero (μ ν : Measure ℝ) {k : ℕ}
    (hm : ∀ n<k, (∫ x : ℝ, x^n ∂μ)=(∫ x : ℝ, x^n ∂ν))
    (r : List ℝ) (n : ℕ) (hn : r.length+n<k) : diff μ ν r n 0 = 0 := by
  induction r generalizing n with
  | nil => simpa [diff,moments] using sub_eq_zero.mpr (hm n (by simpa using hn))
  | cons a r ih =>
    have h₁ := ih (n+1) (by simp at hn;omega)
    have h₀ := ih n (by simp at hn;omega)
    unfold diff at *
    simp only [moments]
    rw [sub_eq_zero.mp h₁,sub_eq_zero.mp h₀,sub_self]

theorem shifted_deriv (μ ν : Measure ℝ) {t : ℝ}
    (hm : t ∈ interior (integrableExpSet id μ))
    (hn : t ∈ interior (integrableExpSet id ν)) (r : List ℝ) (a : ℝ) :
    HasDerivAt (fun v => exp (-a*v)*diff μ ν r 0 v)
      (exp (-a*t)*diff μ ν (a::r) 0 t) t := by
  have hd := (tilt_deriv μ hm r 0).sub (tilt_deriv ν hn r 0)
  have he := ((hasDerivAt_id t).const_mul (-a)).exp
  convert! he.mul hd using 1
  simp [diff,moments]
  ring

def Oriented (D : Set ℝ) (f : ℝ→ℝ) : Prop :=
  ∀ t∈D, (0≤t → 0≤f t) ∧ (t≤0 → f t≤0)

private theorem mono {D : Set ℝ} {f u : ℝ→ℝ} (hD : Convex ℝ D)
    (hf : ∀ x∈D, HasDerivAt f (u x) x) (h : ∀ x∈D, 0≤u x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))

private theorem anti {D : Set ℝ} {f u : ℝ→ℝ} (hD : Convex ℝ D)
    (hf : ∀ x∈D, HasDerivAt f (u x) x) (h : ∀ x∈D, u x≤0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))

theorem lower_to_oriented {D : Set ℝ} (hD : Convex ℝ D) (h₀ : (0:ℝ)∈D) {a : ℝ}
    {f h : ℝ→ℝ} (hz : f 0=0)
    (hd : ∀ t∈D, HasDerivAt (fun t => exp (-a*t)*f t) (exp (-a*t)*h t) t)
    (hh : ∀ t∈D, 0≤h t) : Oriented D f := by
  have order := mono hD hd (fun t ht => mul_nonneg (exp_nonneg _) (hh t ht))
  intro t ht
  constructor
  · intro p
    have v := order h₀ ht p
    simp only [hz,mul_zero] at v
    exact nonneg_of_mul_nonneg_right v (exp_pos _)
  · intro p
    have v := order ht h₀ p
    simp only [hz,mul_zero] at v
    exact nonpos_of_mul_nonpos_right v (exp_pos _)

theorem oriented_to_lower {D : Set ℝ} (hD : Convex ℝ D) (h₀ : (0:ℝ)∈D) {a : ℝ}
    {f h : ℝ→ℝ} (hz : f 0=0)
    (hd : ∀ t∈D, HasDerivAt (fun t => exp (-a*t)*f t) (exp (-a*t)*h t) t)
    (hh : Oriented D h) : ∀ t∈D, 0≤f t := by
  intro t ht
  have pos := exp_pos (-a*t)
  rcases le_total 0 t with p|p
  · have order := mono (hD.inter (convex_Ici 0)) (fun t ht => hd t ht.1)
      (fun t ht => mul_nonneg (exp_nonneg _) ((hh t ht.1).1 ht.2))
    have v := order (show (0:ℝ)∈D∩Ici 0 from ⟨h₀,by simp⟩) ⟨ht,p⟩ p
    simp only [hz,mul_zero] at v
    exact nonneg_of_mul_nonneg_right v pos
  · have order := anti (hD.inter (convex_Iic 0)) (fun t ht => hd t ht.1)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) ((hh t ht.1).2 ht.2))
    have v := order ⟨ht,p⟩ (show (0:ℝ)∈D∩Iic 0 from ⟨h₀,by simp⟩) p
    simp only [hz,mul_zero] at v
    exact nonneg_of_mul_nonneg_right v pos

/-- Matching moments zero through three and a four-crossing signed density
order imply bilateral moment-generating-function domination throughout the
common convex interval of exponential integrability. -/
theorem four_crossings (μ ν : Measure ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (hz : (0:ℝ)∈D) (hμ : D ⊆ interior (integrableExpSet id μ))
    (hν : D ⊆ interior (integrableExpSet id ν))
    (hm : ∀ n<4, (∫ x : ℝ, x^n ∂μ)=(∫ x : ℝ, x^n ∂ν))
    (a b c d : ℝ)
    (hcross : ∀ t∈D,
      (∫ x, poly [d,c,b,a] x * exp (t*x) ∂ν) ≤
        ∫ x, poly [d,c,b,a] x * exp (t*x) ∂μ) :
    ∀ t∈D, mgf id ν t ≤ mgf id μ t := by
  have h4 (t : ℝ) (ht : t∈D) : 0≤diff μ ν [d,c,b,a] 0 t := by
    unfold diff
    rw [tilt_integral μ (hμ ht),tilt_integral ν (hν ht)]
    simpa using sub_nonneg.mpr (hcross t ht)
  have step (r : List ℝ) (v t : ℝ) (ht : t∈D) := shifted_deriv μ ν (hμ ht) (hν ht) r v
  have h3 := lower_to_oriented hD hz (diff_zero μ ν hm [c,b,a] 0 (by norm_num)) (step [c,b,a] d) h4
  have h2 := oriented_to_lower hD hz (diff_zero μ ν hm [b,a] 0 (by norm_num)) (step [b,a] c) h3
  have h1 := lower_to_oriented hD hz (diff_zero μ ν hm [a] 0 (by norm_num)) (step [a] b) h2
  have h0 := oriented_to_lower hD hz (diff_zero μ ν hm [] 0 (by decide)) (step [] a) h1
  intro t ht
  simpa [diff,moments,mgf] using sub_nonneg.mp (h0 t ht)

end CramerCrossings

namespace CramerCrossings
open MeasureTheory Real Set

theorem half_interval {S : Set ℝ} {f A : ℝ→ℝ} {p : ℝ} (hp : p∈S)
    (hc : IsCompact {x ∈ S | A x≤f x})
    (hv : Convex ℝ {x ∈ S | A x≤f x}) :
    ∃ u∈S, ∃ v∈S, u≤v ∧ ∀ x∈S, 0≤(x-u)*(x-v)*(A x-f x) := by
  let K := {x ∈ S | A x≤f x}
  by_cases hn : K.Nonempty
  · let u := sInf K
    let v := sSup K
    have hu : u ∈ K := hc.sInf_mem hn
    have hv' : v ∈ K := hc.sSup_mem hn
    have e : K=Icc u v := eq_Icc_of_connected_compact (hv.isConnected hn) hc
    have huv : u≤v := (e ▸ hu : u∈Icc u v).2
    refine ⟨u,hu.1,v,hv'.1,huv,?_⟩
    intro x hx
    by_cases h : x∈K
    · have h' : x∈Icc u v := e ▸ h
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h'.1) (sub_nonpos.mpr h'.2))
        (sub_nonpos.mpr h.2)
    · have h' : ¬(u≤x ∧ x≤v) := by intro he;exact h (e.symm ▸ (show x∈Icc u v from he))
      have pair : 0≤(x-u)*(x-v) := by
        rcases lt_or_ge x u with hl|hl
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) (sub_nonpos.mpr (hl.le.trans huv))
        · exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (le_of_not_ge (fun h => h' ⟨hl,h⟩)))
      exact mul_nonneg pair (sub_nonneg.mpr (le_of_not_ge (fun ha => h ⟨hx,ha⟩)))
  · refine ⟨p,hp,p,hp,le_rfl,fun x hx => mul_nonneg (mul_self_nonneg _) ?_⟩
    exact sub_nonneg.mpr (le_of_not_ge (fun ha => hn ⟨x,hx,ha⟩))

/-- The superlevel set against an exponential is a compact interval, possibly empty. -/
theorem affine_region (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m q : ι→ℝ)
    {S : Set ℝ} (hs : IsClosed S) (hS : Convex ℝ S) (k t : ℝ) :
    let g := fun x : ℝ => if x ∈ Icc l u then exp (⨅ i, m i*x+q i) else 0
    IsCompact {x∈S | exp (k*x+t)≤g x} ∧ Convex ℝ {x∈S | exp (k*x+t)≤g x} := by
  dsimp only
  let T := ⋂ i : ι, {x : ℝ | k*x+t≤ m i*x+q i}
  have hclosed : IsClosed T := isClosed_iInter (fun i => isClosed_le (by fun_prop) (by fun_prop))
  have hconvex : Convex ℝ T := by
    apply convex_iInter;intro i x hx y hy α β hα hβ hab
    change k*x+t≤ m i*x+q i at hx
    change k*y+t≤ m i*y+q i at hy
    change k*(α*x+β*y)+t≤ m i*(α*x+β*y)+q i
    nlinarith [mul_nonneg hα (sub_nonneg.mpr hx),mul_nonneg hβ (sub_nonneg.mpr hy),
      congrArg (fun z : ℝ => (q i-t)*z) hab]
  have e : {x∈S | exp (k*x+t) ≤ if x∈Icc l u then exp (⨅ i, m i*x+q i) else 0}
      = Icc l u ∩ (S∩T) := by
    ext x
    by_cases hx : x∈Icc l u
    · simp only [mem_ofPred_eq,mem_inter_iff,hx,if_true,true_and,Real.exp_le_exp,T,mem_iInter,le_ciInf_iff (Set.finite_range (fun i => m i*x+q i)).bddBelow]
    · simp only [mem_ofPred_eq,mem_inter_iff,hx,if_false,false_and,not_le_of_gt (exp_pos _),and_false]
  rw [e]
  exact ⟨isCompact_Icc.inter_right (hs.inter hclosed),(convex_Icc l u).inter (hS.inter hconvex)⟩

/-- A compact log-affine envelope and any positive two-piece
log-affine comparator have a four-crossing product of the required sign. -/
theorem polygonal_crossings (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m q : ι→ℝ)
    (p k₁ t₁ k₂ t₂ : ℝ) :
    let g := fun x : ℝ => if x∈Icc l u then exp (⨅ i, m i*x+q i) else 0
    let A := fun x : ℝ => if x≤p then exp (k₁*x+t₁) else exp (k₂*x+t₂)
    ∃ a b c d : ℝ, a≤b ∧ b≤p ∧ p≤c ∧ c≤d ∧
      ∀ x, 0≤poly [d,c,b,a] x*(A x-g x) := by
  intro g A
  have L := affine_region l u ι m q isClosed_Iic (convex_Iic p) k₁ t₁
  have R := affine_region l u ι m q isClosed_Ici (convex_Ici p) k₂ t₂
  obtain ⟨a,_,b,hb,hab,hl⟩ := half_interval (show p ∈ Iic p by simp) L.1 L.2
  obtain ⟨c,hc,d,_,hcd,hr⟩ := half_interval (show p ∈ Ici p by simp) R.1 R.2
  change b≤p at hb
  change p≤c at hc
  refine ⟨a,b,c,d,hab,hb,hc,hcd,fun x => ?_⟩
  by_cases hx : x≤p
  · have h := hl x hx
    have hcd' := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx.trans hc))
      (sub_nonpos.mpr ((hx.trans hc).trans hcd))
    have eq : A x=exp (k₁*x+t₁) := if_pos hx
    rw [eq]
    calc
      0 ≤ _ := mul_nonneg hcd' h
      _ = _ := by simp only [poly,mul_one,g];ring
  · have hpx := le_of_not_ge hx
    have h := hr x hpx
    have hab' := mul_nonneg (sub_nonneg.mpr ((hab.trans hb).trans hpx)) (sub_nonneg.mpr (hb.trans hpx))
    have eq : A x=exp (k₂*x+t₂) := if_neg hx
    rw [eq]
    calc
      0 ≤ _ := mul_nonneg hab' h
      _ = _ := by simp only [poly,mul_one,g];ring

end CramerCrossings

namespace CramerCrossings
open MeasureTheory Real Set ProbabilityTheory
open scoped ENNReal

def density (f : ℝ→ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem integral_density {f : ℝ→ℝ} (hf : Measurable f) (hn : ∀ x,0≤f x) (v : ℝ→ℝ) :
    (∫ x, v x ∂density f) = ∫ x, f x*v x := by
  unfold density
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal,hn,smul_eq_mul]

theorem integrable_density {f : ℝ→ℝ} (hf : Measurable f) (hn : ∀ x,0≤f x) (v : ℝ→ℝ) :
    Integrable v (density f) ↔ Integrable (fun x => f x*v x) := by
  unfold density
  rw [integrable_withDensity_iff_integrable_smul₀' hf.ennreal_ofReal.aemeasurable
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal,hn,smul_eq_mul]

theorem order_densities {D : Set ℝ} (hD : Convex ℝ D) (hz : (0:ℝ)∈D) (g A : ℝ→ℝ)
    (mg : Measurable g) (mA : Measurable A) (ng : ∀ x, 0≤g x) (nA : ∀ x,0≤A x)
    (hA : D⊆interior (integrableExpSet id (density A)))
    (hg : D⊆interior (integrableExpSet id (density g)))
    (hm : ∀ n<4, (∫ x, A x*x^n)=(∫ x, g x*x^n)) (a b c d : ℝ)
    (hc : ∀ x, 0≤poly [d,c,b,a] x*(A x-g x)) :
    ∀ t∈D, (∫ x, g x*exp (t*x)) ≤ ∫ x, A x*exp (t*x) := by
  let r := [d,c,b,a]
  have mom (n : ℕ) (hn : n<4) : (∫ x : ℝ, x^n ∂density A) = ∫ x : ℝ, x^n ∂density g := by
    rw [integral_density mA nA,integral_density mg ng];exact hm n hn
  have good (t : ℝ) (ht : t∈D) :
      (∫ x, poly r x*exp (t*x) ∂density g) ≤ ∫ x, poly r x*exp (t*x) ∂density A := by
    have ig : Integrable (fun x => poly r x*exp (t*x)) (density g) := by
      simpa using tilt_integrable (density g) (hg ht) r 0
    have iA : Integrable (fun x => poly r x*exp (t*x)) (density A) := by
      simpa using tilt_integrable (density A) (hA ht) r 0
    rw [integral_density mg ng,integral_density mA nA]
    apply integral_mono ((integrable_density mg ng _).mp ig) ((integrable_density mA nA _).mp iA)
    intro x
    have h : 0≤poly r x*(A x-g x)*exp (t*x) := mul_nonneg (hc x) (exp_nonneg _)
    linarith only [h]
  intro t ht
  have h := four_crossings (density A) (density g) hD hz hA hg mom a b c d good t ht
  simpa [mgf,integral_density mg ng,integral_density mA nA] using h

theorem compact_tilt (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m q : ι→ℝ) :
    let g := fun x : ℝ => if x∈Icc l u then exp (⨅ i, m i*x+q i) else 0
    integrableExpSet id (density g)=univ := by
  intro g
  have mg : Measurable g := (Measurable.iInf (fun i : ι => by fun_prop :
    ∀ i : ι, Measurable (fun x : ℝ => m i*x+q i)) ).exp.ite measurableSet_Icc measurable_const
  have ng (x : ℝ) : 0≤g x := by dsimp [g];split_ifs <;> positivity
  apply eq_univ_of_forall;intro t
  change Integrable (fun x : ℝ => exp (t*x)) (density g)
  rw [integrable_density mg ng]
  let i := Classical.choice (inferInstance : Nonempty ι)
  let major := fun x : ℝ => exp (m i*x+q i)*exp (t*x)
  have hi : Integrable ((Icc l u).indicator major) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous major).continuousOn.integrableOn_compact isCompact_Icc)
  apply hi.mono' (mg.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ng x) (exp_nonneg _))]
  by_cases hx : x∈Icc l u
  · rw [indicator_of_mem hx]
    dsimp [major,g];rw [if_pos hx]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ciInf_le
      (Set.finite_range (fun j => m j*x+q j)).bddBelow i)) (exp_nonneg _)
  · simp only [g,if_neg hx,indicator_of_notMem hx,zero_mul,le_rfl]

end CramerCrossings

namespace CramerCrossings
open MeasureTheory Real Set ProbabilityTheory
open scoped ENNReal Topology

/-- Two exponential pieces with independent heights. A zero height allows
one-sided distributions in the same moment-generating-function formula. -/
def tent (p k₁ k₂ h₁ h₂ x : ℝ) : ℝ :=
  if x≤p then h₁*exp (k₁*(x-p)) else h₂*exp (k₂*(x-p))

theorem tent_measurable (p k₁ k₂ h₁ h₂ : ℝ) : Measurable (tent p k₁ k₂ h₁ h₂) :=
  Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

theorem tent_nonneg (p k₁ k₂ : ℝ) {h₁ h₂ : ℝ} (h₁p : 0≤h₁) (h₂p : 0≤h₂) (x : ℝ) :
    0≤tent p k₁ k₂ h₁ h₂ x := by unfold tent;split_ifs <;> positivity

theorem tent_exp_integral (p k₁ k₂ h₁ h₂ t : ℝ) (hl : 0<k₁+t) (hr : k₂+t<0) :
    Integrable (fun x => tent p k₁ k₂ h₁ h₂ x*exp (t*x)) ∧
    (∫ x, tent p k₁ k₂ h₁ h₂ x*exp (t*x)) = exp (p*t)*(h₁/(k₁+t)-h₂/(k₂+t)) := by
  let left := fun x : ℝ => (h₁*exp (-(k₁*p)))*exp ((k₁+t)*x)
  let right := fun x : ℝ => (h₂*exp (-(k₂*p)))*exp ((k₂+t)*x)
  have f : (fun x => tent p k₁ k₂ h₁ h₂ x*exp (t*x)) =
      fun x : ℝ => (Iic p).indicator left x + (Ioi p).indicator right x := by
    funext x
    have shift (k : ℝ) : exp (k*(x-p))*exp (t*x) = exp (-(k*p))*exp ((k+t)*x) := by
      rw [←exp_add,←exp_add];congr 1;ring
    by_cases hx : x≤p
    · simp only [tent,if_pos hx,indicator_of_mem (show x∈Iic p from hx),
        indicator_of_notMem (show x∉Ioi p from not_lt.mpr hx),add_zero,left,mul_assoc,shift]
    · simp only [tent,if_neg hx,indicator_of_notMem (show x∉Iic p from hx),
        indicator_of_mem (show x∈Ioi p from lt_of_not_ge hx),zero_add,right,mul_assoc,shift]
  have il : Integrable ((Iic p).indicator left) := (integrable_indicator_iff measurableSet_Iic).mpr
    ((integrableOn_exp_mul_Iic hl p).const_mul _)
  have ir : Integrable ((Ioi p).indicator right) := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi hr p).const_mul _)
  rw [f]
  refine ⟨il.add ir,?_⟩
  rw [integral_add il ir,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi]
  simp only [left,right,integral_const_mul,integral_exp_mul_Iic hl p,integral_exp_mul_Ioi hr p]
  have comb (k : ℝ) : exp (-(k*p))*exp ((k+t)*p) = exp (p*t) := by
    rw [←exp_add];congr 1;ring
  have term (k h : ℝ) : h*exp (-(k*p))*(exp ((k+t)*p)/(k+t)) =
      exp (p*t)*(h/(k+t)) := by
    calc
      _ = (exp (-(k*p))*exp ((k+t)*p))*(h/(k+t)) := by ring
      _ = _ := by rw [comb]
  rw [neg_div,mul_neg,term,term];ring

theorem tent_domain (p k₁ k₂ : ℝ) {h₁ h₂ : ℝ} (h₁p : 0≤h₁) (h₂p : 0≤h₂) :
    Ioo (-k₁) (-k₂) ⊆ interior (integrableExpSet id (density (tent p k₁ k₂ h₁ h₂))) := by
  apply interior_maximal _ isOpen_Ioo
  intro t ht
  change Integrable (fun x : ℝ => exp (t*x)) (density _)
  rw [integrable_density (tent_measurable ..) (tent_nonneg _ _ _ h₁p h₂p)]
  exact (tent_exp_integral p k₁ k₂ h₁ h₂ t (by linarith [ht.1]) (by linarith [ht.2])).1

theorem tent_mgf (p k₁ k₂ : ℝ) {h₁ h₂ : ℝ} (h₁p : 0≤h₁) (h₂p : 0≤h₂) {t : ℝ}
    (ht : t∈Ioo (-k₁) (-k₂)) :
    mgf id (density (tent p k₁ k₂ h₁ h₂)) t = exp (p*t)*(h₁/(k₁+t)-h₂/(k₂+t)) := by
  rw [mgf,integral_density (tent_measurable ..) (tent_nonneg _ _ _ h₁p h₂p)]
  exact (tent_exp_integral p k₁ k₂ h₁ h₂ t (by linarith [ht.1]) (by linarith [ht.2])).2

/-- Exact signed moment comparison for two exponential pieces with strictly
positive heights. -/
theorem polygonal_mgf (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m q : ι→ℝ)
    (p k₁ k₂ h₁ h₂ : ℝ) (hpos₁ : 0<h₁) (hpos₂ : 0<h₂) (hk₁ : 0<k₁) (hk₂ : k₂<0) :
    let g := fun x : ℝ => if x∈Icc l u then exp (⨅ i, m i*x+q i) else 0
    let A := tent p k₁ k₂ h₁ h₂
    (∀ n<4, (∫ x, A x*x^n)=(∫ x, g x*x^n)) →
      ∀ t∈Ioo (-k₁) (-k₂), (∫ x, g x*exp (t*x)) ≤ exp (p*t)*(h₁/(k₁+t)-h₂/(k₂+t)) := by
  intro g A hm
  have meas : Measurable g := (Measurable.iInf (fun i : ι => by fun_prop :
    ∀ i : ι, Measurable (fun x : ℝ => m i*x+q i))).exp.ite measurableSet_Icc measurable_const
  have non (x : ℝ) : 0≤g x := by dsimp [g];split_ifs <;> positivity
  have hg : Ioo (-k₁) (-k₂) ⊆ interior (integrableExpSet id (density g)) := by
    rw [compact_tilt l u ι m q,interior_univ];exact subset_univ _
  obtain ⟨a,b,c,d,_,_,_,_,hc⟩ := polygonal_crossings l u ι m q p k₁
    (log h₁-k₁*p) k₂ (log h₂-k₂*p)
  have eq (x : ℝ) : A x =
      if x≤p then exp (k₁*x+(log h₁-k₁*p)) else exp (k₂*x+(log h₂-k₂*p)) := by
    have e (k H : ℝ) (hH : 0<H) : H*exp (k*(x-p))=exp (k*x+(log H-k*p)) := by
      nth_rewrite 1 [←exp_log hH]
      rw [←exp_add];congr 1;ring
    dsimp [A,tent];split_ifs <;> first | exact e _ _ hpos₁ | exact e _ _ hpos₂
  intro t ht
  refine (order_densities (convex_Ioo ..) (show (0:ℝ)∈Ioo (-k₁) (-k₂) from
    ⟨by linarith,by linarith⟩) g A meas (tent_measurable ..) non (tent_nonneg _ _ _ hpos₁.le hpos₂.le)
    (tent_domain _ _ _ hpos₁.le hpos₂.le) hg hm a b c d (fun x => by rw [eq];exact hc x) t ht).trans_eq ?_
  exact (tent_exp_integral p k₁ k₂ h₁ h₂ t (by linarith [ht.1]) (by linarith [ht.2])).2

end CramerCrossings

/-! The first three moments of a translation of a difference of two
exponentials, read from its bilateral moment-generating function. -/

namespace CramerMomentFit
open Real ProbabilityTheory MeasureTheory Filter Set
open scoped Topology

private theorem eq_derivs {u v du dv : ℝ→ℝ} {z : ℝ} (h : u =ᶠ[𝓝 z] v)
    (hu : ∀ᶠ t in 𝓝 z, HasDerivAt u (du t) t)
    (hv : ∀ᶠ t in 𝓝 z, HasDerivAt v (dv t) t) : du =ᶠ[𝓝 z] dv := by
  filter_upwards [h.deriv,hu,hv] with t ht du dv
  simpa only [du.deriv,dv.deriv] using ht

theorem rational_moments (μ : Measure ℝ) (h p L R : ℝ)
    (hint : (0:ℝ)∈interior (integrableExpSet id μ))
    (hr : ∀ᶠ t in 𝓝 (0:ℝ), (1+(L-R)*t-L*R*t^2)*mgf id μ t=h*exp (p*t)) :
    let B := p+R-L
    (∫ _ : ℝ, (1:ℝ) ∂μ)=h ∧ (∫ x : ℝ, x ∂μ)=h*B ∧
    (∫ x : ℝ, x^2 ∂μ)=h*(B^2+L^2+R^2) ∧
    (∫ x : ℝ, x^3 ∂μ)=h*(B^3+3*B*(L^2+R^2)+2*(R^3-L^3)) := by
  let M := fun (n : ℕ) (t : ℝ) => ∫ x : ℝ, x^n*exp (t*x) ∂μ
  let Q := fun t : ℝ => 1+(L-R)*t-L*R*t^2
  let Q' := fun t : ℝ => (L-R)-2*L*R*t
  let Q'' := -2*L*R
  let E := fun t : ℝ => exp (p*t)
  have de (t : ℝ) : HasDerivAt E (p*E t) t := by
    convert ((hasDerivAt_id t).const_mul p).exp using 1 <;> simp [E,mul_comm]
  have dq (t : ℝ) : HasDerivAt Q (Q' t) t := by
    exact (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).const_mul (L-R))).sub
      (((hasDerivAt_id t).pow 2).const_mul (L*R))).congr_deriv (by simp [Q'];ring)
  have dq' (t : ℝ) : HasDerivAt Q' Q'' t := by
    exact ((hasDerivAt_const t (L-R)).sub ((hasDerivAt_id t).const_mul (2*L*R))).congr_deriv (by simp [Q''])
  have dm (n : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (M n) (M (n+1) t) t := by
    filter_upwards [isOpen_interior.eventually_mem hint] with t ht
    exact hasDerivAt_integral_pow_mul_exp_real ht n
  have e0 : (fun t => Q t*M 0 t) =ᶠ[𝓝 (0:ℝ)] (fun t => h*E t) := by
    filter_upwards [hr] with t ht;simpa [M,Q,E,mgf] using ht
  have e1 : (fun t => Q' t*M 0 t+Q t*M 1 t) =ᶠ[𝓝 (0:ℝ)] (fun t => h*(p*E t)) := by
    apply eq_derivs e0
    · filter_upwards [dm 0] with t d0;exact (dq t).mul d0
    · exact Eventually.of_forall (fun t => (de t).const_mul h)
  have e2 : (fun t => Q''*M 0 t+2*Q' t*M 1 t+Q t*M 2 t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => h*(p^2*E t)) := by
    apply eq_derivs e1
    · filter_upwards [dm 0,dm 1] with t d0 d1
      exact (((dq' t).mul d0).add ((dq t).mul d1)).congr_deriv (by ring)
    · filter_upwards with t
      exact (((de t).const_mul p).const_mul h).congr_deriv (by ring)
  have e3 : (fun t => 3*Q''*M 1 t+3*Q' t*M 2 t+Q t*M 3 t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => h*(p^3*E t)) := by
    apply eq_derivs e2
    · filter_upwards [dm 0,dm 1,dm 2] with t d0 d1 d2
      exact (((d0.const_mul Q'').add (((dq' t).const_mul 2).mul d1)).add ((dq t).mul d2)).congr_deriv (by ring)
    · filter_upwards with t
      exact (((de t).const_mul (p^2)).const_mul h).congr_deriv (by ring)
  have z0 := e0.eq_of_nhds
  have z1 := e1.eq_of_nhds
  have z2 := e2.eq_of_nhds
  have z3 := e3.eq_of_nhds
  simp [M,Q,Q',Q'',E] at z0 z1 z2 z3
  dsimp only
  refine ⟨by simpa using z0,?_,?_,?_⟩
  · rw [z0] at z1
    linarith only [z1]
  · rw [z0] at z1 z2
    linear_combination z2 - 2*(L-R)*z1
  · rw [z0] at z1 z2
    linear_combination z3-3*(L-R)*z2+(6*(L-R)^2+6*L*R)*z1

end CramerMomentFit

namespace CramerMomentFit
open Real Set

/-- Exactly the skewness range (-2,2) at a fixed positive standard deviation
is realizable by a genuine two-sided exponential with positive tail scales. -/
theorem fit_scales {σ κ : ℝ} (hs : 0<σ) (hl : -2*σ^3<κ) (hr : κ<2*σ^3) :
    ∃ L R : ℝ, 0<L ∧ 0<R ∧ L^2+R^2=σ^2 ∧ 2*(R^3-L^3)=κ := by
  let F := fun r : ℝ => 2*(r^3-(sqrt (σ^2-r^2))^3)
  have lo : F 0= -2*σ^3 := by simp [F,sqrt_sq hs.le]
  have hi : F σ=2*σ^3 := by simp [F]
  have hk : κ∈Icc (F 0) (F σ) := by rw [lo,hi];exact ⟨hl.le,hr.le⟩
  obtain ⟨r,rr,eq⟩ := intermediate_value_Icc hs.le
    (show ContinuousOn F (Icc 0 σ) by dsimp [F];fun_prop) hk
  have h0 : r≠0 := by rintro rfl;rw [lo] at eq;linarith
  have h1 : r≠σ := by rintro rfl;rw [hi] at eq;linarith
  have rpos := lt_of_le_of_ne rr.1 (Ne.symm h0)
  have rlt := lt_of_le_of_ne rr.2 h1
  have hv : 0<σ^2-r^2 := by nlinarith [mul_pos (sub_pos.mpr rlt) (add_pos hs rpos)]
  exact ⟨sqrt (σ^2-r^2),r,sqrt_pos.mpr hv,rpos,by rw [sq_sqrt hv.le];ring,eq⟩

theorem scales_to_tilt {L R : ℝ} (hl : 0<L) (hr : 0<R) :
    let a := (R-L)/(L+R)
    let s := 2*L*R/(L+R);
    (-1 : ℝ)<a ∧ a<1 ∧ 0<s ∧ s/(1+a)=L ∧ s/(1-a)=R ∧
      ∀ c : ℝ, (1+L*c)*(1-R*c)*(1-a^2)=1-(a+s*c)^2 := by
  dsimp only
  have h := add_pos hl hr
  have hal : -1 < (R-L)/(L+R) := (lt_div_iff₀ h).mpr (by linarith)
  have har : (R-L)/(L+R)<1 := (div_lt_iff₀ h).mpr (by linarith)
  have hplus : 1+(R-L)/(L+R)≠0 := by linarith
  have hminus : 1-(R-L)/(L+R)≠0 := by linarith
  refine ⟨hal,har,by positivity,?_,?_,fun c => ?_⟩
  · apply (div_eq_iff hplus).mpr;field_simp;ring
  · apply (div_eq_iff hminus).mpr;field_simp;ring
  · field_simp;ring

end CramerMomentFit

namespace CramerCalibration
open CramerCrossings CramerMomentFit MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal Topology

def raw (f : ℝ→ℝ) (n : ℕ) := ∫ x, f x*x^n
def central (f : ℝ→ℝ) (B : ℝ) (n : ℕ) := ∫ x, f x*(x-B)^n

def data (f : ℝ→ℝ) (H B V K : ℝ) : Prop :=
  raw f 0=H ∧ raw f 1=H*B ∧ raw f 2=H*(B^2+V) ∧ raw f 3=H*(B^3+3*B*V+K)

def rate (L : ℝ) : ℝ := if L=0 then 1 else L⁻¹
def height (L h : ℝ) : ℝ := if L=0 then 0 else h
def reference (H p L R : ℝ) :=
  tent p (rate L) (-(rate R)) (height L (H/(L+R))) (height R (H/(L+R)))

theorem rate_pos {z : ℝ} (h : 0≤z) : 0<rate z := by
  unfold rate;split_ifs with hz
  · exact one_pos
  · exact inv_pos.mpr (lt_of_le_of_ne h (Ne.symm hz))

theorem height_nonneg (z : ℝ) {h : ℝ} (hh : 0≤h) : 0≤height z h := by unfold height;split_ifs <;> positivity

theorem reference_measurable (H p L R : ℝ) : Measurable (reference H p L R) := tent_measurable ..

theorem reference_nonneg {H L R : ℝ} (hH : 0≤H) (hL : 0≤L) (hR : 0≤R) (p x : ℝ) :
    0≤reference H p L R x :=
  tent_nonneg _ _ _ (height_nonneg _ (div_nonneg hH (add_nonneg hL hR)))
    (height_nonneg _ (div_nonneg hH (add_nonneg hL hR))) x

theorem reference_domain {H L R : ℝ} (hH : 0≤H) (hL : 0≤L) (hR : 0≤R) (p : ℝ) :
    Ioo (-(rate L)) (rate R) ⊆ interior (integrableExpSet id (density (reference H p L R))) := by
  simpa [reference] using tent_domain p (rate L) (-(rate R))
    (height_nonneg L (div_nonneg hH (add_nonneg hL hR))) (height_nonneg R (div_nonneg hH (add_nonneg hL hR)))

theorem reference_equation {H L R : ℝ} (hH : 0≤H) (hL : 0≤L) (hR : 0≤R)
    (hn : 0<L+R) (p t : ℝ) (ht : t∈Ioo (-(rate L)) (rate R)) :
    (1+(L-R)*t-L*R*t^2)*mgf id (density (reference H p L R)) t = H*exp (p*t) := by
  have ht' : t∈Ioo (-(rate L)) (-(-(rate R))) := by simpa using ht
  have eq := tent_mgf p (rate L) (-(rate R)) (height_nonneg L (div_nonneg hH hn.le))
    (height_nonneg R (div_nonneg hH hn.le)) ht'
  change (1+(L-R)*t-L*R*t^2)*mgf id (density (tent p _ _ _ _)) t=_
  rw [eq]
  have h₁ : rate L+t≠0 := by linarith [ht.1]
  have h₂ : -(rate R)+t≠0 := by linarith [ht.2]
  have dl (z : ℝ) (hz : z≠0) (hb : z⁻¹+t≠0) : 1+z*t≠0 := by
    convert mul_ne_zero hz hb using 1
    field_simp
  have dr (z : ℝ) (hz : z≠0) (hb : -z⁻¹+t≠0) : -1+z*t≠0 := by
    convert mul_ne_zero hz hb using 1
    field_simp
  by_cases l0 : L=0
  · subst L
    have r0 : R≠0 := by linarith
    simp [rate,height,r0] at h₁ h₂ ⊢
    field_simp [r0,h₂,dr R r0 h₂];ring
  · by_cases r0 : R=0
    · subst R
      simp [rate,height,l0] at h₁ h₂ ⊢
      field_simp [l0,h₁,dl L l0 h₁]
    · simp only [rate,height,if_neg l0,if_neg r0] at h₁ h₂ ⊢
      field_simp [l0,r0,hn.ne',h₁,h₂,dl L l0 h₁,dr R r0 h₂];ring

theorem reference_data {H L R : ℝ} (hH : 0≤H) (hL : 0≤L) (hR : 0≤R)
    (hn : 0<L+R) (p : ℝ) :
    data (reference H p L R) H (p+R-L) (L^2+R^2) (2*(R^3-L^3)) := by
  have hz : (0:ℝ)∈Ioo (-(rate L)) (rate R) := ⟨neg_neg_of_pos (rate_pos hL),rate_pos hR⟩
  have eq := rational_moments (density (reference H p L R)) H p L R (reference_domain hH hL hR p hz)
    ((isOpen_Ioo.eventually_mem hz).mono (fun t ht => reference_equation hH hL hR hn p t ht))
  obtain ⟨e0,e1,e2,e3⟩ := eq
  rw [integral_density (reference_measurable ..) (reference_nonneg hH hL hR p)] at e0 e1 e2 e3
  simpa [data,raw,add_assoc] using And.intro e0 (And.intro e1 (And.intro e2 e3))

theorem central_two_three {g : ℝ→ℝ} (hm : Measurable g) (hn : ∀ x,0≤g x)
    (ht : (0:ℝ)∈interior (integrableExpSet id (density g))) (B : ℝ) :
    central g B 2=raw g 2-2*B*raw g 1+B^2*raw g 0 ∧
    central g B 3=raw g 3-3*B*raw g 2+3*B^2*raw g 1-B^3*raw g 0 := by
  have h (r : List ℝ) : moments (density g) r 0 0 = ∫ x, g x*poly r x := by
    rw [tilt_integral _ ht,integral_density hm hn];simp
  have m (n : ℕ) : moments (density g) [] n 0 = raw g n := by
    rw [moments,integral_density hm hn];simp [raw]
  have e₂ := h [B,B]
  have e₃ := h [B,B,B]
  have con (r : List ℝ) (v : ℝ) (n : ℕ) : moments (density g) (v::r) n 0 = moments (density g) r (n+1) 0-v*moments (density g) r n 0 := rfl
  simp only [con,Nat.reduceAdd] at e₂ e₃
  simp only [m] at e₂ e₃
  have f₂ : (fun x => g x*poly [B,B] x) = fun x => g x*(x-B)^2 := by
    funext x;dsimp [poly];ring
  have f₃ : (fun x => g x*poly [B,B,B] x) = fun x => g x*(x-B)^3 := by
    funext x;dsimp [poly];ring
  rw [f₂] at e₂;rw [f₃] at e₃
  unfold central
  constructor
  · rw [←e₂];ring
  · rw [←e₃];ring

end CramerCalibration

namespace CramerCalibration
open CramerCrossings CramerMomentFit MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem cubic_integral {f : ℝ→ℝ} (hm : Measurable f) (hn : ∀ x,0≤f x)
    (ht : (0:ℝ)∈interior (integrableExpSet id (density f))) (a b c : ℝ) :
    (∫ x, f x*poly [c,b,a] x) =
      raw f 3-(a+b+c)*raw f 2+(a*b+a*c+b*c)*raw f 1-a*b*c*raw f 0 := by
  have e := tilt_integral (density f) ht [c,b,a] 0
  rw [integral_density hm hn] at e
  simp only [zero_mul,exp_zero,pow_zero,mul_one] at e
  have con (r : List ℝ) (v : ℝ) (n : ℕ) : moments (density f) (v::r) n 0 =
      moments (density f) r (n+1) 0-v*moments (density f) r n 0 := rfl
  have m (n : ℕ) : moments (density f) [] n 0 = raw f n := by
    rw [moments,integral_density hm hn];simp [raw]
  rw [←e];simp only [con,Nat.reduceAdd,m];ring

theorem raw_three_lt {g A : ℝ→ℝ} (mg : Measurable g) (mA : Measurable A)
    (ng : ∀ x,0≤g x) (nA : ∀ x,0≤A x)
    (ig : (0:ℝ)∈interior (integrableExpSet id (density g)))
    (iA : (0:ℝ)∈interior (integrableExpSet id (density A)))
    (h0 : raw A 0=raw g 0) (h1 : raw A 1=raw g 1) (h2 : raw A 2=raw g 2)
    (a b c B : ℝ) (h : ∀ x,0≤poly [c,b,a] x*(A x-g x))
    (hs : ∀ x>B,0<poly [c,b,a] x*(A x-g x)) : raw g 3<raw A 3 := by
  let P := poly [c,b,a]
  have ip {f : ℝ→ℝ} (m : Measurable f) (n : ∀ x,0≤f x)
      (i : (0:ℝ)∈interior (integrableExpSet id (density f))) : Integrable (fun x => f x*P x) := by
    apply (integrable_density m n P).mp
    simpa [P] using tilt_integrable (density f) i [c,b,a] 0
  have ipA := ip mA nA iA
  have ipg := ip mg ng ig
  let J := fun x => A x*P x-g x*P x
  have ji : Integrable J := ipA.sub ipg
  have j0 (x : ℝ) : J x=P x*(A x-g x) := by dsimp [J];ring
  have jj (x : ℝ) : 0≤J x := (j0 x).symm ▸ h x
  have supp : Ioi B⊆Function.support J := by
    intro x hx
    exact ((hs x hx).trans_eq (j0 x).symm).ne'
  have jp : 0<∫ x, J x := (integral_pos_iff_support_of_nonneg jj ji).mpr
    (lt_of_lt_of_le (by simp : (0:ℝ≥0∞)<volume (Ioi B)) (measure_mono supp))
  change 0<∫ x, A x*P x-g x*P x at jp
  rw [integral_sub ipA ipg,cubic_integral mA nA iA,cubic_integral mg ng ig,h0,h1,h2] at jp
  linarith only [jp]

theorem skew_upper (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m q : ι→ℝ)
    {H B σ κ : ℝ} (hH : 0<H) (hσ : 0<σ) :
    let g := fun x : ℝ => if x∈Icc l u then exp (⨅ i, m i*x+q i) else 0
    data g H B (σ^2) κ → κ<2*σ^3 := by
  intro g hg
  let p := B-σ
  let A := reference H p 0 σ
  have r := reference_data hH.le (show (0:ℝ)≤0 by rfl) hσ.le (by simpa using hσ : 0<0+σ) p
  have ra : data A H B (σ^2) (2*σ^3) := by simpa [p,A] using r
  have mg : Measurable g := (Measurable.iInf (fun i : ι => by fun_prop :
    ∀ i : ι, Measurable (fun x : ℝ => m i*x+q i))).exp.ite measurableSet_Icc measurable_const
  have ng (x : ℝ) : 0≤g x := by dsimp [g];split_ifs <;> positivity
  have ig : (0:ℝ)∈interior (integrableExpSet id (density g)) := by
    rw [compact_tilt l u ι m q,interior_univ];trivial
  have iA : (0:ℝ)∈interior (integrableExpSet id (density A)) :=
    reference_domain hH.le (show (0:ℝ)≤0 by rfl) hσ.le p
      ⟨neg_neg_of_pos (rate_pos le_rfl),rate_pos hσ.le⟩
  let k := -σ⁻¹
  let h := H/σ
  have hp : 0<h := div_pos hH hσ
  let v := log h-k*p
  have eq (x : ℝ) : A x=if x≤p then 0 else exp (k*x+v) := by
    dsimp only [A,reference,tent]
    by_cases hx : x≤p
    · simp [hx,height]
    · simp only [if_neg hx,height,rate,if_neg hσ.ne',zero_add]
      change h*exp (k*(x-p))=exp (k*x+v)
      nth_rewrite 1 [←exp_log hp];rw [←exp_add];dsimp [v];congr 1;ring
  have reg := affine_region l u ι m q isClosed_Ici (convex_Ici p) k v
  obtain ⟨a,ha,b,hb,hab,hgood⟩ := half_interval (show p∈Ici p by simp) reg.1 reg.2
  change p≤a at ha
  change p≤b at hb
  have sign (x : ℝ) : 0≤poly [b,a,p] x*(A x-g x) := by
    rw [eq]
    by_cases hx : x≤p
    · rw [if_pos hx,zero_sub];simp only [poly,mul_one]
      have t := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx.trans hb)) (sub_nonpos.mpr (hx.trans ha))
      have z := mul_nonpos_of_nonneg_of_nonpos t (sub_nonpos.mpr hx)
      simpa only [mul_assoc] using mul_nonneg_of_nonpos_of_nonpos z (neg_nonpos.mpr (ng x))
    · rw [if_neg hx]
      have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) (hgood x (le_of_not_ge hx))
      calc
        0 ≤ _ := hh
        _ = _ := by simp only [poly,mul_one,g];ring
  let bound := max u (max p (max a b))
  have strict (x : ℝ) (hx : bound<x) : 0<poly [b,a,p] x*(A x-g x) := by
    obtain ⟨hu,hp',ha',hb'⟩ : u<x ∧ p<x ∧ a<x ∧ b<x := by simpa [bound,max_lt_iff] using hx
    have gx : g x=0 := if_neg (fun hx => not_lt_of_ge hx.2 hu)
    simp only [poly,mul_one,eq,if_neg (not_le_of_gt hp'),gx,sub_zero]
    exact mul_pos (mul_pos (sub_pos.mpr hb') (mul_pos (sub_pos.mpr ha') (sub_pos.mpr hp'))) (exp_pos _)
  obtain ⟨g0,g1,g2,g3⟩ := hg
  obtain ⟨a0,a1,a2,a3⟩ := ra
  have lt := raw_three_lt mg (reference_measurable ..) ng (reference_nonneg hH.le le_rfl hσ.le p)
    ig iA (a0.trans g0.symm) (a1.trans g1.symm) (a2.trans g2.symm) p a b bound sign strict
  rw [g3,a3] at lt
  exact lt_of_add_lt_add_left ((mul_lt_mul_iff_right₀ hH).mp lt)

end CramerCalibration

namespace CramerCalibration
open CramerCrossings CramerMomentFit MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem raw_reflect (f : ℝ→ℝ) (n : ℕ) :
    raw (fun x => f (-x)) n=(-1:ℝ)^n*raw f n := by
  unfold raw
  calc
    _ = ∫ x : ℝ, f x*(-x)^n := by
      simpa only [neg_neg] using integral_neg_eq_self (fun x : ℝ => f x*(-x)^n) (μ:=volume)
    _ = ∫ x : ℝ, (-1:ℝ)^n*(f x*x^n) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp;rw [show -x=(-1:ℝ)*x by ring,mul_pow];ring)
    _ = _ := integral_const_mul ..

theorem skew_lower (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m q : ι→ℝ)
    {H B σ κ : ℝ} (hH : 0<H) (hσ : 0<σ) :
    let g := fun x : ℝ => if x∈Icc l u then exp (⨅ i, m i*x+q i) else 0
    data g H B (σ^2) κ → -2*σ^3<κ := by
  intro g hg
  have e : (fun x => g (-x)) =
      (fun x : ℝ => if x∈Icc (-u) (-l) then exp (⨅ i, (-m i)*x+q i) else 0) := by
    funext x
    have h : -x∈Icc l u ↔ x∈Icc (-u) (-l) := by simp only [mem_Icc];constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [g,h,mul_neg,neg_mul]
  obtain ⟨e0,e1,e2,e3⟩ := hg
  have hr : data (fun x => g (-x)) H (-B) (σ^2) (-κ) := by
    unfold data;simp only [raw_reflect,e0,e1,e2,e3];constructor
    · ring
    · refine ⟨by ring,by ring,by ring⟩
  rw [e] at hr
  have h := skew_upper (-u) (-l) ι (fun i => -m i) q hH hσ hr
  linarith only [h]

/-- A nondegenerate envelope has strictly positive mass and variance. -/
theorem compact_data (l u : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (m q : ι→ℝ) (hlu : l<u) :
    let g := fun x : ℝ => if x∈Icc l u then exp (⨅ i, m i*x+q i) else 0
    ∃ H B σ κ : ℝ, 0<H ∧ 0<σ ∧ data g H B (σ^2) κ ∧
      central g B 2=H*σ^2 ∧ central g B 3=H*κ := by
  intro g
  have mg : Measurable g := (Measurable.iInf (fun i : ι => by fun_prop :
    ∀ i : ι, Measurable (fun x : ℝ => m i*x+q i))).exp.ite measurableSet_Icc measurable_const
  have ng (x : ℝ) : 0≤g x := by dsimp [g];split_ifs <;> positivity
  have pos (x : ℝ) (hx : x∈Ioo l u) : 0<g x := by
    dsimp [g];rw [if_pos (Ioo_subset_Icc_self hx)];exact exp_pos _
  have ig : (0:ℝ)∈interior (integrableExpSet id (density g)) := by rw [compact_tilt l u ι m q,interior_univ];trivial
  have pi : 0<volume (Ioo l u) := by rw [Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  have gi : Integrable g := by
    have a := (integrable_density mg ng (fun x : ℝ => x^0*exp (0*x))).mp
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet ig 0)
    simpa using a
  let H := raw g 0
  have hp : 0<H := by
    have sp : Ioo l u⊆Function.support g := fun x hx => (pos x hx).ne'
    simpa [H,raw] using (integral_pos_iff_support_of_nonneg ng gi).mpr (pi.trans_le (measure_mono sp))
  let B := raw g 1/H
  have first : raw g 1=H*B := by dsimp [B];field_simp
  have vpos : 0<central g B 2 := by
    let J := fun x : ℝ => g x*(x-B)^2
    have ji : Integrable J := by
      have a := (integrable_density mg ng (fun x => poly [B,B] x * x^0*exp (0*x))).mp (tilt_integrable _ ig [B,B] 0)
      simpa [J,poly,pow_two,mul_assoc] using a
    have sn : Ioo l u \ {B} ⊆ Function.support J := by
      intro x hx
      have ne : x≠B := hx.2
      exact (mul_pos (pos x hx.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))).ne'
    have ss : 0<volume (Ioo l u \ {B}) := by rw [measure_sdiff_null (measure_singleton B)];exact pi
    exact (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (ng x) (sq_nonneg _)) ji).mpr
      (ss.trans_le (measure_mono sn))
  let σ := sqrt (central g B 2/H)
  let κ := central g B 3/H
  have hs : 0<σ := sqrt_pos.mpr (div_pos vpos hp)
  have v : central g B 2=H*σ^2 := by dsimp [σ];rw [sq_sqrt (div_pos vpos hp).le];field_simp
  have k : central g B 3=H*κ := by dsimp [κ];field_simp
  have ce := central_two_three mg ng ig B
  have vari : raw g 2=H*(B^2+σ^2) := by
    have eq := ce.1
    change _ = raw g 2-2*B*raw g 1+B^2*H at eq
    rw [v,first] at eq
    linarith only [eq]
  have third : raw g 3=H*(B^3+3*B*σ^2+κ) := by
    have eq := ce.2
    change _ = raw g 3-3*B*raw g 2+3*B^2*raw g 1-B^3*H at eq
    rw [k,vari,first] at eq
    linarith only [eq]
  exact ⟨H,B,σ,κ,hp,hs,⟨rfl,first,vari,third⟩,v,k⟩

end CramerCalibration

open MeasureTheory Real Set ProbabilityTheory CramerCrossings CramerMomentFit CramerCalibration
open scoped ENNReal Topology

theorem OMA.solution : OMA.R_mo_387490_R1_H1_R1.H1 := by
  intro l u ι _ _ m q hlu g
  obtain ⟨H,B,σ,κ,hH,hσ,stats,hvar,hthird⟩ := compact_data l u ι m q hlu
  change data g H B (σ^2) κ at stats
  change central g B 2=H*σ^2 at hvar
  change central g B 3=H*κ at hthird
  obtain ⟨L,R,hL,hR,hV,hK⟩ := fit_scales hσ (skew_lower l u ι m q hH hσ stats)
    (skew_upper l u ι m q hH hσ stats)
  let a := (R-L)/(L+R)
  let s := 2*L*R/(L+R)
  let b := B-R+L
  have loc : b+R-L=B := by dsimp [b];ring
  obtain ⟨hal,har,hs,left,right,eq⟩ := scales_to_tilt hL hR
  change s/(1+a)=L at left
  change s/(1-a)=R at right
  have g0 : raw g 0=H := stats.1
  have mass : (∫ x, g x)=H := by simpa [raw] using g0
  refine ⟨a,b,s,hal,har,hs,?_,?_⟩
  · dsimp only
    rw [left,right,loc,mass,hV,hK]
    refine ⟨?_,?_,?_⟩
    · simpa [raw,mul_comm] using stats.2.1
    · simpa [central,mul_comm] using hvar
    · simpa [central,mul_comm] using hthird
  intro c hc₁ hc₂
  have hplus : 0<1+a := by linarith
  have hminus : 0<1-a := by linarith
  have eL : s=L*(1+a) := (div_eq_iff hplus.ne').mp left
  have eR : s=R*(1-a) := (div_eq_iff hminus.ne').mp right
  have hl : 0<1+L*c := by
    apply pos_of_mul_pos_left (b:=1+a) _ hplus.le
    rw [show (1+L*c)*(1+a)=1+(a+s*c) by rw [eL];ring];linarith
  have hr : 0<1-R*c := by
    apply pos_of_mul_pos_left (b:=1-a) _ hminus.le
    rw [show (1-R*c)*(1-a)=1-(a+s*c) by rw [eR];ring];linarith
  have dom : c∈Ioo (-L⁻¹) R⁻¹ := by
    constructor
    · rw [←one_div,neg_div',div_lt_iff₀ hL];nlinarith
    · rw [←one_div,lt_div_iff₀ hR];nlinarith
  let A := reference H b L R
  let v := H/(L+R)
  have hv : 0<v := div_pos hH (add_pos hL hR)
  have da := reference_data hH.le hL.le hR.le (add_pos hL hR) b
  rw [loc,hV,hK] at da
  have dA : data A H B (σ^2) κ := da
  have same (n : ℕ) (hn : n<4) : raw A n=raw g n := by
    interval_cases n
    · exact dA.1.trans stats.1.symm
    · exact dA.2.1.trans stats.2.1.symm
    · exact dA.2.2.1.trans stats.2.2.1.symm
    · exact dA.2.2.2.trans stats.2.2.2.symm
  have ten : A=tent b L⁻¹ (-R⁻¹) v v := by simp [A,reference,rate,height,hL.ne',hR.ne',v]
  have dom' : c∈Ioo (-(L⁻¹)) (-(-R⁻¹)) := by simpa using dom
  have raw_eq (n : ℕ) (hn : n<4) :
      (∫ x, tent b L⁻¹ (-R⁻¹) v v x*x^n)=(∫ x, g x*x^n) := by
    rw [←ten];exact same n hn
  have bound := polygonal_mgf l u ι m q b L⁻¹ (-R⁻¹) v v hv hv
    (inv_pos.mpr hL) (neg_neg_of_pos (inv_pos.mpr hR)) raw_eq c dom'
  have domA : c∈Ioo (-(rate L)) (rate R) := by simpa [rate,hL.ne',hR.ne'] using dom
  have e := reference_equation hH.le hL.le hR.le (add_pos hL hR) b c domA
  change (1+(L-R)*c-L*R*c^2)*mgf id (density A) c=H*exp (b*c) at e
  rw [ten,tent_mgf b L⁻¹ (-R⁻¹) hv.le hv.le dom'] at e
  let Q := (1+L*c)*(1-R*c)
  have hQ : 0<Q := mul_pos hl hr
  have hT : exp (b*c)*(v/(L⁻¹+c)-v/(-R⁻¹+c))=H*exp (b*c)/Q := by
    apply (eq_div_iff hQ.ne').mpr
    convert e using 1
    dsimp [Q]
    ring
  have ha : 0<1-a^2 := by nlinarith [mul_pos hplus hminus]
  have heq : Q*(1-a^2)=1-(a+s*c)^2 := eq c
  have ht : 1-(a+s*c)^2≠0 := heq ▸ (mul_pos hQ ha).ne'
  have result : (∫ x, g x*exp (c*x)) ≤ H*(exp (c*b)*((1-a^2)/(1-(a+s*c)^2))) := by
    apply bound.trans_eq
    rw [hT,←heq,mul_comm b c]
    field_simp [ha.ne',hQ.ne']
  have mg : Measurable g := (Measurable.iInf (fun i : ι => by fun_prop :
    ∀ i : ι, Measurable (fun x : ℝ => m i*x+q i))).exp.ite measurableSet_Icc measurable_const
  have ng (x : ℝ) : 0≤g x := by dsimp [g];split_ifs <;> positivity
  have ig (t : ℝ) : Integrable (fun x => g x*exp (t*x)) := by
    apply (integrable_density mg ng (fun x : ℝ => exp (t*x))).mp
    have ht : t∈integrableExpSet id (density g) := by rw [compact_tilt l u ι m q];trivial
    exact ht
  have ig₀ : Integrable g := by simpa using ig 0
  have igc : Integrable (fun y => exp (c*y)*g y) := by simpa only [mul_comm (g _)] using ig c
  rw [←ofReal_integral_eq_lintegral_ofReal igc (ae_of_all _ (fun x => mul_nonneg (exp_nonneg _) (ng x))),
    ←ofReal_integral_eq_lintegral_ofReal ig₀ (ae_of_all _ ng),mass,←ENNReal.ofReal_mul hH.le]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_comm (g _)] using result

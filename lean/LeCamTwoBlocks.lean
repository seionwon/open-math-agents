import Mathlib

/-!
# A sharp two-block version of the convex-mixture Le Cam bound

The saddle-point proof below adapts the finite gap pairing of @mjkang-estrella
in lefttosolve2/open-math-agents PR 185671, commit
0acb7fcbf370feea9ee9374b620a734dca685d04 (Apache-2.0), to an arbitrary
gap. The two-bit calibration replaces the two nested majority votes.
-/
namespace LeCamTwoBlocks
open Set
open scoped BigOperators
variable {X : Type*} [Fintype X]

def curve (u v w x : ℝ) : ℝ := u*(1-x)^2 + 2*v*x*(1-x) + w*x^2

def Box (u v w : ℝ) : Prop := 0 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ 1

lemma curve_mono {u v w a b : ℝ} (h : Box u v w) (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a ≤ b) : curve u v w a ≤ curve u v w b := by
  have diff : curve u v w b - curve u v w a =
      (b-a)*((v-u)*(2-a-b)+(w-v)*(a+b)) := by unfold curve; ring
  apply sub_nonneg.mp
  rw [diff]
  exact mul_nonneg (sub_nonneg.mpr hab) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr h.2.1) (by linarith [ha.2,hb.2]))
    (mul_nonneg (sub_nonneg.mpr h.2.2.1) (add_nonneg ha.1 hb.1)))

lemma low {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) (hs : p+q < 1) :
    ∃ u v w, Box u v w ∧ curve u v w p = (1+p-q)/2 ∧ curve u v w q = (1-p+q)/2 := by
  let d := (1-p)*(1-q)
  let u := (1-p-q)^2/(2*d)
  let v := 1 - (p*(1-p)+q*(1-q))/(4*d)
  have p1 : 0 < 1-p := by linarith [hq.1]
  have q1 : 0 < 1-q := by linarith [hp.1]
  have hd : 0 < d := mul_pos p1 q1
  have hv : v ≤ 1 := by
    exact sub_le_self _ (div_nonneg (add_nonneg (mul_nonneg hp.1 p1.le)
      (mul_nonneg hq.1 q1.le)) (by positivity))
  have uv : u ≤ v := by
    have eq : (v-u)*(4*d) = 2*d+(1-p-q)*(p+q) := by
      dsimp [u,v,d]
      field_simp [p1.ne',q1.ne']
      ring
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left (b := 4*d) _ (by positivity)
    rw [eq]
    exact add_nonneg (by positivity) (mul_nonneg (by linarith) (add_nonneg hp.1 hq.1))
  refine ⟨u,v,1,⟨by dsimp [u]; positivity,uv,hv,le_rfl⟩,?_,?_⟩ <;>
    dsimp [curve,u,v,d] <;> field_simp [p1.ne',q1.ne'] <;> ring

theorem calibration {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    ∃ u v w, Box u v w ∧ curve u v w p = (1+p-q)/2 ∧ curve u v w q = (1-p+q)/2 := by
  rcases lt_trichotomy (p+q) 1 with h|h|h
  · exact low hp hq h
  · refine ⟨0,1/2,1,by norm_num [Box],?_,?_⟩ <;> unfold curve <;> nlinarith
  · obtain ⟨u,v,w,hu,h₀,h₁⟩ := low (p := 1-q) (q := 1-p)
      ⟨by linarith [hq.2],by linarith [hq.1]⟩ ⟨by linarith [hp.2],by linarith [hp.1]⟩ (by linarith)
    have flip (x : ℝ) : curve (1-w) (1-v) (1-u) x = 1-curve u v w (1-x) := by
      unfold curve; ring
    refine ⟨1-w,1-v,1-u,⟨by linarith [hu.2.2.2],by linarith [hu.2.2.1],
      by linarith [hu.2.1],by linarith [hu.1]⟩,?_,?_⟩
    · rw [flip,h₁]; ring
    · rw [flip,h₀]; ring

def avg (p t : X → ℝ) : ℝ := ∑ i, p i*t i
noncomputable def tv (p q : X → ℝ) : ℝ := ∑ i, max (q i-p i) 0
def productLaw (p : X → ℝ) (x : X × X) := p x.1 * p x.2
def mix (u v w a b : ℝ) := u*(1-a)*(1-b) + v*((1-a)*b+a*(1-b)) + w*a*b

lemma mix_bounds {u v w a b : ℝ} (h : Box u v w) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    mix u v w a b ∈ Icc 0 1 := by
  have hu := h.1
  have hv := hu.trans h.2.1
  have hw := hv.trans h.2.2.1
  have p₀ := sub_nonneg.mpr ha.2
  have q₀ := sub_nonneg.mpr hb.2
  have ka := ha.1
  have kb := hb.1
  constructor
  · unfold mix; positivity
  · have complement : 1-mix u v w a b = mix (1-u) (1-v) (1-w) a b := by unfold mix; ring
    apply sub_nonneg.mp
    rw [complement]
    have t := sub_nonneg.mpr h.2.2.2
    have s := sub_nonneg.mpr (h.2.2.1.trans h.2.2.2)
    have r := sub_nonneg.mpr (h.2.1.trans (h.2.2.1.trans h.2.2.2))
    unfold mix; positivity

lemma avg_range {p t : X → ℝ} (hp : p ∈ stdSimplex ℝ X) (ht : t ∈ Icc 0 1) :
    avg p t ∈ Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (ht.1 i),?_⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hp.1 i) (ht.2 i)).trans hp.2.le

lemma avg_mix (p t : X → ℝ) (law : p ∈ stdSimplex ℝ X) (u v w : ℝ) :
    avg (productLaw p) (fun x => mix u v w (t x.1) (t x.2)) = curve u v w (avg p t) := by
  let on := ∑ i, p i * t i
  let off := ∑ i, p i * (1-t i)
  have comp : off = 1-on := by
    simp only [off,on,mul_sub,mul_one,Finset.sum_sub_distrib,law.2]
  have term (i j : X) : p i*p j*mix u v w (t i) (t j) =
      u*((p i*(1-t i))*(p j*(1-t j))) + v*((p i*(1-t i))*(p j*t j)) +
      v*((p i*t i)*(p j*(1-t j))) + w*((p i*t i)*(p j*t j)) := by unfold mix; ring
  unfold avg productLaw
  rw [Fintype.sum_prod_type]
  simp only [term,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  change u*(off*off) + v*(off*on) + v*(on*off) + w*(on*on) = curve u v w on
  rw [comp]
  unfold curve
  ring

private noncomputable def gap (p q t : X → ℝ) := ∑ i, (q i-p i)*t i

private theorem gap_eq (p q t : X → ℝ) : gap p q t = avg q t - avg p t := by
  simp [gap, avg, sub_mul, Finset.sum_sub_distrib]

private theorem gap_le (p q : X → ℝ) {t : X → ℝ} (ht : t ∈ Icc 0 1) :
    gap p q t ≤ tv p q := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 ≤ q i - p i
  · rw [max_eq_left h]
    exact mul_le_of_le_one_right h (ht.2 i)
  · rw [max_eq_right (le_of_not_ge h)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (ht.1 i)

private theorem achieves (p q : X → ℝ) : ∃ t ∈ Icc (0 : X → ℝ) 1, gap p q t = tv p q := by
  classical
  let t (i : X) : ℝ := if p i ≤ q i then 1 else 0
  refine ⟨t, ⟨fun i => by dsimp [t]; split <;> norm_num, fun i => by dsimp [t]; split <;> norm_num⟩, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  simp only [t]
  split_ifs with h
  · rw [mul_one, max_eq_left (sub_nonneg.mpr h)]
  · rw [mul_zero, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

private theorem gap_mix_q (p q r t : X → ℝ) (a b : ℝ) (hab : a+b=1) :
    gap p (a • q + b • r) t = a * gap p q t + b * gap p r t := by
  unfold gap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(p i * t i) * (congrArg (fun z => z) hab).symm

private theorem gap_mix_t (p q t u : X → ℝ) (a b : ℝ) :
    gap p q (a • t + b • u) = a * gap p q t + b * gap p q u := by
  unfold gap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem separate (δ : ℝ) (p : X → ℝ) (B : Set (X → ℝ)) (hB : B.Nonempty)
    (hlaw : B ⊆ stdSimplex ℝ X) (hsep : ∀ q ∈ convexHull ℝ B, δ ≤ tv p q) :
    ∃ t ∈ Icc (0 : X → ℝ) 1, ∀ q ∈ B, δ ≤ gap p q t := by
  let C := closure (convexHull ℝ B)
  let U := Icc (0 : X → ℝ) 1
  have hC : Convex ℝ C := (convex_convexHull ℝ B).closure
  have hU : Convex ℝ U := convex_Icc _ _
  have inc : B ⊆ C := (subset_convexHull ℝ B).trans subset_closure
  have kC : IsCompact C := (isCompact_stdSimplex ℝ X).of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min hlaw (convex_stdSimplex ℝ X)) (isClosed_stdSimplex ℝ X))
  have sepC : ∀ q ∈ C, δ ≤ tv p q := by
    apply closure_minimal (t := {q | δ ≤ tv p q}) (fun q hq => hsep q hq)
    apply isClosed_le continuous_const
    unfold tv
    fun_prop
  obtain ⟨q,hq,t,ht,hs⟩ := Sion.exists_isSaddlePointOn (f := gap p) (hB.mono inc) hC kC
    (fun t _ => by apply ContinuousOn.lowerSemicontinuousOn; unfold gap; fun_prop)
    (fun t _ => (show ConvexOn ℝ C (fun q => gap p q t) from
      ⟨hC,fun q _ r _ a b _ _ hab => (gap_mix_q p q r t a b hab).le⟩).quasiconvexOn)
    hU (show U.Nonempty from ⟨0, le_rfl, by intro i; norm_num⟩) isCompact_Icc
    (fun q _ => by apply ContinuousOn.upperSemicontinuousOn; unfold gap; fun_prop)
    (fun q _ => (show ConcaveOn ℝ U (gap p q) from
      ⟨hU,fun t _ u _ a b _ _ _ => (gap_mix_t p q t u a b).ge⟩).quasiconcaveOn)
  obtain ⟨u,hu,heq⟩ := achieves p q
  refine ⟨t,ht, fun r hr => (sepC q hq).trans ?_⟩
  rw [← heq]
  exact hs r (inc hr) u hu

/-- All accuracies, arbitrary composite alternatives: the convex-mixture
certificate for one observation block suffices for the balanced risk target
on two independent blocks drawn from the same law. -/
theorem two_blocks {δ : ℝ} (hδ : δ ∈ Icc 0 1) (p : X → ℝ) (hp : p ∈ stdSimplex ℝ X)
    (B : Set (X → ℝ)) (hB : B ⊆ stdSimplex ℝ X)
    (cert : ∀ q ∈ convexHull ℝ B, δ ≤ tv p q) :
    ∃ t ∈ Icc (0 : X × X → ℝ) 1,
      avg (productLaw p) t ≤ (1-δ)/2 ∧ ∀ q ∈ B, (1+δ)/2 ≤ avg (productLaw q) t := by
  classical
  by_cases nonempty : B.Nonempty
  · obtain ⟨v,hv,gapV⟩ := separate δ p B nonempty hB cert
    let a := avg p v
    let b := a+δ
    have ha : a ∈ Icc 0 1 := avg_range hp hv
    have dominates (q) (hq : q ∈ B) : b ≤ avg q v := by
      have h := gapV q hq
      rw [gap_eq] at h
      dsimp [a,b]; linarith
    obtain ⟨q₀,hq₀⟩ := nonempty
    have hb : b ∈ Icc 0 1 := ⟨add_nonneg ha.1 hδ.1,
      (dominates q₀ hq₀).trans (avg_range (hB hq₀) hv).2⟩
    obtain ⟨u,c,w,order,f₀,f₁⟩ := calibration ha hb
    let t : X × X → ℝ := fun x => mix u c w (v x.1) (v x.2)
    have box (x : X × X) : t x ∈ Icc 0 1 :=
      mix_bounds order ⟨hv.1 _,hv.2 _⟩ ⟨hv.1 _,hv.2 _⟩
    refine ⟨t,⟨fun x => (box x).1,fun x => (box x).2⟩,?_,?_⟩
    · change avg (productLaw p) (fun x => mix u c w (v x.1) (v x.2)) ≤ _
      rw [avg_mix p v hp]
      change curve u c w a ≤ _
      rw [f₀]; dsimp [b]; linarith
    · intro q hq
      change _ ≤ avg (productLaw q) (fun x => mix u c w (v x.1) (v x.2))
      rw [avg_mix q v (hB hq)]
      have hm := curve_mono order hb (avg_range (hB hq) hv) (dominates q hq)
      rw [f₁] at hm
      dsimp [b] at hm
      linarith
  · refine ⟨0,⟨le_rfl,fun i => by norm_num⟩,?_,fun q hq => (nonempty ⟨q,hq⟩).elim⟩
    simp [avg]
    linarith [hδ.2]

/-- Necessity of the same certificate for a one-block test. -/
theorem necessary {δ : ℝ} (p : X → ℝ) (B : Set (X → ℝ)) (t : X → ℝ)
    (ht : t ∈ Icc 0 1) (h₀ : avg p t ≤ (1-δ)/2) (h₁ : ∀ q ∈ B, (1+δ)/2 ≤ avg q t) :
    ∀ q ∈ convexHull ℝ B, δ ≤ tv p q := by
  let C := {q : X → ℝ | δ ≤ gap p q t}
  have sub : B ⊆ C := by
    intro q hq
    change δ ≤ gap p q t
    rw [gap_eq]
    linarith [h₁ q hq]
  have convex : Convex ℝ C := by
    intro q hq r hr a b ha hb sum
    change δ ≤ gap p (a • q + b • r) t
    rw [gap_mix_q _ _ _ _ _ _ sum]
    change δ ≤ gap p q t at hq
    change δ ≤ gap p r t at hr
    calc
      δ = a*δ + b*δ := by rw [← add_mul,sum,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hq ha) (mul_le_mul_of_nonneg_left hr hb)
  intro q hq
  exact ((convexHull_min sub convex) hq).trans (gap_le p q ht)

/-- I.i.d. product distribution on an actual length-n sample vector. -/
def iid {A : Type*} (n : ℕ) (q : A → ℝ) (x : Fin n → A) := ∏ i, q (x i)

lemma iid_law {A : Type*} [Fintype A] (n : ℕ) {q : A → ℝ} (law : q ∈ stdSimplex ℝ A) :
    iid n q ∈ stdSimplex ℝ (Fin n → A) := by
  refine ⟨fun x => Finset.prod_nonneg (fun i _ => law.1 _),?_⟩
  simpa [iid,law.2] using (Fintype.sum_pow q n).symm

def halves {A : Type*} (n : ℕ) :
    (Fin (n+n) → A) ≃ (Fin n → A) × (Fin n → A) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma iid_halves {A : Type*} (n : ℕ) (q : A → ℝ) (x : Fin (n+n) → A) :
    iid (n+n) q x = productLaw (iid n q) (halves n x) := by
  exact Fin.prod_univ_add (fun i => q (x i))

lemma avg_halves {A : Type*} [Fintype A] (n : ℕ) (q : A → ℝ)
    (t : (Fin n → A) × (Fin n → A) → ℝ) :
    avg (iid (n+n) q) (fun x => t (halves n x)) = avg (productLaw (iid n q)) t := by
  unfold avg
  simp only [iid_halves]
  exact (halves n).sum_comp (fun x => productLaw (iid n q) x*t x)

theorem identity_testing {A : Type*} [Fintype A] (n : ℕ) (D : A → ℝ)
    (lawD : D ∈ stdSimplex ℝ A) (ε δ : ℝ) (hδ : δ ∈ Icc 0 1) :
    let alternatives := {q ∈ stdSimplex ℝ A | ε ≤ tv D q}
    let cert := ∀ Q ∈ convexHull ℝ (iid n '' alternatives), δ ≤ tv (iid n D) Q
    ((∃ u ∈ Icc (0 : (Fin n → A) → ℝ) 1, avg (iid n D) u ≤ (1-δ)/2 ∧
      ∀ q ∈ alternatives, (1+δ)/2 ≤ avg (iid n q) u) → cert) ∧
    (cert → ∃ u ∈ Icc (0 : (Fin (n+n) → A) → ℝ) 1, avg (iid (n+n) D) u ≤ (1-δ)/2 ∧
      ∀ q ∈ alternatives, (1+δ)/2 ≤ avg (iid (n+n) q) u) := by
  classical
  dsimp only
  let A₁ := {q ∈ stdSimplex ℝ A | ε ≤ tv D q}
  let B := iid n '' A₁
  have law : B ⊆ stdSimplex ℝ (Fin n → A) := by
    rintro _ ⟨q,hq,rfl⟩
    exact iid_law n hq.1
  constructor
  · rintro ⟨u,hu,hn,ha⟩
    apply necessary (iid n D) B u hu hn
    rintro _ ⟨q,hq,rfl⟩
    exact ha q hq
  · intro witness
    obtain ⟨v,hv,hn,ha⟩ := two_blocks hδ (iid n D) (iid_law n lawD) B law witness
    refine ⟨fun x => v (halves n x),⟨fun x => hv.1 _,fun x => hv.2 _⟩,?_,?_⟩
    · simpa only [avg_halves] using hn
    · intro q hq
      rw [avg_halves]
      exact ha _ ⟨q,hq,rfl⟩

end LeCamTwoBlocks

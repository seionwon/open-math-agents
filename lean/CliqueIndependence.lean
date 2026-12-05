import Mathlib

/-! The largest clique-free induced vertex set at the sparse critical scale.
MathOverflow 401380. Credit: @seionwon.

One more hyperedge decreases the maximum independent-set size precisely
when all its vertices lie in every maximizer. This gives the exact
interpolation derivative in the accompanying argument. -/
open Finset Set Filter
open scoped BigOperators Topology
namespace CliqueIndependence

section Finite
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Hypergraph (V : Type*) := Finset (Finset V)

def independent (H : Hypergraph V) (S : Finset V) := ∀ e∈H, ¬ e⊆S

open Classical in
noncomputable def alpha (H : Hypergraph V) : ℕ :=
  (Finset.univ.filter (independent H)).sup Finset.card

open Classical in
noncomputable def forced (H : Hypergraph V) : Finset V :=
  Finset.univ.filter (fun v => ∀ S, independent H S → S.card = alpha H → v∈S)

omit [DecidableEq V] in
theorem card_le_alpha {H : Hypergraph V} {S : Finset V} (hs : independent H S) :
    S.card ≤ alpha H := by
  classical
  exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)

omit [DecidableEq V] in
theorem attains (H : Hypergraph V) (hH : ∅ ∉ H) :
    ∃ S, independent H S ∧ S.card=alpha H := by
  classical
  have he : independent H ∅ := by
    intro e he hem
    have : e=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hem hx)
    exact hH (this ▸ he)
  let C := Finset.univ.filter (independent H)
  have hC : C.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  obtain ⟨S,hS,heq⟩ := Finset.exists_mem_eq_sup C hC Finset.card
  exact ⟨S,(Finset.mem_filter.mp hS).2,heq.symm⟩

omit [DecidableEq V] in
theorem alpha_anti {H K : Hypergraph V} (h : H⊆K) (hK : ∅ ∉ K) : alpha K ≤ alpha H := by
  obtain ⟨S,hS,he⟩ := attains K hK
  rw [← he]
  exact card_le_alpha (fun e he => hS e (h he))

private theorem lower_insert {H : Hypergraph V} {e : Finset V} (hH : ∅∉H) (he : e.Nonempty) :
    alpha H ≤ alpha (insert e H)+1 := by
  obtain ⟨S,hS,hs⟩ := attains H hH
  by_cases h : e⊆S
  · obtain ⟨v,hv⟩ := he
    have hi : independent (insert e H) (S.erase v) := by
      intro f hf hfS
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact (Finset.notMem_erase _ _) (hfS hv)
      · exact hS _ hf (hfS.trans (Finset.erase_subset _ _))
    have hd := card_le_alpha hi
    rw [Finset.card_erase_of_mem (h hv),hs] at hd
    omega
  · have hi : independent (insert e H) S := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact h
      · exact hS _ hf
    have hd := card_le_alpha hi
    omega

theorem insertion_loss {H : Hypergraph V} {e : Finset V} (hH : ∅∉H) (he : e.Nonempty) :
    alpha (insert e H) + (if e ⊆ forced H then 1 else 0) = alpha H := by
  classical
  have hn : ∅∉insert e H := by simp [he.ne_empty.symm,hH]
  have ha := alpha_anti (Finset.subset_insert e H) hn
  have hb := lower_insert hH he
  by_cases h : e⊆forced H
  · rw [if_pos h]
    have neq : alpha (insert e H) ≠ alpha H := by
      intro heq
      obtain ⟨S,hS,hs⟩ := attains _ hn
      have hS' : independent H S := fun f hf => hS f (Finset.mem_insert_of_mem hf)
      apply hS e (Finset.mem_insert_self _ _)
      intro v hv
      exact (Finset.mem_filter.mp (h hv)).2 S hS' (hs.trans heq)
    omega
  · rw [if_neg h,add_zero]
    obtain ⟨v,hve,hv⟩ := Finset.not_subset.mp h
    have hn' : ¬ (∀ S, independent H S → S.card=alpha H → v∈S) := by
      intro hh
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    push Not at hn'
    obtain ⟨S,hS,hs,hvS⟩ := hn'
    have hS' : independent (insert e H) S := by
      intro f hf hin
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hvS (hin hve)
      · exact hS f hf hin
    exact le_antisymm ha (hs ▸ card_le_alpha hS')

theorem isolated_forced (H : Hypergraph V) (v : V) (hv : ∀ e∈H, v∉e) :
    v∈forced H := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro S hS hs
  by_contra hn
  have hS' : independent H (insert v S) := by
    intro e he hi
    apply hS e he
    intro x hx
    rcases Finset.mem_insert.mp (hi hx) with rfl | hh
    · exact (hv e he hx).elim
    · exact hh
  have hle := card_le_alpha hS'
  rw [Finset.card_insert_of_notMem hn,hs] at hle
  omega
end Finite

/-- The exponent for two intersecting cliques is largest for overlap 2 or t−1. -/
theorem overlap_exponent {t j : ℝ} (ht : 0<t) (hj : 2≤j) (hj' : j≤t-1) :
    2-j+j*(j-1)/t ≤ 2/t := by
  apply (le_div_iff₀ ht).mpr
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hj')]

/-- The two ways of exposing a random added edge compare by convexity of the t-th power. -/
theorem two_block_power (t : ℕ) {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (hx : 0≤x) (hy : 0≤y) :
    (a*x+b*y)^t ≤ a*x^t+b*y^t := by
  exact (convexOn_pow (𝕜:=ℝ) t).2 hx hy ha hb hab

/-- The finite-sample interpolation error normalized by n vanishes at the clique scale. -/
theorem edit_density_zero {t : ℝ} (ht : 2<t) :
    Tendsto (fun n : ℕ => ((n:ℝ)^(2/t))/(n:ℝ)) atTop (𝓝 0) := by
  have hp : 0 < 1-2/t := by have := (div_lt_one (by linarith : 0<t)).mpr ht; linarith
  have hh := tendsto_rpow_neg_atTop hp
  have he : (fun n : ℕ => (n:ℝ)^(-(1-2/t))) =ᶠ[atTop] fun n : ℕ => ((n:ℝ)^(2/t))/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0:ℝ)<n := by exact_mod_cast hn
    rw [show -(1-2/t) = 2/t-1 by ring, Real.rpow_sub hpos, Real.rpow_one]
  exact (hh.comp tendsto_natCast_atTop_atTop).congr' he

/-- Fekete's lemma on superadditive sizes bounded by the number of vertices. -/
theorem density_limit (A : ℕ→ℝ) (hA : ∀ m n, A m+A n ≤ A (m+n))
    (hu : ∀ n, A n≤n) : ∃ L : ℝ, Tendsto (fun n : ℕ => A n/n) atTop (𝓝 L) := by
  have hs : Subadditive (fun n => -(A n)) := fun m n => by change -A (m+n) ≤ -A m + -A n; linarith [hA m n]
  have hb : BddBelow (Set.range (fun n : ℕ => -A n/(n:ℝ))) := by
    refine ⟨-1,?_⟩
    rintro _ ⟨n,rfl⟩
    rcases n with _|n
    · simp
    · apply (le_div_iff₀ (by positivity : (0:ℝ)<(n+1:ℕ))).mpr
      linarith [hu (n+1)]
  refine ⟨-hs.lim,?_⟩
  simpa only [neg_div,neg_neg] using (hs.tendsto_lim hb).neg

/-- The derivative of the subcritical tree formula after implicit differentiation. -/
theorem subcritical_derivative (k : ℕ) {intensity b bp : ℝ}
    (hder : bp*(1+((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ)*intensity*b^(k+1)) = -((k+2:ℕ):ℝ)*b^(k+2)) :
    bp+((k+1:ℕ):ℝ)*b^(k+2)+((k+1:ℕ):ℝ)*intensity*((k+2:ℕ):ℝ)*b^(k+1)*bp =
      -b^(k+2) := by
  push_cast at *
  linarith only [hder,show (k:ℝ)+2=(k:ℝ)+1+1 by ring]

noncomputable def update (q x : ℝ) := Real.exp (-q*x)

theorem update_deriv (q x : ℝ) : HasDerivAt (update q) (-q*update q x) x := by
  unfold update
  convert ((hasDerivAt_id x).const_mul (-q)).exp using 1 <;> simp [mul_comm]

theorem twice_deriv (q x : ℝ) :
    HasDerivAt (fun u => update q (update q u))
      (q*(q*update q x)*Real.exp (-(q*update q x))) x := by
  have h := (update_deriv q (update q x)).comp x (update_deriv q x)
  apply h.congr_deriv
  unfold update
  simp only [neg_mul]
  ring

private theorem exp_product_bound (z : ℝ) : z*Real.exp (-z) ≤ Real.exp (-1) := by
  have h : z ≤ Real.exp (z-1) := by simpa using Real.add_one_le_exp (z-1)
  calc
    z*Real.exp (-z) ≤ Real.exp (z-1)*Real.exp (-z) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

/-- Two updates contract by q/e. This holds for all inputs to the transformed recursion. -/
theorem twice_contraction {q : ℝ} (hq : 0≤q) (x y : ℝ) :
    |update q (update q x) - update q (update q y)| ≤ q*Real.exp (-1)*|x-y| := by
  let g := fun x => update q (update q x)
  have h (w : ℝ) : ‖deriv g w‖ ≤ q*Real.exp (-1) := by
    rw [(twice_deriv q w).deriv,Real.norm_eq_abs,abs_of_nonneg (by unfold update; positivity)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (exp_product_bound (q*update q w)) hq
  have hb := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=g) (fun w _ => (twice_deriv q w).differentiableAt) (fun w _ => h w) (x:=y) (y:=x)
    (Set.mem_univ _) (Set.mem_univ _)
  simpa only [Real.norm_eq_abs] using hb

/-- The gap between arbitrary boundary messages after 2L levels has this global bound. -/
theorem iterate_gap {q : ℝ} (hq : 0≤q) (L : ℕ) (x y : ℝ) :
    |(fun u => update q (update q u))^[L] x - (fun u => update q (update q u))^[L] y| ≤
      (q*Real.exp (-1))^L*|x-y| := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ']
    exact (twice_contraction hq _ _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih (mul_nonneg hq (Real.exp_pos (-1)).le))

end CliqueIndependence

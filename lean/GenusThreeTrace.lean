import Mathlib

/-!
A two-sieve orbit formula for the number of curves with a prescribed point count.
Credit: @seionwon. The application to binary octics and plane quartics is in
notes/genus3-count.txt. This file proves the finite orbit and rank identities.
-/
open Finset Polynomial
open scoped BigOperators Polynomial
namespace GenusThreeTrace

section Sieve
variable {P D A : Type*} [DecidableEq P] [DecidableEq D]
variable {R : Type*} [CommRing R]

theorem subset_expansion (s u : Finset P) (hs : s ⊆ u) (z : R) :
    (∑ b ∈ u.powerset, if b ⊆ s then z^b.card else 0)=(1+z)^s.card := by
  have eq : u.powerset.filter (· ⊆ s)=s.powerset := by
    ext b
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨Subset.trans h hs,h⟩⟩
  rw [←sum_filter,eq]
  simpa using (prod_one_add (f:=fun _ : P => z) s).symm

theorem local_sieve (u : Finset P) (v : Finset D) (s : Finset P) (d : Finset D)
    (hs : s ⊆ u) (hd : d ⊆ v) (t : R) :
    (if d=∅ then t^s.card else 0)=∑ b ∈ u.powerset, ∑ c ∈ v.powerset,
      if b ⊆ s ∧ c ⊆ d then (t-1)^b.card*(-1:R)^c.card else 0 := by
  have h : (if d=∅ then t^s.card else 0)=(1+(t-1))^s.card*(1+(-1:R))^d.card := by
    by_cases e : d=∅
    · simp [e]
    · simp [e,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)]
  rw [h,←subset_expansion s u hs,←subset_expansion d v hd,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases hb : b ⊆ s <;> by_cases hc : c ⊆ d <;> simp [hb,hc]

noncomputable def tally (s : Finset A) (pts : A → Finset P) (bad : A → Finset D)
    (b : Finset P) (c : Finset D) :=
  (s.filter fun f => b ⊆ pts f ∧ c ⊆ bad f).card

theorem finite_sieve (s : Finset A) (u : Finset P) (v : Finset D)
    (pts : A → Finset P) (bad : A → Finset D)
    (hp : ∀ f ∈ s, pts f ⊆ u) (hd : ∀ f ∈ s,bad f ⊆ v) (t : R) :
    (∑ f ∈ s, if bad f=∅ then t^(pts f).card else 0) =
      ∑ b ∈ u.powerset, ∑ c ∈ v.powerset,
        ((t-1)^b.card*(-1:R)^c.card)*(tally s pts bad b c:R) := by
  calc
    _ = ∑ f ∈ s, ∑ b ∈ u.powerset, ∑ c ∈ v.powerset,
        if b ⊆ pts f ∧ c ⊆ bad f then (t-1)^b.card*(-1:R)^c.card else 0 :=
      sum_congr rfl fun f hf => local_sieve u v (pts f) (bad f) (hp f hf) (hd f hf) t
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [tally,←sum_boole,mul_sum]
      apply sum_congr rfl
      intro f _
      by_cases h : b ⊆ pts f ∧ c ⊆ bad f <;> simp [h]

omit [DecidableEq P] in
theorem point_coeff (s : Finset A) (pts : A → Finset P) (bad : A → Finset D) (n : ℕ) :
    ((∑ f ∈ s,if bad f=∅ then (X:ℤ[X])^(pts f).card else 0)).coeff n =
      ((s.filter (fun f => bad f=∅ ∧ (pts f).card=n)).card:ℤ) := by
  rw [Polynomial.finsetSum_coeff,←sum_boole]
  apply sum_congr rfl
  intro f _
  by_cases h : bad f=∅ <;> by_cases hn : (pts f).card=n <;> simp [h,hn,coeff_X_pow,Ne.symm]

end Sieve

section Orbit
variable {k V P D G : Type*} [Field k] [Fintype k] [AddCommGroup V] [Module k V] [Fintype V]
    [DecidableEq V] [Group G] [MulAction G V] [Fintype G] [DecidableEq P] [DecidableEq D]

noncomputable def nonzeroMembers (K : Submodule k V) : Finset V := by
  classical exact univ.filter fun v => v ∈ K ∧ v ≠ 0

omit [Fintype k] in
private theorem mem_nonzero (K : Submodule k V) (v : V) :
    v ∈ nonzeroMembers K ↔ v ∈ K ∧ v ≠ 0 := by
  classical simp [nonzeroMembers]

theorem card_nonzero (K : Submodule k V) :
    (nonzeroMembers K).card=(Fintype.card k)^(Module.finrank k K)-1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite _
  let e : ↥(nonzeroMembers K) ≃ {v : K // v ≠ 0} := {
    toFun := fun a => ⟨⟨a.1,((mem_nonzero _ _).mp a.2).1⟩, fun z =>
      ((mem_nonzero _ _).mp a.2).2 (congrArg Subtype.val z)⟩
    invFun := fun a => ⟨a.1.1,(mem_nonzero _ _).mpr ⟨a.1.2,fun z => a.2 (Subtype.ext z)⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h : Fintype.card {v : K // v ≠ 0}=Fintype.card K-1 := by simp
  rw [←Fintype.card_coe,Fintype.card_congr e,h,Module.card_eq_pow_finrank (K:=k) (V:=K)]

noncomputable def fixedNonzero (g : G) : Finset V := by
  classical exact univ.filter fun f => g • f=f ∧ f ≠ 0

omit [Fintype G] in
private theorem mem_fixedNonzero (g : G) (f : V) :
    f ∈ fixedNonzero g ↔ g • f=f ∧ f ≠ 0 := by
  classical simp [fixedNonzero]

set_option maxHeartbeats 1600000 in
/-- The subaction U consists of the nonzero smooth model equations with exactly n
rational points. K g b c is the simultaneous kernel of the fixed-vector equation,
rational evaluation at b, and first-jet vanishing at c. -/
theorem orbit_rank_formula (u : Finset P) (v : Finset D)
    (pts : V → Finset P) (bad : V → Finset D)
    (hp : ∀ f, pts f ⊆ u) (hd : ∀ f, bad f ⊆ v)
    (n : ℕ) (U : SubMulAction G V)
    (hU : ∀ f, f∈U ↔ f≠0 ∧ bad f=∅ ∧ (pts f).card=n)
    (K : G → Finset P → Finset D → Submodule k V)
    (hK : ∀ g b c f, f∈K g b c ↔ g • f=f ∧ b ⊆ pts f ∧ c ⊆ bad f) :
    (Nat.card (Quotient (MulAction.orbitRel G U)):ℤ)*Fintype.card G =
      ∑ g : G, (∑ b ∈ u.powerset, ∑ c ∈ v.powerset,
        ((X-1:ℤ[X])^b.card*(-1:ℤ[X])^c.card)*
          ((Fintype.card k ^ Module.finrank k (K g b c)-1:ℕ):ℤ[X])).coeff n := by
  classical
  let _ : Fintype U := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel G U)) := Fintype.ofFinite _
  let _ : ∀ g : G, Fintype (MulAction.fixedBy U g) := fun _ => Fintype.ofFinite _
  have burn : (Nat.card (Quotient (MulAction.orbitRel G U)):ℤ)*Fintype.card G =
      ∑ g : G,(Fintype.card (MulAction.fixedBy U g):ℤ) := by
    rw [Nat.card_eq_fintype_card,← Nat.cast_mul,←Nat.cast_sum]
    exact_mod_cast (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G U).symm
  rw [burn]
  apply sum_congr rfl
  intro g _
  let s : Finset V := fixedNonzero g
  let models := s.filter fun f => bad f=∅ ∧ (pts f).card=n
  have hh (f : V) : f ∈ models ↔ g • f=f ∧ f∈U := by
    simp only [models,s,mem_filter,mem_fixedNonzero,hU]
    tauto
  let e : MulAction.fixedBy U g ≃ ↥models := {
    toFun := fun a => ⟨a.1.1,(hh _).mpr ⟨congrArg Subtype.val (show g • a.1=a.1 from a.2),a.1.2⟩⟩
    invFun := fun a => ⟨⟨a.1,((hh _).mp a.2).2⟩,Subtype.ext (((hh _).mp a.2).1)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  change (models.card:ℤ)=_
  rw [←point_coeff s pts bad n]
  rw [finite_sieve s u v pts bad (fun f _ => hp f) (fun f _ => hd f)]
  have hc (b : Finset P) (c : Finset D) :
      tally s pts bad b c=Fintype.card k^Module.finrank k (K g b c)-1 := by
    have sets : (s.filter fun f => b ⊆ pts f ∧ c ⊆ bad f)=nonzeroMembers (K g b c) := by
      ext f
      simp only [s,mem_filter,mem_fixedNonzero,mem_nonzero,hK]
      tauto
    exact (congrArg Finset.card sets).trans (card_nonzero (K g b c))
  simp_rw [hc]

end Orbit

section Affine
variable {k V W : Type*} [Field k] [Fintype k] [AddCommGroup V] [Fintype V]
    [Module k V] [AddCommGroup W] [Module k W]

noncomputable def affineSolutions (L : V →ₗ[k] W) (b : W) : Finset V := by
  classical exact univ.filter fun x => L x=b ∧ x≠0

/-- Point evaluation on a hyperelliptic fiber is an affine linear equation. -/
theorem card_affineSolutions (L : V →ₗ[k] W) (b : W)
    [Decidable (b ∈ L.range)] [Decidable (b=0)] :
    (affineSolutions L b).card=
    (if b∈L.range then (Fintype.card k)^Module.finrank k L.ker else 0)-
      (if b=0 then 1 else 0) := by
  classical
  by_cases h0 : b=0
  · subst b
    have h : affineSolutions L 0=nonzeroMembers L.ker := by
      ext x
      simp [affineSolutions,nonzeroMembers,LinearMap.mem_ker]
    rw [h,card_nonzero]
    simp
  by_cases hr : b∈L.range
  · obtain ⟨a,ha⟩ := hr
    have hmem : b∈L.range := ⟨a,ha⟩
    simp only [hmem,h0,if_true,if_false,Nat.sub_zero]
    let _ : Fintype L.ker := Fintype.ofFinite _
    let e : L.ker ≃ ↥(affineSolutions L b) := {
      toFun := fun v => ⟨a+v.1,by
        have hv : L v.1=0 := v.2
        have hsum : L (a+v.1)=b := by simp [ha,hv]
        simp only [affineSolutions,mem_filter,mem_univ,true_and]
        exact ⟨hsum, fun h => h0 (by simpa [h] using hsum.symm)⟩⟩
      invFun := fun x => ⟨x.1-a,by
        have hx : L x.1=b := (mem_filter.mp x.2).2.1
        simp [LinearMap.mem_ker,hx,ha]⟩
      left_inv := fun v => by ext; simp
      right_inv := fun x => by ext; simp }
    rw [←Fintype.card_coe,←Fintype.card_congr e,Module.card_eq_pow_finrank (K:=k) (V:=L.ker)]
  · have he : affineSolutions L b=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hr ⟨x,(mem_filter.mp hx).2.1⟩
    simp [he,hr]

end Affine

theorem five_power_cycle (m : ℕ) : (5:ZMod 16)^m=1 ↔ 4 ∣ m := by
  have reduce : (5:ZMod 16)^m=(5:ZMod 16)^(m%4) := by
    conv_lhs => rw [←Nat.mod_add_div m 4,pow_add,pow_mul,
      show (5:ZMod 16)^4=1 by decide,one_pow,mul_one]
  have test : ∀ r : Fin 4, (5:ZMod 16)^(r:ℕ)=1 ↔ (r:ℕ)=0 := by decide
  rw [reduce,Nat.dvd_iff_mod_eq_zero]
  exact test ⟨m%4,Nat.mod_lt _ (by decide)⟩

/-- Every point of intersection of the two example conics has degree
divisible by four over F5. -/
theorem example_extension_degree {K : Type*} [Field K] [Fintype K] [CharP K 5]
    {m : ℕ} (hcard : Fintype.card K=5^m) {x : K} (hx : x^4=3) : 4∣m := by
  have five : (5:K)=0 := CharP.cast_eq_zero K 5
  have x16 : x^16=1 := by
    rw [show 16=4*4 by decide,pow_mul,hx]
    linear_combination 16*five
  have x8 : x^8≠1 := by
    rw [show 8=4*2 by decide,pow_mul,hx]
    intro h
    have h8 : (8:K)=0 := by linear_combination h
    have hh := (CharP.cast_eq_zero_iff K 5 8).mp h8
    norm_num at hh
  have od : orderOf x ∣ 16 := orderOf_dvd_iff_pow_eq_one.mpr x16
  have nod : ¬orderOf x ∣ 8 := fun h => x8 (orderOf_dvd_iff_pow_eq_one.mp h)
  have bound := Nat.le_of_dvd (by decide : 0<16) od
  have exactOrder : orderOf x=16 := by
    generalize orderOf x=t at od nod bound ⊢
    interval_cases t <;> norm_num at *
  have xn : x≠0 := by rintro rfl; simp at x16
  have dvd : 16 ∣ 5^m-1 := by
    rw [←exactOrder,←hcard]
    exact orderOf_dvd_iff_pow_eq_one.mpr (FiniteField.pow_card_sub_one_eq_one x xn)
  apply (five_power_cycle m).mp
  have h := (ZMod.natCast_eq_zero_iff (5^m-1) 16).mpr dvd
  have positive : 0 < (5:ℕ)^m := by positivity
  rw [Nat.cast_sub (Nat.succ_le_of_lt positive)] at h
  simpa using sub_eq_zero.mp h

#print axioms orbit_rank_formula
#print axioms card_affineSolutions
#print axioms example_extension_degree
end GenusThreeTrace

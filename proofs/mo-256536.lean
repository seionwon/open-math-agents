import OMAStatements.S_mo_256536
import Mathlib

open OMA.S_mo_256536
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical symmDiff

namespace LogisticInterval

theorem count_empty {n : ℕ} (p : Finset (Fin n) → Prop) (h0 : p ∅) :
    (univ.filter p).card = (univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ p A)).card + 1 := by
  classical
  let S := univ.filter fun A : Finset (Fin n) => A.Nonempty ∧ p A
  have he : ∅ ∉ S := by simp [S]
  have eq : univ.filter p = insert ∅ S := by
    ext A
    by_cases ha : A=∅
    · simp [ha,h0]
    · simp [S,ha,Finset.nonempty_iff_ne_empty]
  rw [eq,card_insert_of_notMem he]

theorem endpoints (n k : ℕ) (x : Fin n → ℝ) (u : ℝ) :
    u ∈ interval k x ↔
      k ≤ (univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ subsetMean x A ≤ u)).card ∧
      k ≤ (univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ u ≤ subsetMean x A)).card := by
  classical
  have inner (A : Finset (Fin n)) : subsum x u A = (∑ i ∈ A,x i)-A.card*u := by
    simp [subsum,sum_sub_distrib,nsmul_eq_mul]
  have lo (A : Finset (Fin n)) (hA : A.Nonempty) : subsum x u A ≤ 0 ↔ subsetMean x A ≤ u := by
    rw [inner,sub_nonpos,subsetMean,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hA)),mul_comm u]
  have hi (A : Finset (Fin n)) (hA : A.Nonempty) : 0 ≤ subsum x u A ↔ u ≤ subsetMean x A := by
    rw [inner,sub_nonneg,subsetMean,le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hA)),mul_comm u]
  change k < _ ∧ k < _ ↔ _
  rw [count_empty (fun A => subsum x u A ≤ 0) (by simp [subsum]),
      count_empty (fun A => 0 ≤ subsum x u A) (by simp [subsum])]
  have elo : (univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ subsum x u A ≤ 0)) =
      univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ subsetMean x A ≤ u) := by
    ext A
    by_cases hA : A.Nonempty <;> simp [hA,lo]
  have ehi : (univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ 0 ≤ subsum x u A)) =
      univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ u ≤ subsetMean x A) := by
    ext A
    by_cases hA : A.Nonempty <;> simp [hA,hi]
  rw [elo,ehi]
  omega

def flip {n : ℕ} (A : Finset (Fin n)) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ A then -y i else y i

def score {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, y i

theorem flip_comp {n : ℕ} (A B : Finset (Fin n)) (y : Fin n → ℝ) :
    flip B (flip A y) = flip (A ∆ B) y := by
  funext i
  by_cases ha : i∈A <;> by_cases hb : i∈B <;> simp [flip,Finset.mem_symmDiff,ha,hb]

theorem score_flip {n : ℕ} (A : Finset (Fin n)) (y : Fin n → ℝ) :
    score (flip A y) = score y-2*∑ i∈A,y i := by
  have f (i : Fin n) : flip A y i = y i - 2*(if i∈A then y i else 0) := by
    by_cases hi : i∈A <;> simp [flip,hi] <;> ring
  simp only [score,f,sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_mem,Finset.univ_inter]

theorem permute_masks {n : ℕ} (A : Finset (Fin n)) (p : Finset (Fin n) → Prop) :
    (univ.filter (fun B => p (A ∆ B))).card = (univ.filter p).card := by
  classical
  apply Finset.card_bij (fun B _ => A ∆ B)
  · intro B hB
    simpa only [mem_filter,mem_univ,true_and] using hB
  · intro B _ C _ h
    simpa only [symmDiff_symmDiff_cancel_left] using congrArg (fun D => A ∆ D) h
  · intro C hC
    refine ⟨A ∆ C,?_,by simp⟩
    simpa only [mem_filter,mem_univ,true_and,symmDiff_symmDiff_cancel_left] using hC

theorem rank_tail {α : Type*} [Fintype α] (f : α → ℝ) (k : ℕ) :
    (univ.filter (fun a => (univ.filter (fun b => f b ≤ f a)).card ≤ k)).card ≤ k := by
  classical
  let B := univ.filter fun a => (univ.filter (fun b => f b ≤ f a)).card ≤ k
  change B.card ≤ k
  by_cases hB : B.Nonempty
  · obtain ⟨a,ha,hmax⟩ := exists_max_image B f hB
    have cap := (mem_filter.mp ha).2
    apply le_trans _ cap
    apply Finset.card_le_card
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,hmax b hb⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hB]

theorem central_ranks {α : Type*} [Fintype α] (f : α → ℝ) (k : ℕ) :
    Fintype.card α-2*k ≤
      (univ.filter (fun a => k < (univ.filter (fun b => f b ≤ f a)).card ∧
                             k < (univ.filter (fun b => f a ≤ f b)).card)).card := by
  classical
  let L := univ.filter fun a => (univ.filter (fun b => f b ≤ f a)).card ≤ k
  let R := univ.filter fun a => (univ.filter (fun b => f a ≤ f b)).card ≤ k
  have hL : L.card ≤ k := rank_tail f k
  have hR : R.card ≤ k := by simpa only [neg_le_neg_iff] using rank_tail (fun a => -f a) k
  have he : univ.filter (fun a => k < (univ.filter (fun b => f b ≤ f a)).card ∧
          k < (univ.filter (fun b => f a ≤ f b)).card) = univ \ (L ∪ R) := by
    ext a
    simp [L,R,not_or]
  rw [he,card_sdiff_of_subset (subset_univ _),card_univ]
  have hu := card_union_le L R
  omega

theorem orbit_coverage {n : ℕ} (k : ℕ) (u : ℝ) (y : Fin n → ℝ) :
    2^n-2*k ≤ (univ.filter (fun A : Finset (Fin n) => u ∈ interval k (fun i => u+flip A y i))).card := by
  classical
  let f := fun A : Finset (Fin n) => score (flip A y)
  have entry (A B : Finset (Fin n)) : f (A ∆ B) = f A - 2*subsum (fun i => u+flip A y i) u B := by
    change score (flip (A ∆ B) y) = score (flip A y) - _
    rw [← flip_comp A B,score_flip B]
    simp [subsum]
  have ranks (A : Finset (Fin n)) : u ∈ interval k (fun i => u+flip A y i) ↔
      k < (univ.filter (fun B => f A ≤ f B)).card ∧ k < (univ.filter (fun B => f B ≤ f A)).card := by
    have lower (B : Finset (Fin n)) :
        subsum (fun i => u+flip A y i) u B ≤ 0 ↔ f A ≤ f (A ∆ B) := by rw [entry A B]; constructor <;> intro hh <;> linarith only [hh]
    have upper (B : Finset (Fin n)) :
        0 ≤ subsum (fun i => u+flip A y i) u B ↔ f (A ∆ B) ≤ f A := by rw [entry A B]; constructor <;> intro hh <;> linarith only [hh]
    change k < _ ∧ k < _ ↔ _
    simp_rw [lower,upper]
    rw [permute_masks A (fun B => f A ≤ f B),permute_masks A (fun B => f B ≤ f A)]
  have eq : (univ.filter fun A : Finset (Fin n) => u ∈ interval k (fun i => u+flip A y i)) =
      univ.filter (fun A => k < (univ.filter (fun B => f B ≤ f A)).card ∧
                           k < (univ.filter (fun B => f A ≤ f B)).card) := by
    ext A
    simp only [mem_filter,mem_univ,true_and,ranks]
    exact and_comm
  rw [eq]
  simpa only [Fintype.card_finset,Fintype.card_fin] using central_ranks f k

end LogisticInterval

namespace LogisticInterval

def reflect (z : Seed) : Seed := (unitInterval.symm z.1, -z.2)

theorem error_reflect (s : ℝ) (z : Seed) : error s (reflect z) = -error s z := by
  simp only [error,reflect,unitInterval.coe_symm_eq,sub_sub_cancel]
  rw [← inv_div,Real.log_inv]
  ring

theorem seed_reflect (v : ℝ≥0) :
    MeasurePreserving reflect ((volume : Measure unitInterval).prod (gaussianReal 0 v))
       ((volume : Measure unitInterval).prod (gaussianReal 0 v)) := by
  have hg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨by fun_prop,by simpa only [neg_zero] using gaussianReal_map_neg (μ:=0) (v:=v)⟩
  exact unitInterval.measurePreserving_symm.prod hg

def maskSeeds {n : ℕ} (A : Finset (Fin n)) (z : Fin n → Seed) (i : Fin n) :=
  if i∈A then reflect (z i) else z i

theorem mask_preserves {n : ℕ} (A : Finset (Fin n)) (v : ℝ≥0) :
    MeasurePreserving (maskSeeds A) (seedLaw n v) (seedLaw n v) := by
  unfold seedLaw
  apply measurePreserving_pi _ _ (f := fun (i : Fin n) (z : Seed) => if i∈A then reflect z else z)
  intro i
  by_cases hi : i∈A
  · simpa only [hi,if_true] using seed_reflect v
  · simp only [hi,if_false]
    change MeasurePreserving id _ _
    exact MeasurePreserving.id _

theorem observe_mask {n : ℕ} (A : Finset (Fin n)) (u s : ℝ) (z : Fin n → Seed) :
    observations u s (maskSeeds A z) = fun i => u+flip A (fun j => error s (z j)) i := by
  funext i
  by_cases hi : i∈A <;> simp [observations,maskSeeds,flip,hi,error_reflect]

theorem membership_measurable {n : ℕ} (k : ℕ) (u s : ℝ) :
    MeasurableSet {z : Fin n → Seed | u ∈ interval k (observations u s z)} := by
  have hs (A : Finset (Fin n)) : Measurable (fun z : Fin n → Seed => subsum (observations u s z) u A) := by
    unfold subsum observations error
    fun_prop
  have counted (P : Finset (Fin n) → (Fin n → Seed) → Prop) (h : ∀ A, MeasurableSet {z | P A z}) :
      Measurable (fun z => (univ.filter (fun A => P A z)).card) := by
    have eq (z : Fin n → Seed) : (univ.filter (fun A => P A z)).card =
        ∑ A : Finset (Fin n), if P A z then (1:ℕ) else 0 := by simp
    simp_rw [eq]
    exact Finset.measurable_fun_sum _ fun A _ => Measurable.ite (h A) measurable_const measurable_const
  have hlo := counted (fun A z => subsum (observations u s z) u A ≤ 0) (fun A => measurableSet_le (hs A) measurable_const)
  have hhi := counted (fun A z => 0 ≤ subsum (observations u s z) u A) (fun A => measurableSet_le measurable_const (hs A))
  exact (measurableSet_lt measurable_const hlo).inter (measurableSet_lt measurable_const hhi)

theorem coverage {n : ℕ} (k : ℕ) (u s : ℝ) (v : ℝ≥0) :
    ((2^n-2*k:ℕ):ℝ≥0∞) ≤ (2:ℝ≥0∞)^n *
        seedLaw n v {z | u ∈ interval k (observations u s z)} := by
  classical
  let P := seedLaw n v
  let E : Set (Fin n → Seed) := {z | u ∈ interval k (observations u s z)}
  have hE : MeasurableSet E := membership_measurable k u s
  have : IsProbabilityMeasure P := by dsimp [P,seedLaw]; infer_instance
  let test := E.indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable test := measurable_const.indicator hE
  have each (A : Finset (Fin n)) : (∫⁻ z, test (maskSeeds A z) ∂P) = P E := by
    rw [(mask_preserves A v).lintegral_comp hm]
    exact lintegral_indicator_one hE
  have point (z : Fin n → Seed) : ((2^n-2*k:ℕ):ℝ≥0∞) ≤ ∑ A : Finset (Fin n), test (maskSeeds A z) := by
    have h := orbit_coverage k u (fun i => error s (z i))
    have expr (A : Finset (Fin n)) : test (maskSeeds A z) =
        if u ∈ interval k (fun i => u+flip A (fun j => error s (z j)) i) then (1:ℝ≥0∞) else 0 := by
      change (if u ∈ interval k (observations u s (maskSeeds A z)) then 1 else 0) = _
      rw [observe_mask]
    simp_rw [expr]
    simpa only [Finset.sum_boole] using (Nat.cast_le (α:=ℝ≥0∞)).mpr h
  calc
    ((2^n-2*k:ℕ):ℝ≥0∞) = ∫⁻ _ : Fin n → Seed, ((2^n-2*k:ℕ):ℝ≥0∞) ∂P := by simp
    _ ≤ ∫⁻ z, ∑ A : Finset (Fin n), test (maskSeeds A z) ∂P := lintegral_mono point
    _ = _ := by
      have hd := lintegral_finsetSum (μ:=P) (f:=fun (A : Finset (Fin n)) (z : Fin n → Seed) => test (maskSeeds A z))
        Finset.univ (fun A _ => hm.comp (mask_preserves A v).measurable)
      calc _ = ∑ A : Finset (Fin n), ∫⁻ z, test (maskSeeds A z) ∂P := hd
           _ = _ := by simp only [each,sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,
             nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]; rfl

end LogisticInterval

theorem OMA.solution : type_of% @OMA.S_mo_256536.main := by
  constructor
  · exact LogisticInterval.endpoints
  · intro n k u s v _
    exact LogisticInterval.coverage k u s v

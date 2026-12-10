import SparseUnion
import SparseFourier

/-!
# A first-moment bound on the actual finite sparse-recovery failure probability

Partition row positions into a chosen subset and its complement. Every
binary span hit has a subset witness. Exact reindexing counts all samples
whose fixed subset sums to the target, and a union bound groups these
counts by subset size. Both finite estimates may consequently be plugged
into the failure probability in the upstream statement.
-/

namespace OMA.SparseFirstMoment
open Finset Submodule OMA.SparseFourier OMA.S_mo_243757
open scoped BigOperators ENNReal Classical

variable {A G : Type*} [Fintype A] [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem subset_hits (v : A → G) (t : G) {m : ℕ} (J : Finset (Fin m)) :
    (univ.filter fun f : Fin m → A => ∑ i ∈ J, v (f i) = t).card =
      hits v t J.card * (Fintype.card A)^(m-J.card) := by
  classical
  let order : J ≃ Fin J.card := Fintype.equivFinOfCardEq (by simp)
  let C := {i : Fin m // i∉J}
  let e : (Fin m → A) ≃ (Fin J.card → A) × (C → A) :=
    (Equiv.piEquivPiSubtypeProd (fun i : Fin m => i∈J) (fun _ => A)).trans
      (Equiv.prodCongr (Equiv.arrowCongr order (Equiv.refl A)) (Equiv.refl _))
  have eq (f : Fin m → A) : (∑ i ∈ J,v (f i))=∑ i : Fin J.card,v ((e f).1 i) := by
    calc
      _ = ∑ i : J, v (f i) := by
        rw [← Finset.attach_eq_univ]
        exact (Finset.sum_attach J (fun i => v (f i))).symm
      _ = _ := (order.symm.sum_comp (fun i : J => v (f i))).symm
  have cardC : Fintype.card C=m-J.card := by
    simp [C,Fintype.card_subtype_compl]
  let H := (univ : Finset (Fin J.card → A)).filter fun f => ∑ i,v (f i)=t
  let D := univ.filter fun f : Fin m → A => ∑ i ∈ J,v (f i)=t
  have mapping : D.map e.toEmbedding = H ×ˢ (univ : Finset (C→A)) := by
    ext x
    obtain ⟨f,rfl⟩ := e.surjective x
    simp [D,H,eq f]
  calc
    _ = (D.map e.toEmbedding).card := (Finset.card_map _).symm
    _ = _ := by rw [mapping,Finset.card_product,Finset.card_univ,Fintype.card_fun,cardC];rfl

variable [Module (ZMod 2) G]

omit [Fintype G] in
theorem spanning_samples (v : A → G) (t : G) (m : ℕ) :
    (univ.filter fun f : Fin m → A => t ∈ span (ZMod 2) (Set.range fun i => v (f i))).card ≤
      ∑ j ∈ range (m+1), m.choose j * (hits v t j * (Fintype.card A)^(m-j)) := by
  classical
  let subsetHit (J : Finset (Fin m)) := univ.filter fun f : Fin m→A => ∑ i ∈ J,v (f i)=t
  let allJ := (univ : Finset (Fin m)).powerset
  have cover : (univ.filter fun f : Fin m→A => t ∈ span (ZMod 2) (Set.range fun i => v (f i)))
      ⊆ allJ.biUnion subsetHit := by
    intro f hf
    obtain ⟨J,hJ⟩ := (OMA.SparseUnion.mem_span_iff_subset (fun i => v (f i)) t).mp (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨J,mem_powerset.mpr J.subset_univ,mem_filter.mpr ⟨mem_univ _,hJ⟩⟩
  calc
    _ ≤ (allJ.biUnion subsetHit).card := Finset.card_le_card cover
    _ ≤ ∑ J ∈ allJ, (subsetHit J).card := Finset.card_biUnion_le
    _ = ∑ J ∈ allJ, hits v t J.card*(Fintype.card A)^(m-J.card) := by
      exact Finset.sum_congr rfl (fun J _ => subset_hits v t J)
    _ = _ := by
      simpa [allJ,nsmul_eq_mul] using Finset.sum_powerset_apply_card
        (x:=(univ : Finset (Fin m))) (fun j => hits v t j * (Fintype.card A)^(m-j))

/-- First-moment inequality for the exact zero-inclusive upstream experiment. -/
theorem project_hit_bound (n k m : ℕ) :
    1-(failure n k m).toReal ≤
      ((∑ j ∈ range (m+1), m.choose j *
        (hits (fun b : ↥(ball n k) => b.val) (target n) j * (ball n k).card^(m-j)) : ℕ):ℝ) /
        ((ball n k).card:ℝ)^m := by
  classical
  let B := ball n k
  let P (f : Fin m → ↥B) := target n ∈ span (ZMod 2) (Set.range fun i => (f i : Vec n))
  let count := (univ.filter P).card
  let miss := (univ.filter fun f => ¬ P f).card
  have counts : count+miss = B.card^m := by
    have h := (univ : Finset (Fin m → ↥B)).card_filter_add_card_filter_not P
    simpa [count,miss,Fintype.card_fun] using h
  have bpos : 0 < B.card := Finset.card_pos.mpr ⟨0,by simp [B,ball]⟩
  have hreal : (0:ℝ)<B.card := by exact_mod_cast bpos
  have eq : (failure n k m).toReal=(miss:ℝ)/(B.card:ℝ)^m := by
    simp [OMA.S_mo_243757.failure,ENNReal.toReal_div,ENNReal.toReal_pow,miss,P,B]
  have bound := spanning_samples (fun b : ↥B => b.val) (target n) m
  simp only [Fintype.card_coe] at bound
  change count≤_ at bound
  have norm : (count:ℝ)+(miss:ℝ)=(B.card:ℝ)^m := by exact_mod_cast counts
  rw [eq]
  refine le_trans (b:= (count:ℝ)/(B.card:ℝ)^m) ?_ ?_
  · apply (le_div_iff₀ (pow_pos hreal m)).mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ hreal.ne')]
    linarith
  · exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

end OMA.SparseFirstMoment

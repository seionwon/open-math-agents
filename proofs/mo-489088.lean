import OMAStatements.S_mo_489088

open scoped ComplexOrder
open CStarModule

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQdense D Dadj hadj a _
  refine ⟨?_, ?_⟩
  · intro x hax
    have hzero_Q : ∀ y ∈ (Q : Set E), inner A (D ⟨a • (x : E), hax⟩ - a • D x) y = 0 := by
      intro y hy
      rw [CStarModule.inner_sub_left, hadj ⟨a • (x : E), hax⟩ ⟨y, hy⟩, inner_op_smul_left,
        inner_op_smul_left, ← hadj x ⟨y, hy⟩, sub_self]
    have hcont : Continuous (fun y : E => inner A (D ⟨a • (x : E), hax⟩ - a • D x) y) :=
      (continuous_inner (A := A) (E := E)).comp (continuous_const.prodMk continuous_id)
    have hclosed : IsClosed {y : E | inner A (D ⟨a • (x : E), hax⟩ - a • D x) y = 0} :=
      isClosed_eq hcont continuous_const
    have hzero_all : ∀ y : E, inner A (D ⟨a • (x : E), hax⟩ - a • D x) y = 0 := fun y =>
      hclosed.closure_subset_iff.mpr hzero_Q (hQdense y)
    have hself : inner A (D ⟨a • (x : E), hax⟩ - a • D x) (D ⟨a • (x : E), hax⟩ - a • D x) = 0 :=
      hzero_all _
    exact sub_eq_zero.mp (CStarModule.inner_self.mp hself)
  · intro L
    let C : (P.comap (L a).toLinearMap ⊓ P : Submodule ℂ E) →ₗ[ℂ] E :=
      { toFun := fun x => D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩)
        map_add' := fun x y => by
          have h1 : (⟨L a (x + y).val, (x + y).property.1⟩ : P) =
              ⟨L a x.val, x.property.1⟩ + ⟨L a y.val, y.property.1⟩ := by
            ext
            simp [map_add]
          have h2 : (⟨(x + y).val, (x + y).property.2⟩ : P) =
              ⟨x.val, x.property.2⟩ + ⟨y.val, y.property.2⟩ := rfl
          rw [h1, h2, map_add, map_add, map_add]
          abel
        map_smul' := fun c x => by
          have h1 : (⟨L a (c • x).val, (c • x).property.1⟩ : P) =
              c • ⟨L a x.val, x.property.1⟩ := by
            ext
            simp [map_smul]
          have h2 : (⟨(c • x).val, (c • x).property.2⟩ : P) =
              c • ⟨x.val, x.property.2⟩ := rfl
          rw [h1, h2, map_smul, map_smul, map_smul, RingHom.id_apply, smul_sub] }
    exact ⟨C, fun _ => rfl, fun C' hC' => LinearMap.ext hC'⟩

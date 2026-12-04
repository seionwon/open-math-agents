import OMAReductions.R_opg_coloring_random_subgraphs_R2

open OMA.S_opg_coloring_random_subgraphs SimpleGraph

theorem chromaticMapPadding {V W : Type*} [Nonempty V] (G : SimpleGraph V) (f : V ↪ W) :
    (G.map f).chromaticNumber = G.chromaticNumber := by
  obtain ⟨g,hg⟩ := f.injective.hasLeftInverse
  let down : G.map f →g G := ⟨g, by
    intro x y h
    obtain ⟨u,v,h',rfl,rfl⟩ := (SimpleGraph.map_adj f G x y).mp h
    simpa only [hg u,hg v] using h'⟩
  let up : G →g G.map f := ⟨f, fun h => SimpleGraph.map_adj_apply.mpr h⟩
  exact le_antisymm (chromaticNumber_mono_of_hom down) (chromaticNumber_mono_of_hom up)

theorem powersetMapPadding {X Y : Type*} (f : X ↪ Y) (E : Finset X) :
    (E.map f).powerset = E.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  classical
  ext T
  simp only [Finset.mem_powerset, Finset.mem_map]
  constructor
  · intro h
    let S := E.filter (fun x => f x ∈ T)
    refine ⟨S, Finset.filter_subset _ _, ?_⟩
    change S.map f = T
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (h hy)
      exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,hy⟩, rfl⟩
  · rintro ⟨S,hS,rfl⟩
    exact Finset.map_subset_map.mpr hS

theorem mappedEdgeSample {V W : Type*} (f : V ↪ W) (S : Finset (Sym2 V)) :
    fromEdgeSet (↑(S.map f.sym2Map) : Set (Sym2 W)) =
      (fromEdgeSet (S : Set (Sym2 V))).map f := by
  apply SimpleGraph.edgeSet_injective
  rw [SimpleGraph.edgeSet_map, SimpleGraph.edgeSet_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet,
    Finset.coe_map]
  ext e
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    exact fun hd => hn ((Sym2.isDiag_map f.injective).mpr hd)
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    exact fun hd => hn ((Sym2.isDiag_map f.injective).mp hd)

theorem expectedMapPadding {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V ↪ W) [DecidableRel (G.map f).Adj] :
    expectedChromaticHalf (G.map f) = expectedChromaticHalf G := by
  classical
  have edgeMap : (G.map f).edgeFinset = G.edgeFinset.map f.sym2Map := by
    apply Finset.coe_injective
    simpa only [SimpleGraph.coe_edgeFinset, Finset.coe_map] using G.edgeSet_map f
  unfold expectedChromaticHalf
  rw [edgeMap, powersetMapPadding, Finset.card_map, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  change ((fromEdgeSet (↑(S.map f.sym2Map) : Set (Sym2 W))).chromaticNumber.toNat : ℝ) = _
  rw [mappedEdgeSample, chromaticMapPadding]

theorem degreeMapPadding {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ↪ W)
    [DecidableRel (G.map f).Adj] {b : ℕ} (bound : ∀ v, G.degree v ≤ b) (w : W) :
    (G.map f).degree w ≤ b := by
  classical
  by_cases hw : w ∈ Set.range f
  · obtain ⟨v,rfl⟩ := hw
    have neighbors : (G.map f).neighborFinset (f v) = (G.neighborFinset v).map f := by
      apply Finset.coe_injective
      simpa only [SimpleGraph.coe_neighborFinset, Finset.coe_map] using G.neighborSet_map f v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors, Finset.card_map]
    exact bound v
  · have iso : (G.map f).IsIsolated w := by
      intro z h
      obtain ⟨u,_,_,hu,_⟩ := (SimpleGraph.map_adj f G w z).mp h
      exact hw ⟨u,hu⟩
    simp [iso.degree_eq_zero]

theorem boundedDegreePadding :
    OMA.R_opg_coloring_random_subgraphs_R2.H2 ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
        (∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2) →
        c * (G.chromaticNumber.toNat : ℝ) / Real.log G.chromaticNumber.toNat <
          expectedChromaticHalf G := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro V _ _ G _ hχ hd
    classical
    haveI : Nonempty V := by
      by_contra! empty
      letI : IsEmpty V := empty
      simp [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at hχ
    let m := 2 ^ (Nat.log 2 G.chromaticNumber.toNat)^2
    let f : V ↪ (V ⊕ Fin (m+1)) := Function.Embedding.inl
    have he := chromaticMapPadding G f
    have hc' : 2 ≤ (G.map f).chromaticNumber := he ▸ hχ
    have hd' : ∀ w, (G.map f).degree w ≤ (G.map f).chromaticNumber.toNat ^ 2 := by
      rw [he]
      exact degreeMapPadding G f hd
    have hn : 2 ^ (Nat.log 2 (G.map f).chromaticNumber.toNat)^2 < Fintype.card (V ⊕ Fin (m+1)) := by
      rw [he, Fintype.card_sum, Fintype.card_fin]
      change m < Fintype.card V + (m+1)
      omega
    simpa only [he, expectedMapPadding] using h _ (G.map f) hc' hd' hn
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun V _ _ G _ hχ hd _ => h V G hχ hd⟩

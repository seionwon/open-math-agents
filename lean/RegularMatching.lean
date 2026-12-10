import Mathlib

/-!
# Perfect matchings in small graphs of odd regular degree

The lower-bound direction of Wallis's minimum-order theorem is proved here
from Tutte's theorem. The degree-five specialization supplies a structural
step of the twenty-vertex census in MathOverflow 450436.
-/
namespace RegularMatching
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def arcs (A B : Finset V) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem arcs_comm (A B : Finset V) : arcs G A B = arcs G B A := by
  unfold arcs
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  by_cases h : G.Adj a b
  · simp [h,h.symm]
  · have hba : ¬G.Adj b a := fun q => h q.symm
    simp [h,hba]

omit [Fintype V] [DecidableEq V] in
private theorem arcs_mono {A B : Finset V} (h : A ⊆ B) (T : Finset V) :
    arcs G A T ≤ arcs G B T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

omit [Fintype V] [DecidableEq V] in
private theorem arcs_from (a : V) (T : Finset V) :
    (∑ y ∈ T, if G.Adj a y then (1:ℕ) else 0)=(T.filter (G.Adj a)).card := by
  simp

omit [DecidableEq V] in
private theorem arcs_all {k : ℕ} (reg : G.IsRegularOfDegree k) (A : Finset V) :
    arcs G A univ = A.card * k := by
  apply sum_const_nat
  intro x _
  rw [arcs_from,←G.neighborFinset_eq_filter,card_neighborFinset_eq_degree]
  exact reg x

omit [Fintype V] in
private theorem arcs_inside_bound (A : Finset V) :
    arcs G A A ≤ A.card * (A.card-1) := by
  calc
    _ ≤ ∑ _ ∈ A, (A.card-1) := by
      apply sum_le_sum
      intro x hx
      rw [arcs_from, ←card_erase_of_mem hx]
      apply card_le_card
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun e => G.irrefl (e ▸ hxy),hy⟩
    _ = _ := by simp

omit [Fintype V] in
private theorem arcs_insert (A B : Finset V) {a : V} (h : a ∉ A) :
    arcs G (insert a A) B = arcs G {a} B + arcs G A B := by simp [arcs,h]

omit [Fintype V] in
private theorem arcs_diag_even (A : Finset V) : Even (arcs G A A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [arcs]
  | @insert a A h ih =>
    have h1 := arcs_insert G A (insert a A) h
    have h2 : arcs G {a} (insert a A) = arcs G {a} A := by
      simp only [arcs,sum_singleton,sum_insert h,G.irrefl,if_false,zero_add]
    have h3 : arcs G A (insert a A) = arcs G {a} A + arcs G A A := by
      rw [arcs_comm G A (insert a A),arcs_insert G A A h]
    rw [h1,h2,h3]
    obtain ⟨t,ht⟩ := ih
    exact ⟨arcs G {a} A+t,by omega⟩

private theorem split_arcs (A S : Finset V) (hd : Disjoint A S)
    (separate : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S) :
    arcs G A univ = arcs G A A + arcs G A S := by
  unfold arcs
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [←sum_union hd]
  symm
  apply sum_subset (subset_univ _)
  intro b _ hb
  have ab : ¬G.Adj a b := fun h => hb (mem_union.mpr (separate a ha b h))
  simp [ab]

private theorem boundary_bounds {k : ℕ} (reg : G.IsRegularOfDegree k) (hk : Odd k)
    (A S : Finset V) (ha : Odd A.card) (hd : Disjoint A S)
    (sep : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S) :
    0 < arcs G A S ∧ (A.card ≤ k → k ≤ arcs G A S) := by
  have sum := split_arcs G A S hd sep
  rw [arcs_all G reg] at sum
  constructor
  · by_contra! zero
    have ev := arcs_diag_even G A
    have odd := ha.mul hk
    have z : arcs G A S=0 := by omega
    rw [z,Nat.add_zero] at sum
    obtain ⟨a,ha'⟩ := odd
    obtain ⟨b,hb'⟩ := ev
    omega
  · intro bound
    have positive : 0 < A.card := ha.pos
    have size : A.card-1+1=A.card := by omega
    have sq := Nat.mul_le_mul_left (A.card-1) bound
    have inside := arcs_inside_bound G A
    nlinarith

/-- An odd component of size at most k costs at least k edges at the separator.
There is room for at most two larger odd components below the Wallis bound. -/
private theorem three_large {I : Type*} [DecidableEq I] {k : ℕ} (hk : Odd k)
    (reg : G.IsRegularOfDegree k)
    (S : Finset V) (O : Finset I) (C : I → Finset V)
    (pairwise : (O : Set I).PairwiseDisjoint C)
    (oddC : ∀ i ∈ O, Odd (C i).card)
    (apart : ∀ i ∈ O, Disjoint (C i) S)
    (closed : ∀ i ∈ O, ∀ x ∈ C i, ∀ y, G.Adj x y → y ∈ C i ∨ y ∈ S) :
    S.card+2 ≤ O.card → 3 ≤ (O.filter fun i => k < (C i).card).card := by
  classical
  intro violation
  by_contra! fewer
  let large := O.filter fun i => k < (C i).card
  let small := O \ large
  have sub : large ⊆ O := filter_subset _ _
  have sm : small ⊆ O := sdiff_subset
  have dis : Disjoint small large := disjoint_sdiff_self_left
  have covered : small ∪ large = O := sdiff_union_of_subset sub
  have num : small.card+large.card=O.card := by rw [←card_union_of_disjoint dis,covered]
  have atMost : large.card ≤ 2 := by change (O.filter _).card ≤ 2; omega
  have budget : (∑ i ∈ O, arcs G (C i) S) ≤ S.card*k := by
    calc
      _ = arcs G (O.biUnion C) S := by
        unfold arcs
        rw [sum_biUnion pairwise]
      _ ≤ arcs G univ S := arcs_mono G (subset_univ _) S
      _ = _ := by rw [arcs_comm,arcs_all G reg]
  have bs (i : I) (hi : i ∈ small) : k ≤ arcs G (C i) S := by
    have hO := sm hi
    apply (boundary_bounds G reg hk (C i) S (oddC i hO) (apart i hO) (closed i hO)).2
    by_contra! larger
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hO,larger⟩)
  have bl (i : I) (hi : i ∈ large) : 1 ≤ arcs G (C i) S := by
    have hO := sub hi
    exact (boundary_bounds G reg hk (C i) S (oddC i hO) (apart i hO) (closed i hO)).1
  have low : small.card*k+large.card ≤ S.card*k := by
    have a := sum_le_sum bs
    have b := sum_le_sum bl
    simp at a b
    have full := sum_union (f:=fun i => arcs G (C i) S) dis
    rw [covered] at full
    omega
  by_cases z : large.card=0
  · have s : S.card < small.card := by omega
    have bigger := Nat.mul_lt_mul_of_pos_right s hk.pos
    omega
  · have s : S.card ≤ small.card := by omega
    have bigger := Nat.mul_le_mul_right k s
    omega

private theorem packing {I : Type*} [DecidableEq I] {k : ℕ} (hk : Odd k)
    (reg : G.IsRegularOfDegree k) (bound : Fintype.card V ≤ 3*k+5)
    (S : Finset V) (O : Finset I) (C : I → Finset V)
    (pairwise : (O : Set I).PairwiseDisjoint C)
    (oddC : ∀ i ∈ O, Odd (C i).card)
    (apart : ∀ i ∈ O, Disjoint (C i) S)
    (closed : ∀ i ∈ O, ∀ x ∈ C i, ∀ y, G.Adj x y → y ∈ C i ∨ y ∈ S) :
    ¬(S.card+2 ≤ O.card) := by
  classical
  intro violation
  let large := O.filter fun i => k < (C i).card
  have sub : large ⊆ O := filter_subset _ _
  have totalSize : ∑ i ∈ large, (C i).card ≤ Fintype.card V := by
    have hd : (large : Set I).PairwiseDisjoint C := fun _ hx _ hy different =>
      pairwise (sub hx) (sub hy) different
    rw [←card_biUnion hd]
    exact card_le_univ _
  have sizeEach (i : I) (hi : i ∈ large) : k+2 ≤ (C i).card := by
    obtain ⟨hi',hbig⟩ := mem_filter.mp hi
    obtain ⟨z,hz⟩ := oddC i hi'
    obtain ⟨w,hw⟩ := hk
    omega
  have vcount : large.card*(k+2) ≤ Fintype.card V := by
    calc
      _ = ∑ _ ∈ large, (k+2) := by simp
      _ ≤ _ := (sum_le_sum sizeEach).trans totalSize
  have three := three_large G hk reg S O C pairwise oddC apart closed violation
  have h := Nat.mul_le_mul_right (k+2) three
  change 3*(k+2) ≤ large.card*(k+2) at h
  omega

private abbrev deletion (G : SimpleGraph V) (s : Set V) := (⊤ : G.Subgraph).deleteVerts s

private noncomputable def piece (s : Set V) (c : (deletion G s).coe.ConnectedComponent) :
    Finset V := by
  classical
  exact c.supp.toFinset.map (Function.Embedding.subtype _)

private theorem piece_card (s : Set V) (c : (deletion G s).coe.ConnectedComponent) :
    (piece G s c).card = c.supp.ncard := by
  classical
  simp [piece,Set.ncard_eq_toFinset_card']

private theorem piece_disjoint (s : Set V) :
    Pairwise (fun c d : (deletion G s).coe.ConnectedComponent =>
      Disjoint (piece G s c) (piece G s d)) := by
  classical
  intro c d different
  apply (disjoint_map _).mpr
  exact Set.disjoint_toFinset.mpr (pairwise_disjoint_supp_connectedComponent _ different)

private theorem piece_avoids (s : Set V) (c : (deletion G s).coe.ConnectedComponent)
    [Fintype s] : Disjoint (piece G s c) s.toFinset := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hs
  obtain ⟨v,_,rfl⟩ := mem_map.mp hx
  exact v.2.2 (Set.mem_toFinset.mp hs)

private theorem piece_closed (s : Set V) (c : (deletion G s).coe.ConnectedComponent)
    [Fintype s] : ∀ x ∈ piece G s c, ∀ y, G.Adj x y → y ∈ piece G s c ∨ y ∈ s.toFinset := by
  classical
  intro x hx y hxy
  by_cases hs : y ∈ s
  · exact Or.inr (Set.mem_toFinset.mpr hs)
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
  let v' : (deletion G s).verts := ⟨y,⟨by trivial,hs⟩⟩
  have adj : (deletion G s).coe.Adj v v' := Subgraph.Adj.coe
    (Subgraph.deleteVerts_adj.mpr ⟨by trivial,v.2.2,by trivial,hs,hxy⟩)
  have mem : v' ∈ c.supp := (c.mem_supp_congr_adj adj).mp (Set.mem_toFinset.mp hv)
  exact Or.inl (mem_map.mpr ⟨v',Set.mem_toFinset.mpr mem,rfl⟩)

omit [DecidableEq V] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/reductions/BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1.R1.lean#L358-L380 (via LTS Wiki)
private lemma oddComponents_deleteVerts_parity {G : SimpleGraph V} (hV : Even (Fintype.card V))
    (u : Set V) :
    ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard % 2 = u.ncard % 2 := by
  classical
  have h := odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts u).coe)
  have hcard : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts = Fintype.card V - u.ncard := by
    rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top,
      Set.ncard_sdiff (Set.subset_univ u), Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hcard] at h
  have hle : u.ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ u)
  rcases hV with ⟨k, hk⟩
  rcases Nat.even_or_odd ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard with he | ho
  · have : ¬ Odd (Fintype.card V - u.ncard) := fun hodd => (Nat.not_odd_iff_even.mpr he) (h.mpr hodd)
    rw [Nat.not_odd_iff_even] at this
    rcases he with ⟨a, ha⟩
    rcases this with ⟨b, hb⟩
    omega
  · have := h.mp ho
    rcases ho with ⟨a, ha⟩
    rcases this with ⟨b, hb⟩
    omega

/-- Every odd k-regular simple graph with at most 3k+5 vertices has a perfect
matching. For odd k the next possible order is 3k+7. -/
theorem perfect_matching_of_small_order {k : ℕ} (hk : Odd k)
    (reg : G.IsRegularOfDegree k) (hn : Fintype.card V ≤ 3*k+5) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have evenV : Even (Fintype.card V) := by
    simpa [show ∀ v : V, Odd (G.degree v) from fun v => (reg v) ▸ hk] using
      G.even_card_odd_degree_vertices
  apply SimpleGraph.tutte.mpr
  intro u violation
  let O := (deletion G u).coe.oddComponents.toFinset
  let S := u.toFinset
  have hO : O.card = (deletion G u).coe.oddComponents.ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hS : S.card = u.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have par := oddComponents_deleteVerts_parity (G:=G) evenV u
  change u.ncard < (deletion G u).coe.oddComponents.ncard at violation
  change (deletion G u).coe.oddComponents.ncard % 2 = u.ncard % 2 at par
  have more : S.card+2 ≤ O.card := by omega
  apply packing G hk reg hn S O (piece G u) _ _ _ _ more
  · exact fun _ _ _ _ h => piece_disjoint G u h
  · intro c hc
    rw [piece_card]
    exact (Set.mem_toFinset (s:=(deletion G u).coe.oddComponents) (a:=c)).mp hc
  · intro c _
    exact piece_avoids G u c
  · intro c _
    exact piece_closed G u c

theorem quintic_twenty (H : SimpleGraph (Fin 20)) [DecidableRel H.Adj]
    (reg : H.IsRegularOfDegree 5) : ∃ M : H.Subgraph, M.IsPerfectMatching :=
  perfect_matching_of_small_order H (by decide) reg (by decide)

#print axioms perfect_matching_of_small_order
#print axioms quintic_twenty

/-- At the first possible order in odd degree, a missing 1-factor is equivalent
to a singleton separator whose deletion has exactly three equally sized blocks. -/
theorem extremal_characterization {k : ℕ} (hk : Odd k) (reg : G.IsRegularOfDegree k)
    (order : Fintype.card V = 3*k+7) :
    (¬∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∃ s : Set V, s.ncard=1 ∧
        Nat.card ((⊤ : G.Subgraph).deleteVerts s).coe.ConnectedComponent=3 ∧
        ∀ c : ((⊤ : G.Subgraph).deleteVerts s).coe.ConnectedComponent,
          c.supp.ncard=k+2 := by
  classical
  constructor
  · intro none
    rw [SimpleGraph.tutte] at none
    push Not at none
    obtain ⟨s,violation⟩ := none
    let C := piece G s
    let S := s.toFinset
    let O := (deletion G s).coe.oddComponents.toFinset
    let L := O.filter fun c => k < (C c).card
    have hS : S.card = s.ncard := (Set.ncard_eq_toFinset_card' _).symm
    have hO : O.card = (deletion G s).coe.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
    have evenV : Even (Fintype.card V) := by
      simpa [show ∀ v : V, Odd (G.degree v) from fun v => (reg v) ▸ hk] using
        G.even_card_odd_degree_vertices
    have parity := oddComponents_deleteVerts_parity (G:=G) evenV s
    change (deletion G s).coe.oddComponents.ncard % 2 = s.ncard % 2 at parity
    change s.ncard < (deletion G s).coe.oddComponents.ncard at violation
    have more : S.card+2 ≤ O.card := by omega
    have oddC (c) (hc : c ∈ O) : Odd (C c).card := by
      rw [show (C c).card = c.supp.ncard from piece_card G s c]
      exact (Set.mem_toFinset (s:=(deletion G s).coe.oddComponents) (a:=c)).mp hc
    have three : 3 ≤ L.card := three_large G hk reg S O C
      (fun _ _ _ _ h => piece_disjoint G s h) oddC (fun c _ => piece_avoids G s c)
      (fun c _ => piece_closed G s c) more
    have nonempty : 0 < S.card := by
      obtain ⟨c,hc⟩ := card_pos.mp (show 0 < O.card by omega)
      have positive := (boundary_bounds G reg hk (C c) S (oddC c hc)
        (piece_avoids G s c) (piece_closed G s c)).1
      by_contra! z
      have he : S=∅ := card_eq_zero.mp (by omega)
      simp [he,arcs] at positive
    let U := L.biUnion C
    have dis : Disjoint U S := (disjoint_biUnion_left L C S).mpr (fun c _ => piece_avoids G s c)
    have sizes : U.card = ∑ c ∈ L, (C c).card :=
      card_biUnion (fun _ _ _ _ h => piece_disjoint G s h)
    have each (c) (hc : c ∈ L) : k+2 ≤ (C c).card := by
      obtain ⟨hO',hbig⟩ := mem_filter.mp hc
      obtain ⟨b,hb⟩ := oddC c hO'
      obtain ⟨d,hd⟩ := hk
      omega
    have lower : L.card*(k+2) ≤ U.card := by
      rw [sizes]
      simpa using sum_le_sum each
    have upper : U.card+S.card ≤ Fintype.card V := by
      rw [←card_union_of_disjoint dis]
      exact card_le_univ _
    have h := Nat.mul_le_mul_right (k+2) three
    have sone : S.card=1 := by nlinarith
    have Lexact : L.card=3 := by
      by_contra! different
      have more' : 4 ≤ L.card := by omega
      have := Nat.mul_le_mul_right (k+2) more'
      nlinarith
    have Usize : U.card=3*(k+2) := by rw [Lexact] at lower; omega
    have full : U ∪ S=univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_union_of_disjoint dis,card_univ,order,sone,Usize]
      omega
    have all : L=univ := by
      apply eq_univ_of_forall
      intro c
      obtain ⟨v,hv⟩ := c.nonempty_supp
      have inC : v.val ∈ C c := mem_map.mpr ⟨v,Set.mem_toFinset.mpr hv,rfl⟩
      have ih : v.val ∈ U ∪ S := full ▸ mem_univ _
      have memU := (mem_union.mp ih).resolve_right (fun hs => v.2.2 (Set.mem_toFinset.mp hs))
      obtain ⟨d,hd,hdv⟩ := mem_biUnion.mp memU
      by_contra missing
      have diff : c≠d := fun e => missing (e ▸ hd)
      exact (Finset.disjoint_left.mp (piece_disjoint G s diff)) inC hdv
    refine ⟨s,hS ▸ sone,?_,?_⟩
    · rw [Nat.card_eq_fintype_card,←card_univ,←all]
      exact Lexact
    · intro c
      rw [←piece_card G s c]
      have hc : c∈L := all ▸ mem_univ _
      apply le_antisymm _ (each c hc)
      by_contra! greater
      have strict : (∑ _ ∈ L, (k+2)) < ∑ d ∈ L, (C d).card :=
        sum_lt_sum each ⟨c,hc,greater⟩
      rw [←sizes] at strict
      simp [Lexact,Usize] at strict
  · rintro ⟨s,hs,hcount,hblock⟩ pm
    have oddB : Odd (k+2) := by obtain ⟨d,hd⟩ := hk; exact ⟨d+1,by omega⟩
    have allOdd : (deletion G s).coe.oddComponents=Set.univ := by
      ext c
      change Odd c.supp.ncard ↔ True
      simp [hblock,oddB]
    have viol : G.IsTutteViolator s := by
      change s.ncard < (deletion G s).coe.oddComponents.ncard
      rw [hs,allOdd,Set.ncard_univ,hcount]
      decide
    exact (SimpleGraph.tutte.mp pm s) viol

#print axioms extremal_characterization

namespace PetersenHelpers
open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L21-L24 (via LTS Wiki)
private theorem sum_indicator {X : Type*} (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ℕ) else 0) = (S.filter P).card := by
  rw [← sum_filter]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L26-L64 (via LTS Wiki)
private theorem card_mul_le_incident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : G.IsRegularOfDegree (2*k))
    (T : Finset V) : T.card * k ≤ (T.biUnion fun v => G.incidenceFinset v).card := by
  classical
  let E := T.biUnion fun v => G.incidenceFinset v
  have hsub : E ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp he
    exact G.incidenceFinset_subset v hv
  have hrow (v : V) (hv : v ∈ T) : E.filter (fun e : Sym2 V => v ∈ e) = G.incidenceFinset v := by
    ext e
    rw [G.incidenceFinset_eq_filter, mem_filter, mem_filter]
    exact ⟨fun h => ⟨hsub h.1, h.2⟩,
      fun h => ⟨mem_biUnion.mpr ⟨v, hv, by
        rw [G.incidenceFinset_eq_filter]
        exact mem_filter.mpr h⟩, h.2⟩⟩
  have hcounts : 2 * (T.card*k) ≤ 2 * E.card := by
    calc
      2 * (T.card*k) = ∑ _v ∈ T, 2*k := by simp; ring
      _ = ∑ v ∈ T, ∑ e ∈ E, if v ∈ (e : Sym2 V) then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro v hv
        calc
          2*k = (G.incidenceFinset v).card :=
            ((G.card_incidenceFinset_eq_degree v).trans (hG.degree_eq v)).symm
          _ = (E.filter (fun e : Sym2 V => v ∈ e)).card := congrArg card (hrow v hv).symm
          _ = _ := (sum_indicator E (fun e : Sym2 V => v ∈ e)).symm
      _ = ∑ e ∈ E, ∑ v ∈ T, if v ∈ (e : Sym2 V) then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _e ∈ E, 2 := by
        apply sum_le_sum
        intro e _
        calc
          _ = (T.filter (fun v : V => v ∈ e)).card := sum_indicator T (fun v : V => v ∈ e)
          _ ≤ e.toFinset.card := card_le_card fun _ hv =>
            Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
          _ ≤ _ := by rw [Sym2.card_toFinset]; split <;> omega
      _ = 2 * E.card := by simp [mul_comm]
  change T.card * k ≤ E.card
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L66-L91 (via LTS Wiki)
private theorem exists_incident_slot_assignment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : G.IsRegularOfDegree (2*k)) :
    ∃ f : V × Fin k → Sym2 V, Function.Injective f ∧
      ∀ s, f s ∈ G.incidenceFinset s.1 := by
  classical
  apply (all_card_le_biUnion_card_iff_exists_injective
    (fun s : V × Fin k => G.incidenceFinset s.1)).mp
  intro U
  let T := U.image Prod.fst
  have hU : U ⊆ T ×ˢ (univ : Finset (Fin k)) := by
    intro s hs
    exact mem_product.mpr ⟨mem_image_of_mem _ hs, mem_univ _⟩
  have hE : (T.biUnion fun v => G.incidenceFinset v) =
      U.biUnion (fun s => G.incidenceFinset s.1) := by
    ext e
    simp only [T, mem_biUnion, mem_image]
    constructor
    · rintro ⟨_, ⟨slot, hslot, rfl⟩, he⟩
      exact ⟨slot, hslot, he⟩
    · rintro ⟨slot, hslot, he⟩
      exact ⟨slot.1, ⟨slot, hslot, rfl⟩, he⟩
  calc
    U.card ≤ (T ×ˢ (univ : Finset (Fin k))).card := card_le_card hU
    _ = T.card*k := by simp
    _ ≤ (T.biUnion fun v => G.incidenceFinset v).card := card_mul_le_incident G k hG T
    _ = _ := congrArg Finset.card hE

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L93-L175 (via LTS Wiki)
theorem exists_balanced_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : G.IsRegularOfDegree (2*k)) :
    ∃ D : V → V → Prop, ∃ dD : DecidableRel D,
      letI := dD
      (∀ x y, D x y → G.Adj x y) ∧ (∀ x y, D x y → ¬ D y x) ∧
      (∀ x, (univ.filter (D x)).card = k) ∧
      (∀ y, (univ.filter (fun x => D x y)).card = k) := by
  classical
  obtain ⟨f, hinj, hf⟩ := exists_incident_slot_assignment G k hG
  let D (u v : V) : Prop := ∃ i : Fin k, f (u,i) = s(u,v)
  let decD : DecidableRel D := Classical.decRel _
  let _ : DecidableRel D := decD
  have hD (u v : V) (h : D u v) : G.Adj u v := by
    obtain ⟨i, hi⟩ := h
    exact G.mk'_mem_incidenceSet_left_iff.mp <|
      hi ▸ (G.mem_incidenceFinset _ _).mp (hf (u,i))
  have hAsym (u v : V) (hu : D u v) (hv : D v u) : False := by
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    have hs : (u,i) = (v,j) := hinj (hi.trans (Sym2.eq_swap.trans hj.symm))
    exact (hD u v ⟨i,hi⟩).ne (congrArg Prod.fst hs)
  have hEdgeCard : G.edgeFinset.card = Fintype.card V*k := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hEq : (∑ v : V, G.degree v) = 2*(Fintype.card V*k) := by
      simp_rw [hG.degree_eq]
      simp [sum_const, mul_assoc, mul_left_comm, mul_comm]
    rw [hEq] at hsum
    omega
  have hfcover : univ.image f = G.edgeFinset := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨s, _, hs⟩ := mem_image.mp he
      exact hs ▸ G.incidenceFinset_subset s.1 (hf s)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
        Fintype.card_fin, hEdgeCard]
  have hwhole (u v : V) (hadj : G.Adj u v) : D u v ∨ D v u := by
    have he : s(u,v) ∈ G.edgeFinset := by simpa using hadj
    rw [← hfcover] at he
    obtain ⟨⟨x,i⟩, _, hi⟩ := mem_image.mp he
    have hx : s(u,v) ∈ G.incidenceFinset x := hi ▸ hf (x,i)
    have hpair := (G.mk'_mem_incidenceSet_iff.mp ((G.mem_incidenceFinset _ _).mp hx)).2
    rcases hpair with rfl | rfl
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨i, hi.trans Sym2.eq_swap⟩
  have hOut (u : V) : (univ.filter (D u)).card = k := by
    have hstem (i : Fin k) : ∃ v : V, f (u,i) = s(u,v) := by
      apply Sym2.mem_iff_exists.mp
      have hi := hf (u,i)
      rw [G.incidenceFinset_eq_filter] at hi
      exact (mem_filter.mp hi).2
    let w (i : Fin k) : V := (hstem i).choose
    have hw (i : Fin k) : f (u,i) = s(u,w i) := (hstem i).choose_spec
    have hwinj : Function.Injective w := by
      intro i j h
      exact congrArg Prod.snd (hinj ((hw i).trans (h ▸ hw j).symm))
    have heq : univ.image w = univ.filter (D u) := by
      ext v
      simp only [mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, hw i⟩
      · rintro ⟨i, hi⟩
        have he : s(u,w i) = s(u,v) := (hw i).symm.trans hi
        have hm : w i ∈ s(u,v) := he ▸ Sym2.mem_mk_right _ _
        exact ⟨i, (Sym2.mem_iff.mp hm).resolve_left (hD u _ ⟨i,hw i⟩).ne.symm⟩
    rw [← heq, card_image_of_injective _ hwinj, card_univ, Fintype.card_fin]
  refine ⟨D, decD, hD, hAsym, hOut, ?_⟩
  intro u
  let A := univ.filter (D u)
  let B := univ.filter (fun v => D v u)
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hAsym u v (mem_filter.mp hva).2 (mem_filter.mp hvb).2
  have hu : A ∪ B = G.neighborFinset u := by
    ext v
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
    exact ⟨fun h => h.elim (hD u v) (fun hv => (hD v u hv).symm), hwhole u v⟩
  have hs : (A ∪ B).card = 2*k := by
    rw [hu, card_neighborFinset_eq_degree, hG.degree_eq]
  rw [card_union_of_disjoint hd, show A.card = k from hOut u] at hs
  change B.card = k
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L184-L217 (via LTS Wiki)
private theorem exists_perm_of_biregular
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (k : ℕ) (hk : 0 < k)
    (hOut : ∀ x, (univ.filter (D x)).card = k)
    (hIn : ∀ y, (univ.filter (fun x => D x y)).card = k) :
    ∃ f : Equiv.Perm V, ∀ x, D x (f x) := by
  have hall (S : Finset V) : S.card ≤ (univ.filter (fun y => ∃ x ∈ S, D x y)).card := by
    let N := univ.filter (fun y => ∃ x ∈ S, D x y)
    have oneSum (T : Finset V) (p : V → Prop) [DecidablePred p] :
        (∑ y ∈ T, if p y then (1 : ℕ) else 0) = (T.filter p).card := by
      rw [← Finset.sum_filter]
      simp
    have row (x : V) (hx : x ∈ S) : N.filter (D x) = univ.filter (D x) := by
      ext y
      simp only [N, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨⟨x, hx, h⟩, h⟩⟩
    have col (y : V) : S.filter (fun x => D x y) ⊆ univ.filter (fun x => D x y) :=
      filter_subset_filter _ (subset_univ S)
    have hCounts : S.card * k ≤ N.card * k := calc
      S.card * k = ∑ _x ∈ S, k := by simp
      _ = ∑ x ∈ S, ∑ y ∈ N, if D x y then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro x hx
        rw [oneSum, row x hx, hOut]
      _ = ∑ y ∈ N, ∑ x ∈ S, if D x y then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _y ∈ N, k := by
        apply sum_le_sum
        intro y _
        rw [oneSum, ← hIn y]
        exact card_le_card (col y)
      _ = N.card * k := by simp
    exact Nat.le_of_mul_le_mul_right hCounts hk
  obtain ⟨f, hFi, hF⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective D).mp hall
  exact ⟨Equiv.ofBijective f ⟨hFi, Finite.injective_iff_surjective.mp hFi⟩, hF⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L220-L260 (via LTS Wiki)
theorem exists_two_regular_of_balanced_orientation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → V → Prop) [DecidableRel D] (k : ℕ) (hk : 0 < k)
    (hD : ∀ x y, D x y → G.Adj x y) (hAsym : ∀ x y, D x y → ¬ D y x)
    (hOut : ∀ x, (univ.filter (D x)).card = k)
    (hIn : ∀ y, (univ.filter (fun x => D x y)).card = k) :
    ∃ H : SimpleGraph V, ∃ decH : DecidableRel H.Adj, letI := decH
      H ≤ G ∧ H.IsRegularOfDegree 2 := by
  obtain ⟨f, hF⟩ := exists_perm_of_biregular D k hk hOut hIn
  have hNoFix (x : V) : f x ≠ x := fun h =>
    G.irrefl (h ▸ hD x (f x) (hF x))
  let H : SimpleGraph V :=
    { Adj := fun x y => f x = y ∨ f y = x
      symm := ⟨fun _ _ => Or.symm⟩
      loopless := ⟨fun x h => h.elim (hNoFix x) (hNoFix x)⟩ }
  let decH : DecidableRel H.Adj := fun x y => by
    change Decidable (f x = y ∨ f y = x)
    infer_instance
  let _ : DecidableRel H.Adj := decH
  refine ⟨H, decH, ?_, ?_⟩
  · intro x y h
    rcases (show f x = y ∨ f y = x from h) with he | he
    · exact he ▸ hD x (f x) (hF x)
    · exact (he ▸ hD y (f y) (hF y)).symm
  · intro x
    have hNbr : H.neighborFinset x = {f x, f.symm x} := by
      ext y
      rw [mem_neighborFinset, mem_insert, mem_singleton]
      change (f x = y ∨ f y = x) ↔ _
      have hy : f y = x ↔ y = f.symm x := by
        rw [← f.eq_symm_apply]
      rw [hy]
      exact or_congr eq_comm Iff.rfl
    have hNe : f x ≠ f.symm x := by
      intro he
      have hw : D (f x) x := by
        simpa only [he, Equiv.apply_symm_apply] using hF (f x)
      exact hAsym x (f x) (hF x) hw
    change (H.neighborFinset x).card = 2
    rw [hNbr]
    simp [hNe]

end PetersenHelpers

private theorem degree_diff {A H : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel H.Adj]
    (h : H ≤ A) (v : V) : (A \ H).degree v = A.degree v-H.degree v := by
  change ((A \ H).neighborFinset v).card = _
  rw [neighborFinset_sdiff,card_sdiff_of_subset]
  · rfl
  · intro w hw
    exact (A.mem_neighborFinset v w).mpr (h ((H.mem_neighborFinset v w).mp hw))

private theorem degree_union {A H : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel H.Adj]
    (h : Disjoint A H) (v : V) : (A ⊔ H).degree v = A.degree v+H.degree v := by
  change ((A ⊔ H).neighborFinset v).card = _
  rw [neighborFinset_sup,card_union_of_disjoint (disjoint_neighborFinset_of_disjoint A H v h)]
  rfl

/-- For the entire quintic upper-bound search it suffices to consider a cubic
spanning base and an edge-disjoint spanning union of cycles. -/
theorem cubic_and_two_factor (reg : G.IsRegularOfDegree 5) (hn : Fintype.card V ≤ 20) :
    ∃ B F : SimpleGraph V, B ⊔ F = G ∧ Disjoint B F ∧
      (∀ v, Nat.card (B.neighborSet v) = 3) ∧
      ∀ v, Nat.card (F.neighborSet v) = 2 := by
  classical
  obtain ⟨M,pm⟩ := perfect_matching_of_small_order G (by decide : Odd 5) reg hn
  let A := M.spanningCoe
  let decA : DecidableRel A.Adj := Classical.decRel _
  let _ := decA
  have hAG : A ≤ G := M.spanningCoe_le
  have one (v : V) : A.degree v = 1 := by
    rw [show A.degree v = M.degree v from Subgraph.degree_spanningCoe v]
    exact (Subgraph.isPerfectMatching_iff_forall_degree.mp pm) v
  let H := G \ A
  have regH : H.IsRegularOfDegree (2*2) := by
    intro v
    change (G \ A).degree v = _
    rw [degree_diff hAG,reg v,one v]
  obtain ⟨D,dD,hD,asym,outD,inD⟩ :=
    PetersenHelpers.exists_balanced_orientation H 2 regH
  let _ := dD
  obtain ⟨P,decP,hPH,two⟩ := PetersenHelpers.exists_two_regular_of_balanced_orientation
    H D 2 (by decide) hD asym outD inD
  let _ := decP
  have hAP : Disjoint A P := by
    rw [SimpleGraph.disjoint_left]
    intro x y ha hp
    exact (hPH hp).2 ha
  let B := A ⊔ P
  have hBG : B ≤ G := sup_le hAG (hPH.trans sdiff_le)
  have three (v : V) : B.degree v = 3 := by
    change (A ⊔ P).degree v=_
    rw [degree_union hAP,one v,two v]
  let F := G \ B
  have full : B ⊔ F = G := by
    change B ⊔ (G \ B) = G
    ext x y
    change (B.Adj x y ∨ G.Adj x y ∧ ¬B.Adj x y) ↔ G.Adj x y
    exact ⟨fun h => h.elim (fun h => hBG h) And.left,fun h => by tauto⟩
  have dis : Disjoint B F := disjoint_sdiff_self_right
  refine ⟨B,F,full,dis,fun v => ?_,fun v => ?_⟩
  · rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,three]
  · rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
    change (G \ B).degree v = _
    rw [degree_diff hBG,reg v,three v]

#print axioms cubic_and_two_factor

/-- This is exactly the structural leaf of the twenty-vertex reduction. -/
theorem quintic_census_factor (H : SimpleGraph (Fin 20))
    (reg : ∀ v, Nat.card (H.neighborSet v)=5) :
    ∃ B F : SimpleGraph (Fin 20), B ⊔ F=H ∧ Disjoint B F ∧
      (∀ v, Nat.card (B.neighborSet v)=3) ∧ ∀ v, Nat.card (F.neighborSet v)=2 := by
  classical
  apply cubic_and_two_factor H _ (by decide)
  intro v
  simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using reg v

#print axioms quintic_census_factor

end RegularMatching

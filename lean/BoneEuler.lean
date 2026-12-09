import Mathlib

/-! A self-contained proof of the ridge and codimension-three link equations for every closed even-dimensional combinatorial manifold in MO 103384. The final theorem discharges the second obligation of the submitted reduction. -/

/-!
# Realizable mean codimension-two degrees on a fixed closed combinatorial manifold
Source: https://mathoverflow.net/questions/103384
Credit: @seionwon

A finite pure complex is specified by its maximal faces. Stellar subdivision,
its inverse and relabeling generate PL equivalence. Sphere links express the
closed combinatorial manifold condition. A face of cardinality d has dimension
d−1. Write d=n+1=2h+e with e=0 or 1 and C=choose(d,2). The interval below has
lower endpoint 3n/(n−1) and upper endpoint C/(choose(h,2)+e*h/2). Every
interior rational occurs on arbitrarily large triangulations of the original
manifold. This is the higher-dimensional analogue of the interior-interval
theorem in the question.
-/

namespace OMA.S_mo_103384

abbrev Facet := Finset ℕ
abbrev Complex := Finset Facet

def faces (T : Complex) (k : ℕ) : Finset Facet := T.biUnion (Finset.powersetCard k)

def pure (d : ℕ) (T : Complex) : Prop := T.Nonempty ∧ ∀ f ∈ T, f.card = d

def link (T : Complex) (s : Facet) : Complex :=
  (T.filter (fun f => s ⊆ f)).image fun f => f \ s

def simplexBoundary (m : ℕ) : Complex :=
  (Finset.range m).image fun i => (Finset.range m).erase i

def stellar (T : Complex) (s : Facet) (v : ℕ) : Complex :=
  (T.filter (fun f => ¬ s ⊆ f)) ∪
    (T.filter (fun f => s ⊆ f)).biUnion (fun f => s.image (fun i => insert v (f.erase i)))

inductive Move : Complex → Complex → Prop
  | subdiv (T : Complex) (s : Facet) (v : ℕ) (hs : s.Nonempty) (hf : ∃ f ∈ T, s ⊆ f)
      (hv : ∀ f ∈ T, v ∉ f) : Move T (stellar T s v)
  | rename (T : Complex) (e : Equiv.Perm ℕ) : Move T (T.image (fun f => f.map e.toEmbedding))

abbrev PL := Relation.EqvGen Move

def closed (d : ℕ) (T : Complex) : Prop :=
  pure d T ∧ ∀ (f : Facet), f ∈ T → ∀ (s : Facet), s.Nonempty → s ⊆ f →
    PL (link T s) (simplexBoundary (d+1-s.card))

/-- Top faces and codimension-two faces. -/
def counts (d : ℕ) (T : Complex) : ℤ × ℤ := (T.card, (faces T (d-2)).card)

def sizeD (h e : ℕ) := 2*h+e

def incidence (h e : ℕ) : ℤ := (sizeD h e).choose 2

/-- Cross-multiplied strict interval for the rational p/q. -/
def interior (h e : ℕ) (p q : ℤ) : Prop :=
  let d := sizeD h e
  0 < p ∧ 0 < q ∧
    q * incidence h e * ((d:ℤ)-1) < p * (d.choose 3:ℤ) ∧
    p * (((1+e:ℕ):ℤ) * (h.choose 2:ℤ) + (e:ℤ)*h) <
      q * incidence h e * ((1+e:ℕ):ℤ)

end OMA.S_mo_103384
open OMA.S_mo_103384 Finset
open scoped BigOperators
namespace BoneEuler

def allFaces (T : OMA.S_mo_103384.Complex) := T.biUnion Finset.powerset
def alt (A : Finset Facet) : ℤ := ∑ s∈A, (-1:ℤ)^s.card

def localFaces (s : Facet) (v : ℕ) (f : Facet) :=
  ((insert v f).powerset).filter fun g => ¬s ⊆ g ∧ (v ∈ g → s ⊆ f)

theorem local_mem {s f g : Facet} {v : ℕ} :
    g ∈ localFaces s v f ↔ g.erase v ⊆ f ∧ ¬s ⊆ g ∧ (v∈g → s ⊆ f) := by
  simp [localFaces,subset_insert_iff]

theorem local_inter (s f g : Facet) (v : ℕ) :
    localFaces s v (f∩g) = localFaces s v f ∩ localFaces s v g := by
  ext a
  simp only [mem_inter,local_mem,subset_inter_iff]
  tauto

theorem simplex_inter (f g : Facet) : (f∩g).powerset=f.powerset∩g.powerset := by
  ext a
  simp only [mem_powerset,mem_inter,subset_inter_iff]

theorem local_untouched (s f : Facet) (v : ℕ) (hs : ¬s ⊆ f) (hv : v∉f) :
    localFaces s v f=f.powerset := by
  ext g
  rw [local_mem,mem_powerset]
  constructor
  · rintro ⟨h,_,hg⟩
    rwa [erase_eq_of_notMem (fun hv => hs (hg hv))] at h
  · intro h
    exact ⟨(erase_subset _ _).trans h,fun h' => hs (h'.trans h),fun hg => (hv (h hg)).elim⟩

theorem sum_cone (A : Finset Facet) (v : ℕ) (hv : ∀ g∈A, v∉g) :
    alt (A ∪ A.image (insert v))=0 := by
  have dis : Disjoint A (A.image (insert v)) := by
    apply Finset.disjoint_left.mpr
    intro f hf hmem
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hmem
    exact hv _ hf (mem_insert_self ..)
  have inj : Set.InjOn (insert v) (↑A : Set Facet) := by
    intro x hx y hy h
    have he := congrArg (fun s : Facet => s.erase v) h
    simpa [erase_insert (hv x hx),erase_insert (hv y hy)] using he
  simp only [alt,sum_union dis,sum_image inj]
  have eq : (∑ x∈A, (-1:ℤ)^(insert v x).card) = -(∑ x∈A, (-1:ℤ)^x.card) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    simp [card_insert_of_notMem (hv x hx),pow_succ]
  linarith

theorem simplex_cancel (f : Facet) (hn : f.Nonempty) : alt f.powerset=0 := by
  obtain ⟨v,hv⟩ := hn
  have eq := powerset_insert (f.erase v) v
  rw [insert_erase hv] at eq
  rw [eq]
  apply sum_cone
  intro g hg h
  exact (notMem_erase _ _) ((mem_powerset.mp hg) h)

theorem local_euler (s f : Facet) (v : ℕ) (hs : s.Nonempty) (hv : v∉f) :
    alt (localFaces s v f)=alt f.powerset := by
  by_cases h : s ⊆ f
  · let A := f.powerset.filter (fun g => ¬s ⊆ g)
    have hva : ∀ g∈A, v∉g := by
      intro g hg hvg
      exact hv ((mem_powerset.mp (mem_filter.mp hg).1) hvg)
    have hvs : v∉s := fun h' => hv (h h')
    have eq : localFaces s v f=A ∪ A.image (insert v) := by
      ext g
      rw [local_mem,mem_union,mem_image]
      constructor
      · rintro ⟨hg,hsg,_⟩
        by_cases vg : v∈g
        · right
          refine ⟨g.erase v,mem_filter.mpr ⟨mem_powerset.mpr hg,fun h' => hsg (h'.trans (erase_subset ..))⟩,insert_erase vg⟩
        · left
          rw [erase_eq_of_notMem vg] at hg
          exact mem_filter.mpr ⟨mem_powerset.mpr hg,hsg⟩
      · rintro (hg|⟨k,hk,rfl⟩)
        · obtain ⟨hgf,hsg⟩ := mem_filter.mp hg
          exact ⟨(erase_subset ..).trans (mem_powerset.mp hgf),hsg,fun _ => h⟩
        · obtain ⟨hkf,hsk⟩ := mem_filter.mp hk
          rw [erase_insert (hva _ hk),subset_insert_iff_of_notMem hvs]
          exact ⟨mem_powerset.mp hkf,hsk,fun _ => h⟩
    rw [eq,sum_cone _ _ hva,simplex_cancel _ (hs.mono h)]
  · rw [local_untouched _ _ _ h hv]

/-- Euler sums on unions are determined by those on all finite intersections. -/
theorem union_valuation (A B : Facet → Finset Facet) (V : Facet)
    (hA : ∀ a b, A (a∩b)=A a∩A b) (hB : ∀ a b, B (a∩b)=B a∩B b)
    (h : ∀ a ⊆ V, alt (A a)=alt (B a)) (T : OMA.S_mo_103384.Complex) :
    ∀ w ⊆ V, alt (T.biUnion fun f => A (f∩w))=alt (T.biUnion fun f => B (f∩w)) := by
  have distributive (P : Facet → Finset Facet) (hP : ∀ a b, P (a∩b)=P a∩P b)
      (S : Finset Facet) (a w : Facet) :
      P (a∩w) ∩ (S.biUnion fun f => P (f∩w)) = S.biUnion fun f => P (f∩(a∩w)) := by
    ext x
    simp only [mem_inter,mem_biUnion]
    constructor
    · rintro ⟨hx,f,hf,hfx⟩
      refine ⟨f,hf,?_⟩
      have hh : (a∩w)∩(f∩w)=f∩(a∩w) := by ext i; simp only [mem_inter];tauto
      rw [← hh,hP]; exact mem_inter.mpr ⟨hx,hfx⟩
    · rintro ⟨f,hf,hx⟩
      have hh : f∩(a∩w)=(a∩w)∩(f∩w) := by ext i; simp only [mem_inter];tauto
      rw [hh,hP,mem_inter] at hx
      exact ⟨hx.1,f,hf,hx.2⟩
  induction T using Finset.induction_on with
  | empty => intro w _;simp [alt]
  | @insert a S ha ih =>
    intro w hw
    simp only [biUnion_insert]
    have incl (P Q : Finset Facet) : alt (P∪Q)+alt (P∩Q)=alt P+alt Q := sum_union_inter
    have h1 := incl (A (a∩w)) (S.biUnion fun f => A (f∩w))
    have h2 := incl (B (a∩w)) (S.biUnion fun f => B (f∩w))
    rw [distributive A hA] at h1
    rw [distributive B hB] at h2
    linarith only [h1,h2,ih w hw,ih (a∩w) (inter_subset_right.trans hw),h (a∩w) (inter_subset_right.trans hw)]

theorem local_changed (s f : Facet) (v : ℕ) (h : s⊆f) (hv : v∉f) :
    localFaces s v f = s.biUnion (fun i => (insert v (f.erase i)).powerset) := by
  ext g
  rw [local_mem,mem_biUnion]
  constructor
  · rintro ⟨hg,hsg,_⟩
    obtain ⟨i,hi,hig⟩ := not_subset.mp hsg
    refine ⟨i,hi,mem_powerset.mpr (subset_insert_iff.mpr (subset_erase.mpr ⟨hg,?_⟩))⟩
    exact fun h' => hig ((erase_subset ..) h')
  · rintro ⟨i,hi,hg⟩
    have hfn := subset_erase.mp (subset_insert_iff.mp (mem_powerset.mp hg))
    have hiv : i ≠ v := fun he => hv (he ▸ h hi)
    refine ⟨hfn.1,fun hs => hfn.2 (mem_erase.mpr ⟨hiv,hs hi⟩),fun _ => h⟩

theorem stellar_faces (T : OMA.S_mo_103384.Complex) (s : Facet) (v : ℕ)
    (hv : ∀ f∈T, v∉f) : allFaces (stellar T s v)=T.biUnion (localFaces s v) := by
  ext a
  simp only [allFaces,mem_biUnion]
  constructor
  · rintro ⟨g,hg,ha⟩
    rcases mem_union.mp hg with h|h
    · obtain ⟨hg,hs⟩ := mem_filter.mp h
      exact ⟨g,hg,local_untouched _ _ _ hs (hv _ hg) ▸ ha⟩
    · obtain ⟨f,hf,hg⟩ := mem_biUnion.mp h
      obtain ⟨hf,hs⟩ := mem_filter.mp hf
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      exact ⟨f,hf,local_changed _ _ _ hs (hv _ hf) ▸ mem_biUnion.mpr ⟨i,hi,ha⟩⟩
  · rintro ⟨f,hf,ha⟩
    by_cases hs : s⊆f
    · rw [local_changed _ _ _ hs (hv _ hf)] at ha
      obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
      exact ⟨_,mem_union_right _ (mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hf,hs⟩,
        mem_image.mpr ⟨i,hi,rfl⟩⟩),hai⟩
    · rw [local_untouched _ _ _ hs (hv _ hf)] at ha
      exact ⟨f,mem_union_left _ (mem_filter.mpr ⟨hf,hs⟩),ha⟩

theorem stellar_euler (T : OMA.S_mo_103384.Complex) (s : Facet) (v : ℕ)
    (hs : s.Nonempty) (hv : ∀ f∈T, v∉f) : alt (allFaces T)=alt (allFaces (stellar T s v)) := by
  let V := T.biUnion id
  have hV : v∉V := by
    rintro h
    obtain ⟨f,hf,hv'⟩ := mem_biUnion.mp h
    exact hv f hf hv'
  have inc {f : Facet} (hf : f∈T) : f⊆V := fun a ha => mem_biUnion.mpr ⟨f,hf,ha⟩
  have trim (P : Facet → Finset Facet) :
      (T.biUnion fun f => P (f∩V))=T.biUnion P :=
    biUnion_congr rfl (fun f hf => by rw [inter_eq_left.mpr (inc hf)])
  have H := union_valuation powerset (localFaces s v) V simplex_inter (fun a b => local_inter s a b v)
    (fun a ha => (local_euler s a v hs (fun h => hV (ha h))).symm) T V Subset.rfl
  rw [trim,trim] at H
  rw [stellar_faces _ _ _ hv]
  exact H

theorem rename_euler (T : OMA.S_mo_103384.Complex) (e : Equiv.Perm ℕ) :
    alt (allFaces T)=alt (allFaces (T.image fun f => f.map e.toEmbedding)) := by
  let mapF : Facet → Facet := fun f => f.map e.toEmbedding
  have back (g : Facet) : mapF (g.map e.symm.toEmbedding)=g := by
    ext x
    simp [mapF]
  have eq : allFaces (T.image mapF)=(allFaces T).image mapF := by
    ext g
    simp only [allFaces,mem_biUnion,mem_image,mem_powerset]
    constructor
    · rintro ⟨f,⟨k,hk,rfl⟩,hgf⟩
      refine ⟨g.map e.symm.toEmbedding,⟨k,hk,?_⟩,back g⟩
      apply (map_subset_map (f:=e.toEmbedding)).mp
      change mapF _ ⊆ _
      rwa [back]
    · rintro ⟨a,⟨f,hf,ha⟩,rfl⟩
      exact ⟨mapF f,⟨f,hf,rfl⟩,(map_subset_map (f:=e.toEmbedding)).mpr ha⟩
  change _ = alt (allFaces (T.image mapF))
  rw [eq]
  simp only [alt,sum_image (map_injective e.toEmbedding).injOn,mapF,card_map]

theorem pl_euler {T U : OMA.S_mo_103384.Complex} (h : PL T U) :
    alt (allFaces T)=alt (allFaces U) := by
  induction h with
  | rel x y step =>
    cases step with
    | subdiv s v hs hf hv => exact stellar_euler _ s v hs hv
    | rename e => exact rename_euler _ e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

theorem all_mem {T : OMA.S_mo_103384.Complex} {g : Facet} :
    g∈allFaces T ↔ ∃ f∈T, g⊆f := by simp only [allFaces,mem_biUnion,mem_powerset]

theorem faces_mem {T : OMA.S_mo_103384.Complex} {k : ℕ} {g : Facet} :
    g∈faces T k ↔ g∈allFaces T ∧ g.card=k := by
  simp only [faces,mem_biUnion,mem_powersetCard,all_mem]
  aesop

theorem top_faces {T : OMA.S_mo_103384.Complex} {d : ℕ} (h : pure d T) : faces T d=T := by
  ext a
  rw [faces_mem,all_mem]
  constructor
  · rintro ⟨⟨f,hf,ha⟩,hc⟩
    exact (eq_of_subset_of_card_le ha (by rw [h.2 _ hf,hc])) ▸ hf
  · intro ha
    exact ⟨⟨a,ha,Subset.rfl⟩,h.2 _ ha⟩

theorem all_link (T : OMA.S_mo_103384.Complex) (s : Facet) :
    allFaces (link T s)=((allFaces T).filter (fun g => s⊆g)).image (fun g => g \ s) := by
  ext a
  rw [all_mem,mem_image]
  constructor
  · rintro ⟨b,hb,ha⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    obtain ⟨hf,hs⟩ := mem_filter.mp hf
    have dis : Disjoint a s := disjoint_left.mpr fun x hx => (mem_sdiff.mp (ha hx)).2
    refine ⟨a∪s,mem_filter.mpr ⟨all_mem.mpr ⟨f,hf,union_subset ((ha.trans (sdiff_subset ..))) hs⟩,
      subset_union_right⟩,?_⟩
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun H => H.1.resolve_right H.2,fun hi => ⟨Or.inl hi,disjoint_left.mp dis hi⟩⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨hgf,hsg⟩ := mem_filter.mp hg
    obtain ⟨f,hf,hsub⟩ := all_mem.mp hgf
    exact ⟨f \ s,mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hsg.trans hsub⟩,rfl⟩,(fun i hi => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)⟩

theorem link_alt (T : OMA.S_mo_103384.Complex) (s : Facet) :
    alt (allFaces (link T s)) =
      ∑ g∈allFaces T, if s⊆g then (-1:ℤ)^(g.card-s.card) else 0 := by
  have inj : Set.InjOn (fun g : Facet => g \ s) (↑((allFaces T).filter (fun g => s⊆g)) : Set Facet) := by
    intro a ha b hb eq
    have H := congrArg (fun g : Facet => g∪s) eq
    simpa only [sdiff_union_of_subset (mem_filter.mp ha).2,sdiff_union_of_subset (mem_filter.mp hb).2] using H
  rw [all_link,alt,sum_image inj,← sum_filter]
  apply sum_congr rfl
  intro g hg
  rw [card_sdiff_of_subset (mem_filter.mp hg).2]

theorem incidence_sum (T : OMA.S_mo_103384.Complex) (k : ℕ) :
    ∑ s∈faces T k, alt (allFaces (link T s)) =
      ∑ f∈allFaces T, (f.card.choose k:ℤ)*(-1:ℤ)^(f.card-k) := by
  simp_rw [link_alt]
  calc
    _ = ∑ s∈faces T k, ∑ f∈allFaces T, if s⊆f then (-1:ℤ)^(f.card-k) else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [(faces_mem.mp hs).2]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f hf
      have eq : (faces T k).filter (fun s => s⊆f)=f.powersetCard k := by
        ext s
        simp only [mem_filter,faces_mem,mem_powersetCard]
        constructor
        · rintro ⟨⟨_,hc⟩,hs⟩; exact ⟨hs,hc⟩
        · rintro ⟨hs,hc⟩
          obtain ⟨g,hg,hfg⟩ := all_mem.mp hf
          exact ⟨⟨all_mem.mpr ⟨g,hg,hs.trans hfg⟩,hc⟩,hs⟩
      rw [← sum_filter,eq,sum_const,card_powersetCard,nsmul_eq_mul]

theorem sum_by_size (T : OMA.S_mo_103384.Complex) (d : ℕ) (h : pure d T) (w : ℕ → ℤ) :
    ∑ f∈allFaces T, w f.card = ∑ j∈range (d+1), ((faces T j).card:ℤ)*w j := by
  have bound {f : Facet} (hf : f∈allFaces T) : f.card∈range (d+1) := by
    obtain ⟨g,hg,hfg⟩ := all_mem.mp hf
    have := card_le_card hfg
    rw [h.2 _ hg] at this
    exact mem_range.mpr (by omega)
  have hsum := sum_fiberwise_of_maps_to (s:=allFaces T) (t:=range (d+1)) (g:=fun f : Facet => f.card)
    (fun f hf => bound hf) (fun f : Facet => w f.card)
  rw [← hsum]
  apply sum_congr rfl
  intro j _
  have eq : ((allFaces T).filter fun f => f.card=j)=faces T j := by
    ext g; simp only [mem_filter,faces_mem]
  rw [eq]
  calc
    _ = ∑ _f∈faces T j, w j := by
      apply sum_congr rfl
      intro f hf
      rw [(faces_mem.mp hf).2]
    _ = _ := by simp

theorem near_top (T : OMA.S_mo_103384.Complex) (k b : ℕ) (h : pure (k+b) T) :
    ∑ s∈faces T k, alt (allFaces (link T s)) =
      ∑ i∈range (b+1), ((faces T (k+i)).card:ℤ)*((k+i).choose k:ℤ)*(-1:ℤ)^i := by
  rw [incidence_sum,sum_by_size T (k+b) h (fun j => (j.choose k:ℤ)*(-1:ℤ)^(j-k))]
  rw [show k+b+1=k+(b+1) by omega,sum_range_add]
  have small : (∑ j∈range k, ((faces T j).card:ℤ)*((j.choose k:ℤ)*(-1:ℤ)^(j-k)))=0 := by
    apply sum_eq_zero
    intro j hj
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  rw [small,zero_add]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_sub_cancel_left]
  ring

theorem links_constant (T : OMA.S_mo_103384.Complex) (k d : ℕ) (h : closed d T)
    (hk : 0<k) (hc : d+1-k=2 ∨ d+1-k=4) :
    (∑ s∈faces T k, alt (allFaces (link T s))) = -((faces T k).card:ℤ) := by
  have h2 : alt (allFaces (simplexBoundary 2)) = -1 := by decide +kernel
  have h4 : alt (allFaces (simplexBoundary 4)) = -1 := by decide +kernel
  calc
    _ = ∑ _s∈faces T k, (-1:ℤ) := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨hmem,card⟩ := faces_mem.mp hs
      obtain ⟨f,hf,hsub⟩ := all_mem.mp hmem
      have he := pl_euler (h.2 f hf s (card_pos.mp (by omega)) hsub)
      rw [card] at he
      rcases hc with hi|hi <;> rw [hi] at he
      · exact he.trans h2
      · exact he.trans h4
    _ = _ := by simp

/-- Codimension one and three face incidence relations, deduced from PL-spherical links. -/
theorem even_equations (h : ℕ) (hh : 2≤h) (T : OMA.S_mo_103384.Complex)
    (hT : closed (sizeD h 1) T) :
    let F := (counts (sizeD h 1) T).1
    let B := (counts (sizeD h 1) T).2
    ∃ R L E : ℤ, (2*(h:ℤ)+1)*F=2*R ∧
      2*L=(2*(h:ℤ)-1)*B-(h:ℤ)*(2*(h:ℤ)-1)*R+E*F := by
  let k := 2*h-2
  have hdim : sizeD h 1=k+3 := by dsimp [sizeD,k];omega
  have hk : 0<k := by dsimp [k];omega
  have hd : k+2=2*h := by dsimp [k];omega
  have hp : closed (k+3) T := hdim ▸ hT
  have near1 := near_top T (k+2) 1 hp.1
  have near3 := near_top T k 3 hp.1
  rw [links_constant T (k+2) (k+3) hp (by omega) (Or.inl (by omega))] at near1
  rw [links_constant T k (k+3) hp hk (Or.inr (by omega))] at near3
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,Nat.choose_self,Nat.cast_one,
      pow_zero,mul_one,pow_one,Nat.choose_succ_self_right] at near1 near3
  let R : ℤ := (faces T (k+2)).card
  let L : ℤ := (faces T k).card
  let B : ℤ := (faces T (k+1)).card
  let F : ℤ := T.card
  have htop : faces T (k+3)=T := top_faces hp.1
  have htop1 : faces T (k+2+1)=T := htop
  have coef1 : ((k+1:ℕ):ℤ)=2*(h:ℤ)-1 := by omega
  have coef3 : ((k+3:ℕ):ℤ)=2*(h:ℤ)+1 := by omega
  have coef2 : (((k+2).choose k:ℕ):ℤ)=(h:ℤ)*(2*(h:ℤ)-1) := by
    rw [← Nat.choose_symm (by omega : k≤k+2),show k+2-k=2 by omega,hd]
    have H : (((2*h).choose 2:ℕ):ℚ)=(h:ℚ)*(2*(h:ℚ)-1) := by
      rw [Nat.cast_choose_two];push_cast;ring
    exact_mod_cast H
  rw [htop1] at near1
  rw [htop] at near3
  change -R=R+(F*(((k+2+1:ℕ):ℤ))*(-1)) at near1
  change -L=L+B*(((k+1:ℕ):ℤ))*(-1)+R*(((k+2).choose k:ℕ):ℤ)*(-1)^2+
    F*(((k+3).choose k:ℕ):ℤ)*(-1)^3 at near3
  rw [coef2,coef1] at near3
  have eq : (counts (sizeD h 1) T).2=B := by
    change ((faces T (sizeD h 1-2)).card:ℤ)=_
    rw [hdim,show k+3-2=k+1 by omega]
  refine ⟨R,L,((k+3).choose k:ℤ),?_,?_⟩
  · change (2*(h:ℤ)+1)*F=2*R
    rw [show ((k+2+1:ℕ):ℤ)=2*(h:ℤ)+1 from coef3] at near1
    linarith only [near1]
  · rw [eq]
    change 2*L=(2*(h:ℤ)-1)*B-(h:ℤ)*(2*(h:ℤ)-1)*R+_ * F
    linarith only [near3]

end BoneEuler

#print axioms BoneEuler.even_equations

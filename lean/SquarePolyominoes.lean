import OMAStatements.S_mo_244593
import Mathlib

/-!
# Filled 2-by-2 squares in fixed polyominoes

Credit: @seionwon. The project statement and its enumeration conventions
are by @Venkat-RJ, after MathOverflow question 244593. Orientations are
retained, and translations are identified.

The marked-square bijection applies with or without holes. To determine
the support, expand all square anchors by a unit square and bound the
added cells using the two coordinate projections. For every size and
admissible count we exhibit a connected hole-free Ferrers diagram.
-/

namespace OMA.P_mo_244593

open OMA.S_mo_244593 Finset

/-! ## Connected shapes generated from a seed -/

def Adj (p q : Cell) : Prop := q ∈ neighbors p

lemma adj_iff (p q : Cell) : Adj p q ↔ q-p ∈ steps := by
  constructor
  · rintro h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    simpa using hd
  · intro h
    exact Finset.mem_image.mpr ⟨q-p,h,sub_add_cancel _ _⟩

lemma neg_step {d : Cell} (h : d ∈ steps) : -d ∈ steps := by
  simp only [steps,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

lemma adj_symm {p q : Cell} (h : Adj p q) : Adj q p := by
  rw [adj_iff] at h ⊢
  simpa using neg_step h

lemma frontier_iff {q : Cell} {S : Shape} : q ∈ frontier S ↔ q ∉ S ∧ ∃ p∈S, Adj p q := by
  simp only [OMA.S_mo_244593.frontier,mem_sdiff,mem_biUnion,Adj,and_comm]

def edge (A : Shape) (p q : Cell) : Prop := p ∈ A ∧ q ∈ A ∧ Adj p q
abbrev reach (A : Shape) (p q : Cell) := Relation.ReflTransGen (edge A) p q

lemma reach_symm {A : Shape} {p q : Cell} (h : reach A p q) : reach A q p := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (Relation.ReflTransGen.single (show edge A _ _ from ⟨step.2.1,step.1,adj_symm step.2.2⟩)).trans ih

lemma reach_mono {A B : Shape} (h : A⊆B) {p q : Cell} (r : reach A p q) : reach B p q := by
  induction r with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail ⟨h st.1,h st.2.1,st.2.2⟩

def covers (S A : Shape) : Prop := ∀ q∈A, ∃ p∈S, reach A p q
def Connected (A : Shape) : Prop := ∀ p∈A, ∀ q∈A, reach A p q

lemma frontier_reached {S A : Shape} (hs : S ⊂ A) (hc : covers S A) : ∃ q∈frontier S, q∈A := by
  by_contra! none
  suffices A ⊆ S from (Finset.ssubset_iff_subset_ne.mp hs).2 (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hs).1 this)
  intro q hq
  obtain ⟨p,hp,path⟩ := hc q hq
  induction path with
  | refl => exact hp
  | tail _ st ih =>
    by_contra out
    exact none _ (frontier_iff.mpr ⟨out,_,ih st.1,st.2.2⟩) st.2.1

lemma grow_iff (k : ℕ) (S A : Shape) :
    A∈grow k S ↔ S⊆A ∧ A.card=S.card+k ∧ covers S A := by
  induction k generalizing S with
  | zero =>
    simp only [grow,mem_singleton,add_zero]
    constructor
    · rintro rfl
      exact ⟨Finset.Subset.rfl,rfl,fun q hq => ⟨q,hq,.refl⟩⟩
    · rintro ⟨hs,card,_⟩
      exact (Finset.eq_of_subset_of_card_le hs card.le).symm
  | succ k ih =>
    simp only [grow,mem_biUnion]
    constructor
    · rintro ⟨q,hq,rest⟩
      obtain ⟨fresh,p,hp,adj⟩ := frontier_iff.mp hq
      obtain ⟨sub,card,covered⟩ := (ih (insert q S)).mp rest
      refine ⟨(subset_insert _ _).trans sub,?_,?_⟩
      · rw [card_insert_of_notMem fresh] at card
        omega
      · intro y hy
        obtain ⟨z,hz,path⟩ := covered y hy
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨p,hp,(Relation.ReflTransGen.single (show edge A p z from ⟨sub (mem_insert_of_mem hp),sub (mem_insert_self _ _),adj⟩)).trans path⟩
        · exact ⟨z,hz,path⟩
    · rintro ⟨sub,card,covered⟩
      have strict : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro eq; rw [eq] at card; omega⟩
      obtain ⟨q,hq,qa⟩ := frontier_reached strict covered
      refine ⟨q,hq,(ih _).mpr ⟨insert_subset qa sub,?_,?_⟩⟩
      · rw [card_insert_of_notMem (frontier_iff.mp hq).1]
        omega
      · intro y hy
        obtain ⟨p,hp,path⟩ := covered y hy
        exact ⟨p,mem_insert_of_mem hp,path⟩

lemma connected_grow_iff (k : ℕ) {S A : Shape} (hne : S.Nonempty) (hc : Connected S) :
    A∈grow k S ↔ S⊆A ∧ A.card=S.card+k ∧ Connected A := by
  rw [grow_iff]
  constructor
  · rintro ⟨hs,hcard,cover⟩
    refine ⟨hs,hcard,?_⟩
    intro p hp q hq
    obtain ⟨s,ss,ps⟩ := cover p hp
    obtain ⟨t,ts,tq⟩ := cover q hq
    exact (reach_symm ps).trans ((reach_mono hs (hc s ss t ts)).trans tq)
  · rintro ⟨hs,hcard,conn⟩
    obtain ⟨p,hp⟩ := hne
    exact ⟨hs,hcard,fun q hq => ⟨p,hp,conn p (hs hp) q hq⟩⟩

lemma singleton_conn (p : Cell) : Connected {p} := by
  intro q hq r hr
  simp only [mem_singleton] at hq hr
  subst q; subst r; exact .refl

lemma rooted_iff (k : ℕ) (A : Shape) :
    A ∈ rooted k ↔ 0 ∈ A ∧ A.card=k+1 ∧ Connected A := by
  simpa only [rooted,card_singleton,singleton_subset_iff,Nat.add_comm 1 k] using
    (connected_grow_iff k (A:=A) (Finset.singleton_nonempty (0:Cell)) (singleton_conn _))

lemma square_conn : Connected square := by
  let o : Cell := (0,0)
  let u : Cell := (1,0)
  let v : Cell := (0,1)
  let w : Cell := (1,1)
  have ou : reach square o u := .single (by unfold edge Adj; decide)
  have ov : reach square o v := .single (by unfold edge Adj; decide)
  have uw : reach square u w := .single (by unfold edge Adj; decide)
  have fromOrigin (p : Cell) (hp : p∈square) : reach square o p := by
    simp only [square,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ou.trans uw
    · exact ou
    · exact ov
    · exact .refl
  exact fun p hp q hq => (reach_symm (fromOrigin p hp)).trans (fromOrigin q hq)
lemma square_card : square.card=4 := by decide
lemma zero_in_square : (0:Cell) ∈ square := by decide

/-! ## The peeling algorithm and finite trapped sets of vacant cells -/

def trapped (A T : Shape) : Prop := ∀ p∈T, ∀ q, Adj p q → q ∈ T ∨ q ∈ A

lemma peel_fixed {A T : Shape} : peel A T=T ↔ trapped A T := by
  simp only [peel,Finset.filter_eq_self,Finset.subset_iff,Finset.mem_union,trapped,Adj]

lemma trapped_inside_peel {A T H : Shape} (sub : H⊆T) (safe : trapped A H) : H⊆peel A T := by
  intro p hp
  refine Finset.mem_filter.mpr ⟨sub hp,?_⟩
  intro q hq
  exact Finset.mem_union.mpr ((safe p hp q hq).imp (fun h => sub h) id)

lemma core_spec (A T : Shape) : OMA.S_mo_244593.interior A T ⊆ T ∧ trapped A (OMA.S_mo_244593.interior A T) ∧
    ∀ H⊆T, trapped A H → H⊆OMA.S_mo_244593.interior A T := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases fixed : peel A T=T
    · have e : OMA.S_mo_244593.interior A T=T := by rw [OMA.S_mo_244593.interior,dif_pos fixed]
      rw [e]
      exact ⟨Finset.Subset.rfl,peel_fixed.mp fixed,fun _ hs _ => hs⟩
    · have e : OMA.S_mo_244593.interior A T=OMA.S_mo_244593.interior A (peel A T) := by rw [OMA.S_mo_244593.interior,dif_neg fixed]
      have smaller : (peel A T).card < n := (Finset.card_lt_card ((Finset.filter_subset _ T).ssubset_of_ne fixed)).trans_eq hcard
      have spec := ih _ smaller (peel A T) rfl
      rw [e]
      exact ⟨spec.1.trans (Finset.filter_subset _ _),spec.2.1,fun H hs ht => spec.2.2 H (trapped_inside_peel hs ht) ht⟩

def size (p : Cell) := p.1.natAbs+p.2.natAbs

lemma axis_iff {r : ℕ} {i : ℤ} : i ∈ axisRange r ↔ -(r:ℤ) ≤ i ∧ i ≤ r := by
  simp only [axisRange,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨(i+r).toNat,by omega,by omega⟩

lemma outward (p : Cell) : ∃ q, Adj p q ∧ size q=size p+1 := by
  obtain ⟨a,b⟩ := p
  by_cases ha : 0 ≤ a
  · refine ⟨(a+1,b),?_,?_⟩
    · rw [adj_iff]
      change (a+1-a,b-b) ∈ steps
      simp [steps]
    · change (a+1).natAbs+b.natAbs=a.natAbs+b.natAbs+1
      have pos : 0 ≤ a+1 := by omega
      omega
  · refine ⟨(a-1,b),?_,?_⟩
    · rw [adj_iff]
      change (a-1-a,b-b) ∈ steps
      simp [steps]
    · change (a-1).natAbs+b.natAbs=a.natAbs+b.natAbs+1
      omega

lemma trapped_box {A T : Shape} (ht : trapped A T) : T⊆box A := by
  intro p hp
  obtain ⟨z,hz,big⟩ := T.exists_max_image size ⟨p,hp⟩
  obtain ⟨w,neighbor,sz⟩ := outward z
  have outside : w∉T := by intro hw; have := big w hw; omega
  have wa : w∈A := (ht z hz w neighbor).resolve_left outside
  have cap : size w ≤ radius A := Finset.le_sup wa
  have bnd : size p ≤ radius A := by have := big p hp; omega
  have left : (p.1.natAbs:ℤ) ≤ radius A := by unfold size at bnd; omega
  have right : (p.2.natAbs:ℤ) ≤ radius A := by unfold size at bnd; omega
  rw [Int.natCast_natAbs] at left right
  exact Finset.mem_product.mpr ⟨axis_iff.mpr (abs_le.mp left),axis_iff.mpr (abs_le.mp right)⟩

lemma holeFree_iff (A : Shape) : holeFree A=true ↔ ∀ T, Disjoint T A → trapped A T → T=∅ := by
  rw [holeFree,beq_iff_eq]
  let B := box A \ A
  let K := OMA.S_mo_244593.interior A B
  have spec := core_spec A B
  constructor
  · intro empty T hd ht
    have inside : T⊆B := fun _ hp => Finset.mem_sdiff.mpr ⟨trapped_box ht hp,Finset.disjoint_left.mp hd hp⟩
    have sub := spec.2.2 T inside ht
    rw [show OMA.S_mo_244593.interior A B = ∅ from empty] at sub
    exact Finset.subset_empty.mp sub
  · intro h
    have disj : Disjoint K A := Finset.disjoint_left.mpr (fun _ hi => (Finset.mem_sdiff.mp (spec.1 hi)).2)
    exact h K disj spec.2.1

/-! ## Translations, lexicographic representatives, and invariance of holes -/

lemma mem_shift_add (d p : Cell) (A : Shape) : d+p ∈ shift d A ↔ p∈A := by simp [shift]

lemma mem_shift_iff (d q : Cell) (A : Shape) : q ∈ shift d A ↔ q-d∈A := by
  simpa only [add_sub_cancel_left,add_sub_cancel_right,add_sub_cancel] using
    (show d+(q-d) ∈ shift d A ↔ q-d ∈ A from mem_shift_add _ _ _)

lemma shift_comp (d e : Cell) (A : Shape) : shift d (shift e A) = shift (d+e) A := by
  ext p
  simp only [mem_shift_iff]
  rw [show p-d-e = p-(d+e) by abel]

lemma shift_zero (A : Shape) : shift 0 A=A := by simp [shift]

lemma shift_inv (d : Cell) (A : Shape) : shift (-d) (shift d A) = A := by rw [shift_comp,neg_add_cancel,shift_zero]

lemma shift_card (d : Cell) (A : Shape) : (shift d A).card=A.card :=
  Finset.card_image_of_injective A (add_left_injective d)

lemma shift_subset (d : Cell) (A B : Shape) : shift d A ⊆ shift d B ↔ A⊆B := by
  constructor
  · intro h p hp
    exact (mem_shift_add _ _ _).mp (h ((mem_shift_add _ _ _).mpr hp))
  · intro h p hp
    exact (mem_shift_iff _ _ _).mpr (h ((mem_shift_iff _ _ _).mp hp))

lemma adj_add (d p q : Cell) : Adj (d+p) (d+q) ↔ Adj p q := by simp [adj_iff]

lemma shift_reach (d : Cell) {p q : Cell} {A : Shape} (h : reach A p q) :
    reach (shift d A) (d+p) (d+q) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail ⟨(mem_shift_add _ _ _).mpr st.1,(mem_shift_add _ _ _).mpr st.2.1,(adj_add _ _ _).mpr st.2.2⟩

lemma shift_conn (d : Cell) {A : Shape} (hc : Connected A) : Connected (shift d A) := by
  intro p hp q hq
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  simpa only [add_comm d z,add_comm d w] using shift_reach d (hc _ hz _ hw)

lemma shift_disjoint (d : Cell) {A B : Shape} (h : Disjoint A B) : Disjoint (shift d A) (shift d B) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact Finset.disjoint_left.mp h ((mem_shift_iff _ _ _).mp hp) ((mem_shift_iff _ _ _).mp hq)

lemma shift_trapped (d : Cell) {A T : Shape} (h : trapped A T) : trapped (shift d A) (shift d T) := by
  intro p hp q neighbor
  have ad : Adj (p-d) (q-d) := by
    rw [adj_iff] at neighbor ⊢
    rwa [show (q-d)-(p-d)=q-p by abel]
  exact (h _ ((mem_shift_iff _ _ _).mp hp) _ ad).imp ((mem_shift_iff _ _ _).mpr) ((mem_shift_iff _ _ _).mpr)

lemma shift_holefree_forward (d : Cell) {A : Shape} (hf : holeFree A=true) : holeFree (shift d A)=true := by
  apply (holeFree_iff _).mpr
  intro T hd ht
  have disj := shift_disjoint (-d) hd
  have safe := shift_trapped (-d) ht
  rw [shift_inv] at disj safe
  have empty := (holeFree_iff _).mp hf _ disj safe
  apply Finset.card_eq_zero.mp
  rw [← shift_card (-d) T,empty,card_empty]

lemma shift_holeFree (d : Cell) (A : Shape) : holeFree (shift d A)=holeFree A := by
  have back : holeFree (shift d A)=true → holeFree A=true := by
    intro h; simpa only [shift_inv] using shift_holefree_forward (-d) h
  cases h : holeFree A <;> cases g : holeFree (shift d A) <;> simp_all [shift_holefree_forward d]

lemma anchors_shift (d : Cell) (P A : Shape) : anchors P (shift d A) = shift d (anchors P A) := by
  ext q
  obtain ⟨p,rfl⟩ : ∃ p, q=d+p := ⟨-d+q,by abel⟩
  simp only [anchors,mem_filter,mem_shift_add,← shift_comp,shift_subset]

lemma lex_translate (d p q : Cell) : toLex (d+p) ≤ toLex (d+q) ↔ toLex p ≤ toLex q := by
  simp [Prod.Lex.toLex_le_toLex]

noncomputable def baseCell (A : Shape) : Cell :=
  if hn : A.Nonempty then (A.exists_min_image toLex hn).choose else 0

lemma base_spec {A : Shape} (h : A.Nonempty) : baseCell A ∈ A ∧ ∀ p∈A, toLex (baseCell A) ≤ toLex p := by
  simpa only [baseCell,dif_pos h] using (A.exists_min_image toLex h).choose_spec

lemma eq_base {A : Shape} (p : Cell) (hp : p∈A) (hm : ∀ z∈A, toLex p ≤ toLex z) : baseCell A=p :=
  toLex.injective (le_antisymm ((base_spec ⟨p,hp⟩).2 _ hp) (hm _ (base_spec ⟨p,hp⟩).1))

lemma base_shift (d : Cell) {A : Shape} (h : A.Nonempty) : baseCell (shift d A)=d+baseCell A := by
  apply eq_base _ ((mem_shift_add _ _ _).mpr (base_spec h).1)
  rintro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  simpa only [add_comm d w] using (lex_translate d _ _).mpr ((base_spec h).2 _ hw)

lemma base_canonical {A : Shape} (hc : Canonical A) : baseCell A=0 := eq_base _ hc.1 hc.2

noncomputable def normalized (A : Shape) : Shape := shift (-baseCell A) A

lemma canonical_normalized {A : Shape} (h : A.Nonempty) : Canonical (normalized A) := by
  have e : baseCell (normalized A) = 0 := (base_shift _ h).trans (neg_add_cancel _)
  have pos : (normalized A).Nonempty := by
    obtain ⟨p,hp⟩ := h
    exact ⟨_,(mem_shift_add _ _ _).mpr hp⟩
  have s := base_spec pos
  rw [e] at s
  exact s

lemma zero_anchor {A : Shape} : (0:Cell) ∈ anchors square A ↔ square⊆A := by
  simp only [anchors,mem_filter,shift_zero]
  exact ⟨And.right,fun h => ⟨h zero_in_square,h⟩⟩

/-! ## Bijection from marked canonical shapes to shapes grown from a square -/

lemma fixed_iff (k : ℕ) (A : Shape) :
    A∈fixed k ↔ Canonical A ∧ A.card=k+1 ∧ Connected A := by
  rw [fixed,mem_filter,rooted_iff]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩

lemma seeded_iff (k : ℕ) (B : Shape) :
    B∈grow k square ↔ square⊆B ∧ B.card=k+4 ∧ Connected B := by
  simpa only [square_card,Nat.add_comm 4 k] using connected_grow_iff k (A:=B) ⟨0,zero_in_square⟩ square_conn

lemma translated_anchor {p : Cell} {A : Shape} (hp : p∈anchors square A) : square⊆shift (-p) A := by
  apply zero_anchor.mp
  rw [anchors_shift]
  simpa only [neg_add_cancel] using (mem_shift_add (-p) p _).mpr hp

lemma normalized_anchor {B : Shape} (h : square⊆B) : -baseCell B ∈ anchors square (normalized B) := by
  unfold normalized
  rw [anchors_shift]
  simpa only [add_zero] using (mem_shift_add (-baseCell B) 0 _).mpr (zero_anchor.mpr h)

lemma marked_count (k : ℕ) (G : Shape → Prop) [DecidablePred G]
    (stable : ∀ d A, G (shift d A) ↔ G A) :
    (∑ A ∈ (fixed (k+3)).filter G, (anchors square A).card) = ((grow k square).filter G).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_bij' (fun z _ => shift (-z.2) z.1) (fun B _ => ⟨normalized B,-baseCell B⟩)
  case hi =>
    rintro ⟨A,p⟩ hp
    obtain ⟨hA,ap⟩ := mem_sigma.mp hp
    obtain ⟨fixedA,ga⟩ := mem_filter.mp hA
    obtain ⟨_,card,conn⟩ := (fixed_iff _ _).mp fixedA
    exact mem_filter.mpr ⟨(seeded_iff _ _).mpr ⟨translated_anchor ap,by rw [shift_card,card],shift_conn _ conn⟩,(stable _ _).mpr ga⟩
  case hj =>
    intro B hb
    obtain ⟨seed,gb⟩ := mem_filter.mp hb
    obtain ⟨sub,card,conn⟩ := (seeded_iff _ _).mp seed
    have ne : B.Nonempty := ⟨0,sub zero_in_square⟩
    change (⟨normalized B,-baseCell B⟩ : Σ _ : Shape, Cell) ∈ _
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨(fixed_iff (k+3) (normalized B)).mpr ⟨canonical_normalized ne,?_,shift_conn _ conn⟩,(stable _ _).mpr gb⟩,normalized_anchor sub⟩
    change (shift _ B).card=_
    rw [shift_card,card]
  case left_inv =>
    rintro ⟨A,p⟩ h
    have fixedA := (mem_filter.mp (mem_sigma.mp h).1).1
    have canon := ((fixed_iff _ _).mp fixedA).1
    have ne : A.Nonempty := ⟨0,canon.1⟩
    have e : baseCell (shift (-p) A) = -p := by rw [base_shift _ ne,base_canonical canon,add_zero]
    simp only [normalized,e,neg_neg,shift_comp,add_neg_cancel,shift_zero]
  case right_inv =>
    intro B _
    simp only [normalized,neg_neg,shift_comp,add_neg_cancel,shift_zero]

lemma mark_mean (k : ℕ) (b : Bool) :
    mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ) := by
  let G := fun A => (!b || holeFree A) = true
  have eq := marked_count k G (by intro d A; simp only [G,shift_holeFree])
  unfold mean
  congr 1
  exact_mod_cast eq

lemma mark_frequency (k t : ℕ) (b : Bool) :
    frequency (k+3) t b*t = ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card := by
  let G := fun A => (anchors square A).card=t ∧ (!b || holeFree A)=true
  have eq := marked_count k G (by intro d A; simp only [G,shift_holeFree,anchors_shift,shift_card])
  calc
    _ = ∑ _ ∈ (fixed (k+3)).filter G, t := by simp [frequency,G]
    _ = ∑ A ∈ (fixed (k+3)).filter G, (anchors square A).card := by
      apply sum_congr rfl
      intro A ha
      exact (mem_filter.mp ha).2.1.symm
    _ = _ := eq.trans (by simp [squareSeed,filter_filter,G,and_comm])

lemma mark_small (k : ℕ) (b : Bool) (hk : k<3) : mean k b=0 := by
  have noSquare (A : Shape) (hA : A∈sample k b) : anchors square A=∅ := by
    have sizeA := ((fixed_iff _ _).mp (mem_filter.mp hA).1).2.1
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have le := Finset.card_le_card (mem_filter.mp hp).2
    rw [shift_card,square_card,sizeA] at le
    omega
  unfold mean
  simp [Finset.sum_eq_zero (fun A ha => by simp [noSquare A ha] : ∀ A∈sample k b, ((anchors square A).card:ℚ)=0)]

/-! ## Lower bounds on the area covered by a set of square anchors -/

def expand (d : Cell) (S : Shape) := S ∪ shift d S

lemma mem_expand_right (d : Cell) {p : Cell} {S : Shape} (hp : p∈S) : p+d ∈ expand d S :=
  mem_union_right _ (mem_image_of_mem (fun p => p+d) hp)

lemma expand_card (d : Cell) (u v : Cell → ℤ) (up : ∀ p, u (p+d) = u p+1) (fixed : ∀ p, v (p+d)=v p)
    (S : Shape) : S.card + (S.image v).card ≤ (expand d S).card := by
  classical
  let R := S.image v
  let H := expand d S
  have mapsS : Set.MapsTo v (↑S) (↑R) := fun _ hp => mem_image_of_mem v hp
  have mapsH : Set.MapsTo v (↑H) (↑R) := by
    intro p hp
    rcases mem_union.mp hp with old|new
    · exact mapsS old
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp new
      rw [fixed]; exact mapsS hw
  have one (y : ℤ) (hy : y∈R) :
      ((S.filter (fun p => v p=y)).card)+1 ≤ (H.filter (fun p => v p=y)).card := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    let T := S.filter (fun p => v p=v z)
    obtain ⟨p,hp,maxP⟩ := T.exists_max_image u ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
    have inS := (mem_filter.mp hp).1
    have same := (mem_filter.mp hp).2
    have new : p+d ∉T := by intro h; have b := maxP _ h; rw [up] at b; omega
    have grow : insert (p+d) T ⊆ H.filter (fun p => v p=v z) := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact mem_filter.mpr ⟨mem_expand_right _ inS,(fixed p).trans same⟩
      · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    simpa only [card_insert_of_notMem new] using Finset.card_le_card grow
  change S.card+R.card ≤ H.card
  rw [Finset.card_eq_sum_card_fiberwise mapsS,Finset.card_eq_sum_card_fiberwise mapsH]
  calc
    _ = ∑ y∈R, ((S.filter (fun p => v p=y)).card+1) := by simp [sum_add_distrib]
    _ ≤ _ := sum_le_sum one

lemma expand_image (d : Cell) (u : Cell → ℤ) (up : ∀ p, u (p+d)=u p+1) (S : Shape) (hne : S.Nonempty) :
    (S.image u).card+1 ≤ ((expand d S).image u).card := by
  classical
  obtain ⟨p,hp,big⟩ := S.exists_max_image u hne
  have fresh : u (p+d) ∉ S.image u := by
    rintro h
    obtain ⟨w,hw,e⟩ := mem_image.mp h
    have b := big w hw
    rw [e,up] at b
    omega
  have sub : insert (u (p+d)) (S.image u) ⊆ (expand d S).image u := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact mem_image_of_mem _ (mem_expand_right _ hp)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
      exact mem_image_of_mem _ (mem_union_left _ hw)
  simpa only [card_insert_of_notMem fresh] using Finset.card_le_card sub

lemma anchor_point {A : Shape} {p z : Cell} (hp : p∈anchors square A) (hz : z∈square) : p+z ∈A :=
  (mem_filter.mp hp).2 ((mem_shift_add _ _ _).mpr hz)

lemma expanded_anchors (A : Shape) : expand (0,1) (expand (1,0) (anchors square A)) ⊆ A := by
  intro q hq
  rcases mem_union.mp hq with old|new
  · rcases mem_union.mp old with basic|right
    · exact (mem_filter.mp basic).1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp right
      exact anchor_point hp (by decide)
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp new
    rcases mem_union.mp hw with basic|right
    · exact anchor_point basic (by decide)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp right
      change p+(1,0)+(0,1) ∈A
      rw [add_assoc]
      exact anchor_point hp (by decide)

lemma area_bound (A : Shape) (ne : (anchors square A).Nonempty) :
    (anchors square A).card + ((anchors square A).image Prod.fst).card +
      ((anchors square A).image Prod.snd).card + 1 ≤ A.card := by
  let S := anchors square A
  let H := expand (1,0) S
  have a := expand_card (1,0) Prod.fst Prod.snd (fun _ => rfl) (fun _ => by simp) S
  have b := expand_card (0,1) Prod.snd Prod.fst (fun _ => rfl) (fun _ => by simp) H
  have c := expand_image (1,0) Prod.fst (fun _ => rfl) S ne
  have h := Finset.card_le_card (expanded_anchors A)
  change (expand (0,1) H).card ≤ A.card at h
  change S.card + (S.image Prod.fst).card + (S.image Prod.snd).card + 1 ≤ A.card
  change S.card+(S.image Prod.snd).card ≤ H.card at a
  change (S.image Prod.fst).card+1 ≤ (H.image Prod.fst).card at c
  omega

lemma projection_box (S : Shape) : S.card ≤ (S.image Prod.fst).card*(S.image Prod.snd).card := by
  rw [← card_product]
  exact Finset.card_le_card (fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩)

lemma shape_upper {k : ℕ} {A : Shape} (h : A.card=k+1) :
    (anchors square A).card < k+1 ∧ 4*(k+1) ≤ (k+2-(anchors square A).card)^2 := by
  let S := anchors square A
  let t := S.card
  let w := (S.image Prod.fst).card
  let v := (S.image Prod.snd).card
  change t<k+1 ∧ 4*(k+1) ≤ (k+2-t)^2
  by_cases ne : S.Nonempty
  · have size : t+w+v+1 ≤ k+1 := (area_bound A ne).trans_eq h
    have box : t ≤ w*v := projection_box S
    have delta : t+(k-t)=k := Nat.add_sub_of_le (by omega)
    have large : w+v ≤ k-t := by omega
    have am : 4*(w*v) ≤ (w+v)^2 := by
      have amInt : 4*((w:ℤ)*v) ≤ ((w:ℤ)+v)^2 := by nlinarith [sq_nonneg ((w:ℤ)-v)]
      exact_mod_cast amInt
    have square : 4*t ≤ (k-t)^2 := (Nat.mul_le_mul_left 4 box).trans (am.trans (Nat.pow_le_pow_left large 2))
    have diff : k+2-t=(k-t)+2 := by omega
    rw [diff]
    exact ⟨by omega,by nlinarith⟩
  · have z : t=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ne)
    simp only [z,Nat.sub_zero]
    constructor <;> nlinarith

/-! ## Hole-free Ferrers diagrams realizing the possible frequencies -/

def cell (x y : ℕ) : Cell := ((x:ℤ),(y:ℤ))
def bottom (w : ℕ) : Shape := (range (w+1)).image (fun j => cell j 0)
def leftArm (h : ℕ) : Shape := (range h).image (fun j => cell 0 (j+1))
def innerPoint (w i : ℕ) : Cell := cell (i%w+1) (i/w+1)
def innerCells (w t : ℕ) : Shape := (range t).image (innerPoint w)
def diagram (w h t : ℕ) := (bottom w ∪ leftArm h) ∪ innerCells w t

lemma cell_inj {x y a b : ℕ} : cell x y=cell a b ↔ x=a ∧ y=b := by simp [cell,Prod.mk.injEq]

lemma bottom_inj : Function.Injective (fun j => cell j 0) := fun _ _ e => (cell_inj.mp e).1
lemma left_inj : Function.Injective (fun j => cell 0 (j+1)) := by intro i j e; have := (cell_inj.mp e).2; omega

lemma inner_inj (w : ℕ) : Function.Injective (innerPoint w) := by
  intro i j eq
  obtain ⟨a,b⟩ := cell_inj.mp eq
  have md : i%w=j%w := by omega
  have dv : i/w=j/w := by omega
  calc
    i = i%w+w*(i/w) := (Nat.mod_add_div _ _).symm
    _ = j := by rw [md,dv,Nat.mod_add_div]

lemma in_bottom (w x y : ℕ) : cell x y ∈ bottom w ↔ x≤w ∧ y=0 := by
  simp only [bottom,mem_image,mem_range,cell_inj]
  constructor
  · rintro ⟨j,hj,a,b⟩; omega
  · rintro ⟨hx,rfl⟩; exact ⟨x,by omega,rfl,rfl⟩

lemma in_left (h x y : ℕ) : cell x y ∈ leftArm h ↔ x=0 ∧ 0<y ∧ y≤h := by
  simp only [leftArm,mem_image,mem_range,cell_inj]
  constructor
  · rintro ⟨j,hj,a,b⟩; omega
  · rintro ⟨rfl,hy,le⟩; exact ⟨y-1,by omega,rfl,by omega⟩

lemma in_inner (w h t x y : ℕ) (cap : t≤w*h) :
    cell x y ∈ innerCells w t ↔ 0<x ∧ 0<y ∧ x≤w ∧ y≤h ∧ ((y-1)*w+(x-1)<t) := by
  constructor
  · intro hp
    obtain ⟨i,hi,e⟩ := mem_image.mp hp
    rw [mem_range] at hi
    have ww : 0<w := by
      by_contra! hz
      have eq : w=0 := by omega
      rw [eq,zero_mul] at cap
      omega
    have md := Nat.mod_lt i ww
    have dv : i/w<h := (Nat.div_lt_iff_lt_mul ww).mpr (by simpa only [mul_comm h w] using hi.trans_le cap)
    obtain ⟨ax,ay⟩ := cell_inj.mp e
    have decomp : i/w*w+i%w=i := by rw [mul_comm,add_comm,Nat.mod_add_div]
    change i%w+1=x at ax
    change i/w+1=y at ay
    subst x; subst y
    refine ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,md,dv,?_⟩
    simpa only [Nat.add_sub_cancel,decomp] using hi
  · rintro ⟨xp,yp,xw,yh,index⟩
    have ww : 0<w := by omega
    have xx : x-1<w := by omega
    refine mem_image.mpr ⟨(x-1)+w*(y-1),mem_range.mpr (by simpa only [mul_comm w (y-1),add_comm (x-1)] using index),?_⟩
    apply cell_inj.mpr
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xx,Nat.add_mul_div_left _ _ ww,Nat.div_eq_of_lt xx,zero_add]
    omega

lemma diagram_mem (w h t x y : ℕ) (cap : t≤w*h) :
    cell x y ∈ diagram w h t ↔ x≤w ∧ y≤h ∧ (x=0 ∨ y=0 ∨ (y-1)*w+(x-1)<t) := by
  simp only [diagram,mem_union,in_bottom,in_left,in_inner _ h _ _ _ cap]
  omega

lemma diagram_is_nat {p : Cell} {w h t : ℕ} (hp : p∈diagram w h t) : ∃ x y : ℕ, p=cell x y := by
  rcases mem_union.mp hp with side|inside
  · rcases mem_union.mp side with b|l
    · obtain ⟨i,_,rfl⟩ := mem_image.mp b; exact ⟨_,_,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp l; exact ⟨_,_,rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp inside; exact ⟨_,_,rfl⟩

lemma lower {w h t x y a b : ℕ} (cap : t≤w*h) (hp : cell x y ∈diagram w h t) (ax : a≤x) (byy : b≤y) :
    cell a b ∈diagram w h t := by
  obtain ⟨xw,yh,allow⟩ := (diagram_mem _ _ _ _ _ cap).mp hp
  apply (diagram_mem _ _ _ _ _ cap).mpr
  refine ⟨ax.trans xw,byy.trans yh,?_⟩
  rcases allow with zero|zero|index
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right w (Nat.sub_le_sub_right byy 1)) (Nat.sub_le_sub_right ax 1)) index))

lemma diagram_card (w h t : ℕ) : (diagram w h t).card=w+h+t+1 := by
  have disj : Disjoint (bottom w) (leftArm h) := by
    apply Finset.disjoint_left.mpr
    intro p hb hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    have := (in_left h i 0).mp hl
    omega
  have disj2 : Disjoint (bottom w ∪ leftArm h) (innerCells w t) := by
    apply Finset.disjoint_left.mpr
    intro p hs inside
    obtain ⟨i,_,rfl⟩ := mem_image.mp inside
    rcases mem_union.mp hs with b|l
    · exact Nat.succ_ne_zero _ ((in_bottom w _ _).mp b).2
    · exact Nat.succ_ne_zero _ ((in_left h _ _).mp l).1
  rw [diagram,card_union_of_disjoint disj2,card_union_of_disjoint disj]
  simp only [bottom,leftArm,innerCells,
    Finset.card_image_of_injective _ bottom_inj,Finset.card_image_of_injective _ left_inj,
    Finset.card_image_of_injective _ (inner_inj _),card_range]
  omega

lemma cell_right (x y : ℕ) : Adj (cell x y) (cell (x+1) y) := by
  rw [adj_iff]
  have eq : cell (x+1) y-cell x y=(1,0) := by ext <;> simp [cell]
  rw [eq]; decide

lemma cell_up (x y : ℕ) : Adj (cell x y) (cell x (y+1)) := by
  rw [adj_iff]
  have eq : cell x (y+1)-cell x y=(0,1) := by ext <;> simp [cell]
  rw [eq]; decide

lemma diagram_reach {w h t : ℕ} (cap : t≤w*h) (x y : ℕ) (hp : cell x y∈diagram w h t) :
    reach (diagram w h t) 0 (cell x y) := by
  induction x generalizing y with
  | zero =>
    induction y with
    | zero => exact .refl
    | succ y ih =>
      have prev := lower cap hp (le_refl 0) (Nat.le_succ y)
      exact (ih prev).tail ⟨prev,hp,cell_up _ _⟩
  | succ x ih =>
    have prev := lower cap hp (Nat.le_succ x) (le_refl y)
    exact (ih y prev).tail ⟨prev,hp,cell_right _ _⟩

lemma diagram_connected (w h t : ℕ) (cap : t≤w*h) : Connected (diagram w h t) := by
  intro p hp q hq
  obtain ⟨a,b,rfl⟩ := diagram_is_nat hp
  obtain ⟨x,y,rfl⟩ := diagram_is_nat hq
  exact (reach_symm (diagram_reach cap a b hp)).trans (diagram_reach cap x y hq)

lemma diagram_canonical (w h t : ℕ) (cap : t≤w*h) : Canonical (diagram w h t) := by
  constructor
  · exact (diagram_mem w h t 0 0 cap).mpr ⟨Nat.zero_le _,Nat.zero_le _,Or.inl rfl⟩
  · intro p hp
    obtain ⟨a,b,rfl⟩ := diagram_is_nat hp
    change toLex (0:Cell) ≤ toLex (cell a b)
    rw [Prod.Lex.toLex_le_toLex]
    change (0:ℤ)<a ∨ (0:ℤ)=a ∧ (0:ℤ)≤b
    omega

lemma horizontal_steps (p : Cell) : Adj p (p+(1,0)) ∧ Adj p (p+(-1,0)) := by
  constructor <;> rw [adj_iff,add_sub_cancel_left] <;> decide

lemma diagram_holeFree (w h t : ℕ) (cap : t≤w*h) : holeFree (diagram w h t)=true := by
  apply (holeFree_iff _).mpr
  intro T hd safe
  by_contra ne
  obtain ⟨l,hl,small⟩ := T.exists_min_image Prod.fst (Finset.nonempty_iff_ne_empty.mpr ne)
  obtain ⟨r,hr,big⟩ := T.exists_max_image Prod.fst (Finset.nonempty_iff_ne_empty.mpr ne)
  have outsideL : l+(-1,0)∉T := by
    intro bad
    have e := small _ bad
    change l.1 ≤ l.1 + (-1) at e
    omega
  have outsideR : r+(1,0)∉T := by
    intro bad
    have e := big _ bad
    change r.1+1 ≤ r.1 at e
    omega
  have leftD := (safe _ hl _ (horizontal_steps l).2).resolve_left outsideL
  have rightD := (safe _ hr _ (horizontal_steps r).1).resolve_left outsideR
  obtain ⟨a,b,el⟩ := diagram_is_nat leftD
  obtain ⟨c,d,er⟩ := diagram_is_nat rightD
  have lx : l.1-1=(a:ℤ) := congrArg Prod.fst el
  have rx : r.1+1=(c:ℤ) := congrArg Prod.fst er
  have ry : r.2=(d:ℤ) := by simpa [cell] using congrArg Prod.snd er
  have order := small r hr
  have rc : r=cell (c-1) d := by ext <;> simp [cell] <;> omega
  rw [er] at rightD
  exact Finset.disjoint_left.mp hd hr (rc ▸ lower cap rightD (Nat.sub_le c 1) (le_refl d))

lemma inner_card (w t : ℕ) : (innerCells w t).card=t := by rw [innerCells,card_image_of_injective _ (inner_inj _),card_range]

lemma diagram_anchors (w h t : ℕ) (cap : t≤w*h) : (anchors square (diagram w h t)).card=t := by
  apply Eq.trans ?_ (inner_card w t)
  apply Finset.card_bij' (fun p _ => p+(1,1)) (fun z _ => z-(1,1))
  case left_inv => intro p _; exact add_sub_cancel_right _ _
  case right_inv => intro p _; exact sub_add_cancel _ _
  case hi =>
    intro p hp
    have top := anchor_point hp (show (1,1)∈square by decide)
    obtain ⟨a,b,ep⟩ := diagram_is_nat (mem_filter.mp hp).1
    subst p
    rcases mem_union.mp top with side|inner
    · have eq : cell a b + (1,1) = cell (a+1) (b+1) := by ext <;> simp [cell]
      rw [eq] at side
      rcases mem_union.mp side with bottom|left
      · exact False.elim (Nat.succ_ne_zero _ ((in_bottom _ _ _).mp bottom).2)
      · exact False.elim (Nat.succ_ne_zero _ ((in_left _ _ _).mp left).1)
    · exact inner
  case hj =>
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    let a:=i%w
    let b:=i/w
    have top : cell (a+1) (b+1) ∈diagram w h t := mem_union_right _ (mem_image_of_mem (innerPoint w) hi)
    have eq : innerPoint w i - (1,1)=cell a b := by ext <;> simp [innerPoint,cell,a,b]
    rw [eq]
    have center := lower cap top (Nat.le_succ a) (Nat.le_succ b)
    refine mem_filter.mpr ⟨center,?_⟩
    intro q hq
    obtain ⟨offset,ho,rfl⟩ := mem_image.mp hq
    simp only [square,mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl|rfl
    · convert top using 1
      ext <;> simp [cell,add_comm]
    · convert lower cap top (le_refl (a+1)) (Nat.le_succ b) using 1
      ext <;> simp [cell,add_comm]
    · convert lower cap top (Nat.le_succ a) (le_refl (b+1)) using 1
      ext <;> simp [cell,add_comm]
    · simpa [cell] using center

/-! ## Balanced side lengths and the full distribution theorem -/

lemma balanced_dimensions (k t : ℕ) (ht : t<k+1) (area : 4*(k+1)≤(k+2-t)^2) :
    ∃ w h : ℕ, w+h+t=k ∧ t≤w*h := by
  let s := k-t
  let w := s/2
  have total : t+s=k := Nat.add_sub_of_le (by omega)
  have sub : k+2-t=s+2 := by dsimp [s]; omega
  rw [sub] at area
  have bound : 4*t ≤ s*s := by nlinarith
  have half : s=2*w ∨ s=2*w+1 := by dsimp [w]; omega
  rcases half with even|odd
  · refine ⟨w,w,by omega,?_⟩
    rw [even] at bound; nlinarith
  · refine ⟨w,w+1,by omega,?_⟩
    rw [odd] at bound; nlinarith

lemma frequency_support (k t : ℕ) (b : Bool) :
    0<frequency k t b ↔ t<k+1 ∧ 4*(k+1)≤(k+2-t)^2 := by
  unfold frequency
  rw [Finset.card_pos]
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨fixedA,eq,_⟩ := mem_filter.mp hA
    rw [← eq]
    exact shape_upper ((fixed_iff _ _).mp fixedA).2.1
  · rintro ⟨ht,area⟩
    obtain ⟨w,h,count,cap⟩ := balanced_dimensions k t ht area
    refine ⟨diagram w h t,mem_filter.mpr ⟨(fixed_iff _ _).mpr ⟨diagram_canonical _ _ _ cap,?_,diagram_connected _ _ _ cap⟩,diagram_anchors _ _ _ cap,?_⟩⟩
    · rw [diagram_card,count]
    · simp [diagram_holeFree _ _ _ cap]

theorem square_polyomino_distribution :
    (∀ k b, k < 3 → mean k b = 0) ∧
    (∀ k b, mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ)) ∧
    (∀ k t b, frequency (k+3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card) ∧
    (∀ k t b, 0 < frequency k t b ↔ t < k+1 ∧ 4*(k+1) ≤ (k+2-t)^2) := by
  exact ⟨mark_small,mark_mean,mark_frequency,frequency_support⟩

end OMA.P_mo_244593

theorem OMA.solution : type_of% @OMA.S_mo_244593.main :=
  OMA.P_mo_244593.square_polyomino_distribution

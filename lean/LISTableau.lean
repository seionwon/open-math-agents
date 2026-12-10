import RobinsonSchenstedGreene
import OMAReductions.R_mo_510614_R1_H2_R1

/-! Count two-letter LIS extensions using the Robinson–Schensted bijection.
The imported combinatorial library is Arthur Collé's RobinsonSchenstedGreene
module, published at mathematics.distributed.systems. -/

namespace OMA.LISTableaux
open CombinatorialHopfRSK OMA.S_mo_510614
open scoped BigOperators

private abbrev flipVal {n} (π : Equiv.Perm (Fin n)) (i : Fin n) := (π i).rev.val

private lemma flip_inj {n} (π : Equiv.Perm (Fin n)) : Function.Injective (flipVal π) := by
  intro i j h
  exact π.injective (Fin.rev_involutive.injective (Fin.ext h))

private lemma chain_iff {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· > ·)) :
    (l.map (flipVal π)).Pairwise (· < ·) ↔ IsInc π l.toFinset := by
  rw [List.pairwise_map]
  constructor
  · intro h i hi j hj hij
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hj)
    have hba : b<a := by
      rcases lt_trichotomy a b with hab|hab|hab
      · exact (lt_asymm hij ((List.pairwise_iff_get.mp hl) a b hab)).elim
      · cases hab
        exact (lt_irrefl _ hij).elim
      · exact hab
    exact Fin.rev_lt_rev.mp (List.pairwise_iff_get.mp h b a hba)
  · intro h
    apply hl.imp_of_mem
    intro a b ha hb hba
    exact Fin.rev_lt_rev.mpr (h b (List.mem_toFinset.mpr hb) a (List.mem_toFinset.mpr ha) hba)

private noncomputable def score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n)) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin n), IsInc π T ∧ (∀ i ∈ T, i ∈ l) ∧ T.card=k}

private def row (w : List ℕ) : ℕ := ((rsP w).headD []).length

private lemma row_score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· > ·)) : row (l.map (flipVal π)) = score π l := by
  classical
  have hn : l.Nodup := hl.imp (fun (_ : _ > _) => ne_of_gt ‹_›)
  obtain ⟨⟨s,hs,hinc,hlen⟩,hmax⟩ := schensted_lis_nodup _ (hn.map (flip_inj π))
  unfold score
  apply le_antisymm
  · apply le_csSup (show BddAbove _ from ⟨n,by rintro _ ⟨T,_,_,rfl⟩;simpa using T.card_le_univ⟩)
    obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨t.toFinset,(chain_iff π t (hl.sublist ht)).mp hinc,
      fun i hi => ht.subset (List.mem_toFinset.mp hi),
      (List.toFinset_card_of_nodup (ht.nodup hn)).trans (by simpa [row] using hlen)⟩
  · apply csSup_le
    · exact ⟨0,∅,by simp [IsInc],by simp,rfl⟩
    rintro _ ⟨T,hT,hsub,rfl⟩
    let t := l.filter (fun i => decide (i ∈ T))
    have ht : t.Sublist l := List.filter_sublist
    have he : t.toFinset=T := by
      ext i
      simp only [t,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun hi => ⟨hsub i hi,hi⟩⟩
    have hv := hmax _ (ht.map (flipVal π)) ((chain_iff π t (hl.sublist ht)).mpr (he.symm ▸ hT))
    simpa only [row, List.length_map,← List.toFinset_card_of_nodup (ht.nodup hn),he] using hv

private def allPos (n : ℕ) := (List.finRange (n+2)).reverse

private def tailPos (n : ℕ) := ((List.finRange n).map (fun i => i.succ.succ)).reverse

private lemma all_eq (n : ℕ) :
    allPos n = tailPos n ++ [(0 : Fin (n+1)).succ,0] := by
  unfold allPos tailPos
  rw [@List.finRange_succ (n+1), @List.finRange_succ n]
  simp [List.map_map,Function.comp_def]

private lemma mem_tail {n} (i : Fin (n+2)) : i ∈ tailPos n ↔ 2 ≤ i.val := by
  induction i using Fin.cases with
  | zero => simp [tailPos]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [tailPos,List.mem_reverse,List.mem_map,List.mem_finRange,true_and,
        Fin.val_succ,Fin.val_zero,Nat.zero_add,Nat.reduceLeDiff,iff_false,not_exists]
      intro x he
      have hv := congrArg Fin.val he
      simp at hv
    | succ j => simp [tailPos]

private lemma all_desc (n : ℕ) : (allPos n).Pairwise (· > ·) :=
  List.pairwise_reverse.mpr (List.pairwise_lt_finRange _)

private lemma tail_desc (n : ℕ) : (tailPos n).Pairwise (· > ·) := by
  apply List.Pairwise.sublist (l₂ := allPos n) _ (all_desc n)
  rw [all_eq]
  exact List.sublist_append_left _ _

private def word {n} (π : Equiv.Perm (Fin (n+2))) := (allPos n).map (flipVal π)

private def small {n} (π : Equiv.Perm (Fin (n+2))) := (tailPos n).map (flipVal π)

private lemma word_split {n} (π : Equiv.Perm (Fin (n+2))) :
    word π = small π ++ [flipVal π (0 : Fin (n+1)).succ, flipVal π 0] := by
  simp [word,small,all_eq]

private lemma small_length {n} (π : Equiv.Perm (Fin (n+2))) : (small π).length=n := by
  simp [small,tailPos]

private lemma row_full {n} (π : Equiv.Perm (Fin (n+2))) : row (word π) = lis π := by
  rw [word,row_score _ _ (all_desc n)]
  simp [score,allPos,lis]

private noncomputable def afterTwo {n} (π : Equiv.Perm (Fin (n+2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin (n+2)), IsInc π T ∧ (∀ i ∈ T, 2 ≤ i.val) ∧ T.card=k}

private lemma row_small {n} (π : Equiv.Perm (Fin (n+2))) : row (small π) = afterTwo π := by
  rw [small,row_score _ _ (tail_desc n)]
  simp only [score,afterTwo,mem_tail]

private def growParts : List ℕ → List ℕ
  | [] => [2]
  | a::s => (a+2)::s

private def grow {n} (lam : IntPart n) : IntPart (n+2) where
  parts := growParts lam.parts
  pos := by
    intro p hp
    cases h : lam.parts with
    | nil => simp [h,growParts] at hp; omega
    | cons a l =>
      simp only [h,growParts,List.mem_cons] at hp
      rcases hp with rfl|hp
      · omega
      · exact lam.pos _ (h ▸ List.mem_cons_of_mem a hp)
  anti := by
    cases h : lam.parts with
    | nil => simp [growParts]
    | cons a l =>
      have hd := lam.anti
      rw [h,List.pairwise_cons] at hd
      exact List.pairwise_cons.mpr ⟨fun z hz => (hd.1 z hz).trans (Nat.le_add_right _ _),hd.2⟩
  sum_eq := by
    have he := lam.sum_eq
    cases h : lam.parts <;> simp [h,growParts] at he ⊢ <;> omega

private lemma grow_inj {n} : Function.Injective (@grow n) := by
  intro p q he
  apply IntPart.ext
  have he := congrArg IntPart.parts he
  change growParts p.parts=growParts q.parts at he
  cases h : p.parts with
  | nil =>
    cases f : q.parts with
    | nil => rfl
    | cons b t =>
      have hb := q.pos b (f ▸ List.mem_cons_self)
      simp [h,f,growParts] at he
      omega
  | cons a s =>
    cases f : q.parts with
    | nil =>
      have ha := p.pos a (h ▸ List.mem_cons_self)
      simp [h,f,growParts] at he
      omega
    | cons b t => simpa [h,f,growParts] using he

private def extendQ (t : ℕ) (Q : List (List ℕ)) :=
  tabAppendRow 0 (t+1) (tabAppendRow 0 t Q)

private lemma extend_shape (t : ℕ) (Q : List (List ℕ)) :
    (extendQ t Q).map List.length = growParts (Q.map List.length) := by
  cases Q <;> simp [growParts,extendQ,tabAppendRow]

private lemma step_bound (x : ℕ) (P : List (List ℕ)) :
    ((tabInsert x P).1.headD []).length ≤ (P.headD []).length+1 ∧
    (((tabInsert x P).1.headD []).length = (P.headD []).length+1 → (tabInsert x P).2=0) := by
  cases P with
  | nil => simp [tabInsert]
  | cons r rest =>
    rcases he : rowInsert x r with ⟨r',_|y⟩
    · obtain ⟨rfl,_⟩ := rowInsert_none_eq he
      simp [tabInsert,he]
    · have hl := (rowInsert_some_spec he).1
      simp [tabInsert,he,hl]

private lemma row_step (u : List ℕ) (x : ℕ) : row (u++[x]) ≤ row u+1 := by
  simpa only [row,rsP_append_singleton] using (step_bound x (rsP u)).1

private lemma record_step (u : List ℕ) (x : ℕ) (h : row (u++[x])=row u+1) :
    rsQ (u++[x]) = tabAppendRow 0 u.length (rsQ u) := by
  have hz := (step_bound x (rsP u)).2 (by simpa only [row,rsP_append_singleton] using h)
  have he : rsQ (u++[x]) = tabAppendRow (tabInsert x (rsP u)).2 u.length (rsQ u) := by
    simp [rsP,rsQ,rsWord,rsStep_append,rsStep]
  rwa [hz] at he

private lemma record_double (u : List ℕ) (x y : ℕ) (h : row (u++[x,y])=row u+2) :
    rsQ (u++[x,y]) = extendQ u.length (rsQ u) := by
  let v := u++[x]
  have he : u++[x,y]=v++[y] := by simp [v]
  have h1 : row v≤row u+1 := row_step _ _
  have h2 := row_step v y
  rw [he] at h ⊢
  have k1 : row v=row u+1 := by omega
  have k2 : row (v++[y])=row v+1 := by omega
  rw [record_step _ _ k2,show rsQ v=_ from record_step u x k1]
  simp [v,extendQ]

private lemma word_nodup {n} (π : Equiv.Perm (Fin (n+2))) : (word π).Nodup :=
  List.Nodup.map (flip_inj π) (List.nodup_reverse.mpr (List.nodup_finRange _))

private lemma small_nodup {n} (π : Equiv.Perm (Fin (n+2))) : (small π).Nodup := by
  apply List.Sublist.nodup (l₂ := word π) _ (word_nodup π)
  rw [word_split]
  exact List.sublist_append_left _ _

private lemma word_perm {n} (π : Equiv.Perm (Fin (n+2))) : (word π).Perm (List.range (n+2)) := by
  apply (List.perm_ext_iff_of_nodup (word_nodup π) List.nodup_range).mpr
  intro z
  simp only [word,allPos,List.mem_map,List.mem_reverse,List.mem_finRange,true_and,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (π i).rev.isLt
  · intro hz
    let i : Fin (n+2) := ⟨z,hz⟩
    exact ⟨π.symm i.rev,by simp [flipVal,i]⟩

private lemma word_inj {n} : Function.Injective (@word n) := by
  intro π σ he
  apply Equiv.ext
  intro i
  have h : flipVal π i=flipVal σ i := List.map_inj_left.mp he i (by simp [allPos])
  exact Fin.rev_involutive.injective (Fin.ext h)

private def oldTableau {n} (w : List ℕ) (hn : w.length=n) (hw : w.Nodup) :
    Σ lam : IntPart n, SYT lam :=
  let ht := rsWord_invariants w hw
  let Q := rsQ w
  have hst : IsStrictTab Q := ht.2.2.1
  have hperm : Q.flatten.Perm (List.range n) := hn ▸ ht.2.2.2.1
  ⟨⟨Q.map List.length,by
       intro k hk
       obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
       exact List.length_pos_iff.mpr (hst.1 r hr),
     isColChain_lengths_pairwise hst.2.2,by simpa [List.length_flatten] using hperm.length_eq⟩,
   ⟨Q,rfl,hst,hperm⟩⟩

private abbrev Event (n : ℕ) :=
  {π : Equiv.Perm (Fin (n+2)) // afterTwo π+2=lis π}

private abbrev Tableaux (n : ℕ) :=
  Σ lam : IntPart n, SYT lam × SYT (grow lam)

private lemma event_record {n} (x : Event n) :
    rsQ (word x.val) = extendQ n (rsQ (small x.val)) := by
  have he : row (word x.val)=row (small x.val)+2 := by
    rw [row_full,row_small]
    exact x.property.symm
  rw [word_split] at he ⊢
  simpa only [small_length] using record_double _ _ _ he

private def encode {n} (x : Event n) : Tableaux n :=
  let u := small x.val
  let w := word x.val
  let old := oldTableau u (small_length _) (small_nodup _)
  let ht := rsWord_invariants w (word_nodup _)
  have hshape : (rsP w).map List.length=(grow old.1).parts := calc
    _ = (rsQ w).map List.length := ht.2.2.2.2.symm
    _ = (extendQ n (rsQ u)).map List.length := congrArg (List.map List.length) (event_record x)
    _ = growParts ((rsQ u).map List.length) := extend_shape _ _
  ⟨old.1,old.2,⟨rsP w,hshape,ht.1,ht.2.1.trans (word_perm _)⟩⟩

private lemma encode_inj {n} : Function.Injective (@encode n) := by
  intro x y he
  have hq : rsQ (small x.val)=rsQ (small y.val) :=
    congrArg (fun z : Tableaux n => z.2.1.rows) he
  have hp : rsP (word x.val)=rsP (word y.val) :=
    congrArg (fun z : Tableaux n => z.2.2.rows) he
  have heq : rsQ (word x.val)=rsQ (word y.val) := by rw [event_record x,event_record y,hq]
  apply Subtype.ext
  apply word_inj
  have dx := rsDecode_rsWord (word x.val)
  have dy := rsDecode_rsWord (word y.val)
  have hx : (word x.val).length=n+2 := by simp [word,allPos]
  have hy : (word y.val).length=n+2 := by simp [word,allPos]
  rw [hx,hp,heq] at dx
  rw [hy] at dy
  exact dx.symm.trans dy

theorem tableaux_bound : OMA.R_mo_510614_R1_H2_R1.H2 := by
  classical
  intro n
  let G := Finset.univ.filter (fun π : Equiv.Perm (Fin (n+2)) => afterTwo π+2=lis π)
  have he : Fintype.card (Event n)=G.card := Fintype.card_of_subtype G (by intro π; simp [G])
  let f := fun lam : IntPart n => Fintype.card (SYT lam)
  let g := fun lam : IntPart n => Fintype.card (SYT (grow lam))
  have hinj := Fintype.card_le_of_injective (@encode n) encode_inj
  rw [he,Fintype.card_sigma] at hinj
  have hg : G.card≤∑ lam : IntPart n, f lam*g lam := by
    simpa only [f,g,Fintype.card_prod] using hinj
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hs : (∑ lam : IntPart n, g lam^2)≤(n+2).factorial := by
    rw [← frobenius_schur_identity (n+2)]
    let e : IntPart n ↪ IntPart (n+2) := ⟨grow,grow_inj⟩
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f := fun L : IntPart (n+2) => Fintype.card (SYT L)^2) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_map] at sub
    exact sub
  have hf : (∑ lam : IntPart n, f lam^2)=n.factorial := frobenius_schur_identity n
  have hdone : G.card^2≤n.factorial*(n+2).factorial :=
    (Nat.pow_le_pow_left hg 2).trans (cs.trans (by rw [hf]; exact Nat.mul_le_mul_left _ hs))
  apply le_trans _ hdone
  apply Nat.le_of_eq
  congr 3

end OMA.LISTableaux

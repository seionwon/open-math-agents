import Mathlib

/-!
# Exact extremal sizes for bipartite edge connectivity
MathOverflow 254753. Credit: @seionwon. Graphs are simple and undirected.
A bipartite graph is represented by its finite set of left/right pairs.
A two-coloring of its vertices describes an arbitrary cut.
-/
open Finset
namespace BipartiteSizes

abbrev Graph (L R : Type) := Finset (L × R)

def proper {L R : Type} (u : L → Bool) (v : R → Bool) :=
  ¬ ∃ c : Bool, (∀ i,u i=c) ∧ (∀ j,v j=c)

def miss (a b : Bool) : ℕ := if a=b then 0 else 1

def cut {L R : Type} (G : Graph L R) (u : L → Bool) (v : R → Bool) : ℕ :=
  ∑ e ∈ G,miss (u e.1) (v e.2)

def atLeast {L R : Type} (G : Graph L R) (k : ℕ) :=
  ∀ u v, proper u v → k ≤ cut G u v

def exactCut {L R : Type} (G : Graph L R) (k : ℕ) :=
  atLeast G k ∧ ∃ u v, proper u v ∧ cut G u v=k

variable {a : ℕ} [NeZero a]

def ones {I : Type} [Fintype I] (u : I → Bool) : ℕ := ∑ i, (u i).toNat

def shiftCost (u v : ZMod a → Bool) (h : ZMod a) := ∑ i,miss (u i) (v (i+h))

theorem step_constant {T : Type} (v : ZMod a → T) (h : ∀ i,v (i+1)=v i) :
    ∀ i,v i=v 0 := by
  have aux (n : ℕ) : v (n:ZMod a)=v 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,h,ih]
  intro i
  simpa using aux i.val

theorem zero_cost (u v : ZMod a → Bool) (h : ZMod a) :
    shiftCost u v h=0 ↔ ∀ i,u i=v (i+h) := by
  simp [shiftCost,Finset.sum_eq_zero_iff,miss]

theorem cost_parts (u v : ZMod a → Bool) (h : ZMod a) :
    ∃ p q : ℕ, shiftCost u v h=p+q ∧ ones u+q=ones v+p := by
  let pos (i : ZMod a) := (u i && !(v (i+h))).toNat
  let neg (i : ZMod a) := (!(u i) && v (i+h)).toNat
  refine ⟨∑ i,pos i,∑ i,neg i,?_,?_⟩
  · rw [←sum_add_distrib];apply sum_congr rfl
    intro i _
    dsimp [pos,neg,miss];cases u i <;> cases v (i+h) <;> decide
  · have hv : (∑ i : ZMod a, (v (i+h)).toNat)=ones v := Equiv.sum_comp (Equiv.addRight h) (fun j => (v j).toNat)
    unfold ones at hv ⊢
    rw [←hv,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [pos,neg];cases u i <;> cases v (i+h) <;> decide

theorem adjacent_nonzero (u v : ZMod a → Bool) (hp : proper u v) (h : ZMod a) :
    shiftCost u v h ≠ 0 ∨ shiftCost u v (h+1) ≠ 0 := by
  by_contra! hn
  obtain ⟨h₀,h₁⟩ := hn
  rw [zero_cost] at h₀ h₁
  have fixed (z : ZMod a) : v (z+1)=v z := by
    have hA := (h₁ (z-h)).symm.trans (h₀ (z-h))
    convert hA using 2 <;> abel
  apply hp
  exact ⟨v 0,fun i => (h₀ i).trans (step_constant v fixed _),step_constant v fixed⟩

theorem pair_cost (u v : ZMod a → Bool) (hp : proper u v) (h : ZMod a) :
    2 ≤ shiftCost u v h+shiftCost u v (h+1) := by
  obtain ⟨p,q,hc,hb⟩ := cost_parts u v h
  obtain ⟨p',q',hc',hb'⟩ := cost_parts u v (h+1)
  have ha := adjacent_nonzero u v hp h
  omega

theorem triple_cost (ha : 3 ≤ a) (u v : ZMod a → Bool) (hp : proper u v) (h : ZMod a) :
    3 ≤ shiftCost u v h+shiftCost u v (h+1)+shiftCost u v (h+2) := by
  have p₁ := pair_cost u v hp h
  have p₂ := pair_cost u v hp (h+1)
  have hh : h+1+1=h+2 := by ring
  rw [hh] at p₂
  by_cases z₀ : shiftCost u v h=0
  · by_cases z₂ : shiftCost u v (h+2)=0
    · have l₀ := (zero_cost u v h).mp z₀
      have l₂ := (zero_cost u v (h+2)).mp z₂
      have periodic (z : ZMod a) : v (z+2)=v z := by
        have hp' := (l₂ (z-h)).symm.trans (l₀ (z-h))
        convert hp' using 2 <;> abel
      let changes (z : ZMod a) := decide (v z ≠ v (z+1))
      have invariant (z : ZMod a) : changes (z+1)=changes z := by
        dsimp only [changes];rw [show z+1+1=z+2 by ring,periodic]
        cases v (z+1) <;> cases v z <;> decide
      have nz : shiftCost u v (h+1) ≠ 0 := by omega
      change ¬shiftCost u v (h+1)=0 at nz
      rw [zero_cost] at nz
      push Not at nz
      obtain ⟨i,hi⟩ := nz
      have seed : changes (i+h)=true := by
        change decide _=true
        apply decide_eq_true
        simpa [←add_assoc,l₀ i] using hi
      have all' (j : ZMod a) : changes j=true :=
        (step_constant changes invariant j).trans ((step_constant changes invariant (i+h)).symm.trans seed)
      have each (j : ZMod a) : miss (u j) (v (j+(h+1)))=1 := by
        have q : v (j+h) ≠ v ((j+h)+1) := of_decide_eq_true (all' (j+h))
        simp [miss,l₀ j,←add_assoc,q]
      have val : shiftCost u v (h+1)=a := by simp only [shiftCost,each,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one]
      omega
    · omega
  · omega

theorem range_cost (u v : ZMod a → Bool) (hp : proper u v) (k : ℕ) (hk : 2 ≤ k) (hka : k ≤ a) :
    k ≤ ∑ j ∈ range k,shiftCost u v (j:ZMod a) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 3
    · interval_cases k
      · simpa [sum_range_succ] using pair_cost u v hp 0
      · simpa [sum_range_succ] using triple_cost hka u v hp 0
    · obtain ⟨n,rfl⟩ : ∃ n,k=n+2 := ⟨k-2,by omega⟩
      have hn := ih n (by omega) (by omega) (by omega)
      have hp' := pair_cost u v hp (n:ZMod a)
      simp only [sum_range_succ,Nat.cast_succ]
      omega

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def column (G : Graph L R) (r : R) := G.filter (fun e => e.2=r)

theorem cut_mono {G H : Graph L R} (h : G ⊆ H) (u : L → Bool) (v : R → Bool) :
    cut G u v ≤ cut H u v := sum_le_sum_of_subset_of_nonneg h (by intros;omega)

theorem atleast_mono {G H : Graph L R} {k : ℕ} (h : G ⊆ H) (g : atLeast G k) : atLeast H k :=
  fun u v hp => (g u v hp).trans (cut_mono h _ _)

theorem column_cut (G : Graph L R) (r : R) :
    cut G (fun _ => false) (fun j => decide (j=r))=(column G r).card := by
  classical
  simp only [cut,column,Finset.card_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : e.2=r <;> simp [miss,h]

theorem column_proper [Nonempty L] (r : R) : proper (fun _ : L => false) (fun j => decide (j=r)) := by
  rintro ⟨c,hu,hv⟩
  have x := hu (Classical.choice (inferInstance : Nonempty L))
  have y := hv r
  simp [←x] at y

theorem exact_of_column [Nonempty L] {G : Graph L R} {k : ℕ} (hg : atLeast G k)
    (r : R) (hr : (column G r).card=k) : exactCut G k :=
  ⟨hg,_,_,column_proper r,(column_cut G r).trans hr⟩

theorem degree_lower [Nonempty L] {G : Graph L R} {k : ℕ} (h : atLeast G k) :
    Fintype.card R*k ≤ G.card := by
  calc
    _ = ∑ _r : R,k := by simp
    _ ≤ ∑ r : R,(column G r).card := by
      apply sum_le_sum;intro r _
      rw [←column_cut];exact h _ _ (column_proper r)
    _ = _ := by
      have h' := Finset.sum_fiberwise G Prod.snd (fun _ => 1)
      simpa [column] using h'

theorem miss_le (x y : Bool) : miss x y ≤ 1 := by cases x <;> cases y <;> decide

theorem complete_lower [Nonempty R] (hs : Fintype.card L ≤ Fintype.card R) :
    atLeast (univ : Graph L R) (Fintype.card L) := by
  intro u v hp
  rw [cut,Fintype.sum_prod_type]
  by_cases hv : ∃ c : Bool,∀ r,v r=c
  · obtain ⟨c,hv⟩ := hv
    have hx : ∃ l,u l ≠ c := by by_contra! hn;exact hp ⟨c,hn,hv⟩
    obtain ⟨l,hl⟩ := hx
    have full : (∑ r,miss (u l) (v r))=Fintype.card R := by simp [miss,hv,hl]
    rw [←full] at hs
    exact hs.trans (single_le_sum (f := fun i => ∑ r,miss (u i) (v r)) (by intros;omega) (mem_univ l))
  · calc
      _ = ∑ _l : L,1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro l _
        have hx : ∃ r,u l ≠ v r := by by_contra! hn;exact hv ⟨u l,fun r => (hn r).symm⟩
        obtain ⟨r,hr⟩ := hx
        have one : miss (u l) (v r)=1 := by simp [miss,hr]
        rw [←one]
        exact single_le_sum (f := fun j => miss (u l) (v j)) (by intros;omega) (mem_univ r)

theorem edge_upper [Nonempty R] {G : Graph L R} {k : ℕ} (h : exactCut G k)
    (hs : Fintype.card L ≤ Fintype.card R) :
    G.card+Fintype.card L ≤ Fintype.card L*Fintype.card R+k := by
  obtain ⟨_,u,v,hp,hv⟩ := h
  have low := complete_lower hs u v hp
  have add : cut (univ \ G) u v+cut G u v=cut univ u v := sum_sdiff (subset_univ G)
  have rem : cut (univ \ G) u v ≤ (univ \ G).card := by
    calc
      _ ≤ ∑ _e ∈ univ \ G,1 := sum_le_sum (fun e _ => miss_le _ _)
      _ = _ := by simp
  have cards := card_sdiff_add_card_eq_card (subset_univ G)
  simp only [card_univ,Fintype.card_prod] at cards
  omega

def cap (G : Graph L R) (r : R) : Graph L R :=
  univ.filter (fun e => e.2 ≠ r) ∪ column G r

theorem subset_cap (G : Graph L R) (r : R) : G ⊆ cap G r := by
  intro e he;by_cases h : e.2=r <;> simp [cap,column,h,he]

theorem cap_column (G : Graph L R) (r : R) : column (cap G r) r=column G r := by
  ext e;simp [column,cap];tauto

theorem cap_card (G : Graph L R) (r : R) :
    (cap G r).card=Fintype.card L*(Fintype.card R-1)+(column G r).card := by
  classical
  have dis : Disjoint (univ.filter (fun e : L × R => e.2 ≠ r)) (column G r) := by
    rw [Finset.disjoint_left];simp [column];tauto
  rw [cap,card_union_of_disjoint dis]
  have eq : (univ.filter (fun e : L × R => e.2 ≠ r))=univ ×ˢ (univ.erase r) := by ext e;simp
  rw [eq,card_product,Finset.card_erase_of_mem (mem_univ r),card_univ,card_univ]

theorem interpolate [Nonempty L] {G : Graph L R} {k e : ℕ} (hg : atLeast G k)
    (r : R) (hr : (column G r).card=k) (hl : G.card ≤ e)
    (hu : e ≤ Fintype.card L*(Fintype.card R-1)+k) :
    ∃ H : Graph L R, H.card=e ∧ exactCut H k := by
  rw [←hr,←cap_card] at hu
  obtain ⟨H,hgH,hHu,hsize⟩ := exists_subsuperset_card_eq (subset_cap G r) hl hu
  refine ⟨H,hsize,exact_of_column (atleast_mono hgH hg) r ?_⟩
  have low : column G r ⊆ column H r := filter_subset_filter _ hgH
  have high : column H r ⊆ column G r := by
    rw [←cap_column G r]
    exact filter_subset_filter (fun e : L × R => e.2=r) hHu
  rw [Subset.antisymm high low,hr]

abbrev Rights (a t : ℕ) := ZMod a ⊕ Fin t

def neighbor {k t : ℕ} (r : Rights a t) (j : Fin k) : ZMod a :=
  match r with
  | .inl z => z-(j.val:ZMod a)
  | .inr _ => -(j.val:ZMod a)

theorem index_cast_inj {k : ℕ} (hka : k ≤ a) {i j : Fin k}
    (h : (i.val:ZMod a)=(j.val:ZMod a)) : i=j := by
  apply Fin.ext
  have z := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hka),ZMod.val_natCast_of_lt (j.isLt.trans_le hka)] using z

def incident {k t : ℕ} (hka : k ≤ a) : (Rights a t × Fin k) ↪ (ZMod a × Rights a t) where
  toFun p := (neighbor p.1 p.2,p.1)
  inj' := by
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    obtain rfl : r=s := congrArg Prod.snd h
    have e : neighbor r i=neighbor r j := congrArg Prod.fst h
    have eq : i=j := by
      apply index_cast_inj hka
      cases r with
      | inl z => simpa [neighbor] using e
      | inr z => simpa [neighbor] using e
    cases eq;rfl

def cyclicBase (t : ℕ) {k : ℕ} (hka : k ≤ a) : Graph (ZMod a) (Rights a t) :=
  univ.map (incident hka)

theorem cyclic_size (t : ℕ) {k : ℕ} (hka : k ≤ a) :
    (cyclicBase t hka).card=(a+t)*k := by
  simp [cyclicBase,Rights,Fintype.card_prod,Fintype.card_sum,ZMod.card]

theorem cyclic_cut (t : ℕ) {k : ℕ} (hka : k ≤ a)
    (u : ZMod a → Bool) (v : Rights a t → Bool) :
    cut (cyclicBase t hka) u v =
      (∑ j : Fin k,shiftCost u (fun z => v (.inl z)) (j.val:ZMod a))+
      ∑ s : Fin t,∑ j : Fin k,miss (u (-(j.val:ZMod a))) (v (.inr s)) := by
  simp only [cut,cyclicBase,sum_map,incident,Function.Embedding.coeFn_mk,Fintype.sum_prod_type,
    Fintype.sum_sum_type,neighbor]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let h : ZMod a := j.val
  have hsum := Equiv.sum_comp (Equiv.addRight h) (fun z : ZMod a => miss (u (z-h)) (v (.inl z)))
  change (∑ z : ZMod a,miss (u (z-h)) (v (.inl z)))=∑ i,miss (u i) (v (.inl (i+h)))
  change (∑ i,miss (u (i+h-h)) (v (.inl (i+h))))=_ at hsum
  simpa using hsum.symm

theorem cyclic_degree (t : ℕ) {k : ℕ} (hka : k ≤ a) (r : Rights a t) :
    (column (cyclicBase t hka) r).card=k := by
  rw [←column_cut]
  simp only [cut,cyclicBase,sum_map,Fintype.sum_prod_type]
  change (∑ s : Rights a t, ∑ _j : Fin k, miss false (decide (s=r)))=k
  have point (s : Rights a t) :
      (∑ _j : Fin k,miss false (decide (s=r)))=if s=r then k else 0 := by
    by_cases e : s=r <;> simp [e,miss]
  simp only [point,Finset.sum_ite_eq',mem_univ,if_true]

theorem cyclic_connected (t : ℕ) {k : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) :
    atLeast (cyclicBase t hka) k := by
  intro u v hp
  rw [cyclic_cut]
  by_cases core : proper u (fun z => v (.inl z))
  · have h := range_cost _ _ core k hk hka
    rw [←Fin.sum_univ_eq_sum_range] at h
    exact h.trans (Nat.le_add_right _ _)
  · change ¬¬(∃ c, (∀ i,u i=c) ∧ (∀ j,v (.inl j)=c)) at core
    obtain ⟨c,hu,hv⟩ := Classical.not_not.mp core
    have someRight : ∃ s : Fin t,v (.inr s) ≠ c := by
      by_contra! hall
      exact hp ⟨c,hu,fun r => by cases r with | inl z => exact hv z | inr s => exact hall s⟩
    obtain ⟨s,hs⟩ := someRight
    have hit : (∑ j : Fin k,miss (u (-(j.val:ZMod a))) (v (.inr s)))=k := by simp [miss,hu,Ne.symm hs]
    have le := single_le_sum (f := fun e : Fin t => ∑ j : Fin k,miss (u (-(j.val:ZMod a))) (v (.inr e)))
      (by intros;omega) (mem_univ s)
    omega

theorem all_large (t : ℕ) {k e : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) :
    (∃ G : Graph (ZMod a) (Rights a t), G.card=e ∧ exactCut G k) ↔
      (a+t)*k ≤ e ∧ e ≤ a*((a+t)-1)+k := by
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have cl : Fintype.card (ZMod a)=a := ZMod.card _
  have cr : Fintype.card (Rights a t)=a+t := by simp [Rights,Fintype.card_sum]
  constructor
  · rintro ⟨G,rfl,hg⟩
    have lb := degree_lower hg.1
    have ub := edge_upper hg (by rw [cl,cr];omega)
    rw [cr] at lb
    rw [cl,cr] at ub
    have d : a*((a+t)-1)+a=a*(a+t) := by rw [←Nat.mul_succ];congr 1;omega
    omega
  · rintro ⟨hl,hu⟩
    apply interpolate (G := cyclicBase t hka) (cyclic_connected t hk hka) (.inl 0) (cyclic_degree t hka _)
    · rwa [cyclic_size]
    · rwa [cl,cr]

theorem cut_zero {G : Graph L R} {u : L → Bool} {v : R → Bool} :
    cut G u v=0 ↔ ∀ e ∈ G,u e.1=v e.2 := by simp [cut,miss,Finset.sum_eq_zero_iff]

theorem connected_lower {G : Graph L R} (hg : atLeast G 1) (l : L) :
    Fintype.card L+Fintype.card R ≤ G.card+1 := by
  classical
  let code (p : (L → Bool) × (R → Bool)) : Bool × (↥G → Bool) :=
    (p.1 l,fun e => xor (p.1 e.val.1) (p.2 e.val.2))
  have inj : Function.Injective code := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ eq
    have root : u l=u' l := congrArg Prod.fst eq
    have edge (e : ↥G) : xor (u e.val.1) (v e.val.2)=xor (u' e.val.1) (v' e.val.2) :=
      congrFun (congrArg Prod.snd eq) e
    let U i := xor (u i) (u' i)
    let V j := xor (v j) (v' j)
    have z : cut G U V=0 := by
      apply cut_zero.mpr
      intro e he
      have transfer (a b c d : Bool) : xor a c=xor b d → xor a b=xor c d := by
        cases a <;> cases b <;> cases c <;> cases d <;> decide
      exact transfer _ _ _ _ (edge ⟨e,he⟩)
    have nc : ¬proper U V := fun h => by have := hg U V h;omega
    obtain ⟨c,hu,hv⟩ := Classical.not_not.mp nc
    have c0 : c=false := by have e := hu l;simpa [U,root] using e.symm
    apply Prod.ext
    · funext i
      have h := (hu i).trans c0
      simpa [U] using h
    · funext j
      have h := (hv j).trans c0
      simpa [V] using h
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,←pow_add] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [pow_succ,Nat.mul_comm (2^G.card) 2] using h

def doubleStar (l : L) (r : R) : Graph L R := univ.filter (fun e => e.1=l ∨ e.2=r)

theorem star_connected (l : L) (r : R) : atLeast (doubleStar l r) 1 := by
  intro u v hp
  by_contra! hn
  have z := cut_zero.mp (show cut (doubleStar l r) u v=0 by omega)
  have ul (i : L) : u i=v r := z (i,r) (by simp [doubleStar])
  have vr (j : R) : u l=v j := z (l,j) (by simp [doubleStar])
  exact hp ⟨v r,ul,fun j => (vr j).symm.trans (ul l)⟩

theorem star_size (l : L) (r : R) :
    (doubleStar l r).card=Fintype.card L+(Fintype.card R-1) := by
  classical
  let A : Graph L R := Finset.product (univ : Finset L) ({r} : Finset R)
  let B : Graph L R := Finset.product ({l} : Finset L) (univ.erase r)
  have cover : doubleStar l r=A ∪ B := by
    ext ⟨i,j⟩
    by_cases h : j=r
    · subst j;simp [doubleStar,A,B]
    · simp [doubleStar,A,B,h,Ne.symm h,eq_comm]
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ he hb
    have p : j=r := mem_singleton.mp (mem_product.mp he).2
    exact (mem_erase.mp (mem_product.mp hb).2).1 p
  rw [cover,card_union_of_disjoint dis]
  simp [A,B]

theorem star_column (l : L) (r s : R) :
    (column (doubleStar l r) s).card=if s=r then Fintype.card L else 1 := by
  classical
  by_cases h : s=r
  · subst s
    have eq : column (doubleStar l r) r=Finset.product (univ : Finset L) ({r} : Finset R) := by
      ext ⟨i,j⟩
      by_cases he : j=r
      · subst j;simp [doubleStar,column]
      · simp [doubleStar,column,he,Ne.symm he]
    simp [eq]
  · have eq : column (doubleStar l r) s={(l,s)} := by
      ext e;rcases e with ⟨i,j⟩;by_cases he : j=s <;> simp [doubleStar,column,h,he]
    simp [eq,h]

theorem upper_simple [Nonempty R] {G : Graph L R} {k : ℕ} (h : exactCut G k)
    (hs : Fintype.card L ≤ Fintype.card R) :
    G.card ≤ Fintype.card L*(Fintype.card R-1)+k := by
  have bpos : 0 < Fintype.card R := Fintype.card_pos
  have ub := edge_upper h hs
  have d : Fintype.card L*(Fintype.card R-1)+Fintype.card L=Fintype.card L*Fintype.card R := by
    rw [←Nat.mul_succ];congr 1;omega
  omega

theorem all_one [Nonempty L] [Nonempty R] (hs : Fintype.card L ≤ Fintype.card R) (e : ℕ) :
    (∃ G : Graph L R, G.card=e ∧ exactCut G 1) ↔
      Fintype.card L+Fintype.card R-1 ≤ e ∧ e ≤ Fintype.card L*(Fintype.card R-1)+1 := by
  classical
  let l := Classical.choice (inferInstance : Nonempty L)
  let r := Classical.choice (inferInstance : Nonempty R)
  have bp : 0 < Fintype.card R := Fintype.card_pos
  constructor
  · rintro ⟨G,rfl,hG⟩
    have low := connected_lower hG.1 l
    exact ⟨by omega,upper_simple hG hs⟩
  · rintro ⟨hl,hu⟩
    have prot : ∃ s : R,(column (doubleStar l r) s).card=1 := by
      by_cases h : Fintype.card L=1
      · exact ⟨r,by simp [star_column,h]⟩
      · have lp : 0 < Fintype.card L := Fintype.card_pos
        have _ : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨s,hne⟩ := exists_ne r
        exact ⟨s,by simp [star_column,hne]⟩
    obtain ⟨s,h⟩ := prot
    exact interpolate (star_connected l r) s h (by rw [star_size];omega) hu

theorem all_zero [Nonempty L] [Nonempty R] (hs : Fintype.card L ≤ Fintype.card R) (e : ℕ) :
    (∃ G : Graph L R, G.card=e ∧ exactCut G 0) ↔ e ≤ Fintype.card L*(Fintype.card R-1) := by
  constructor
  · rintro ⟨G,rfl,h⟩
    simpa using upper_simple h hs
  · intro hu
    let r := Classical.choice (inferInstance : Nonempty R)
    apply interpolate (G := ∅) (k := 0) (fun _ _ _ => Nat.zero_le _) r (by simp [column])
    · simp
    · simpa using hu

theorem level_bound [Nonempty L] [Nonempty R] {G : Graph L R} {k : ℕ} (hg : atLeast G k) :
    k ≤ Fintype.card L := by
  let r := Classical.choice (inferInstance : Nonempty R)
  have h := hg (fun _ => false) (fun j => decide (j=r)) (column_proper r)
  rw [column_cut] at h
  have sub : column G r ⊆ Finset.product (univ : Finset L) ({r} : Finset R) := by
    rintro ⟨i,j⟩ he
    have eq : j=r := (mem_filter.mp he).2
    simp [eq]
  exact h.trans (by simpa using card_le_card sub)

/-- The complete interval, with right side of size a+t and left side of size a. -/
theorem edge_counts (t k e : ℕ) :
    (∃ G : Graph (ZMod a) (Rights a t),G.card=e ∧ exactCut G k) ↔
      k ≤ a ∧ (if k=0 then 0 else if k=1 then a+(a+t)-1 else (a+t)*k) ≤ e ∧
        e ≤ a*((a+t)-1)+k := by
  have hl : Fintype.card (ZMod a)=a := ZMod.card _
  have hr : Fintype.card (Rights a t)=a+t := by simp [Rights,Fintype.card_sum]
  have hs : Fintype.card (ZMod a) ≤ Fintype.card (Rights a t) := by rw [hl,hr];omega
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  by_cases kz : k=0
  · subst k
    simpa [hl,hr] using all_zero hs e
  by_cases ko : k=1
  · subst k
    simpa [hl,hr,(show 1 ≤ a by omega)] using all_one hs e
  have hk : 2 ≤ k := by omega
  by_cases small : k ≤ a
  · simpa [kz,ko,small] using (all_large (a := a) t (e := e) hk small)
  · constructor
    · rintro ⟨G,_,hG⟩
      have h := level_bound hG.1
      rw [hl] at h;contradiction
    · intro h
      exact (small h.1).elim

def transport {L' R' : Type} (el : L ≃ L') (er : R ≃ R') (G : Graph L R) : Graph L' R' :=
  G.map (el.prodCongr er).toEmbedding

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
theorem transport_cut {L' R' : Type} (el : L ≃ L') (er : R ≃ R') (G : Graph L R)
    (u : L' → Bool) (v : R' → Bool) :
    cut (transport el er G) u v=cut G (u ∘ el) (v ∘ er) := by simp [cut,transport]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
theorem proper_pull {L' R' : Type} (el : L ≃ L') (er : R ≃ R') (u : L' → Bool) (v : R' → Bool) :
    proper (u ∘ el) (v ∘ er) ↔ proper u v := by
  unfold proper
  apply not_congr
  constructor
  · rintro ⟨c,hu,hv⟩
    exact ⟨c,fun i => by obtain ⟨j,rfl⟩ := el.surjective i;exact hu j,
      fun j => by obtain ⟨i,rfl⟩ := er.surjective j;exact hv i⟩
  · rintro ⟨c,hu,hv⟩
    exact ⟨c,fun i => hu _,fun j => hv _⟩

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
theorem transport_exact {L' R' : Type} (el : L ≃ L') (er : R ≃ R') {G : Graph L R} {k : ℕ}
    (h : exactCut G k) : exactCut (transport el er G) k := by
  refine ⟨fun u v hp => ?_,?_⟩
  · rw [transport_cut]
    exact h.1 _ _ ((proper_pull el er u v).mpr hp)
  · obtain ⟨u,v,hp,he⟩ := h.2
    refine ⟨u ∘ el.symm,v ∘ er.symm,(proper_pull el.symm er.symm u v).mpr hp,?_⟩
    simpa [transport_cut,Function.comp_assoc] using he

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
theorem existence_congr {L' R' : Type} (el : L ≃ L') (er : R ≃ R') (k e : ℕ) :
    (∃ G : Graph L R,G.card=e ∧ exactCut G k) ↔
    (∃ G : Graph L' R',G.card=e ∧ exactCut G k) := by
  constructor
  · rintro ⟨G,hp,he⟩
    exact ⟨transport el er G,by simpa [transport] using hp,transport_exact _ _ he⟩
  · rintro ⟨G,hp,he⟩
    exact ⟨transport el.symm er.symm G,by simpa [transport] using hp,transport_exact _ _ he⟩

theorem bipartite_extremal (a b k e : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (∃ G : Graph (Fin a) (Fin b),G.card=e ∧ exactCut G k) ↔
      k ≤ a ∧ (if k=0 then 0 else if k=1 then a+b-1 else b*k) ≤ e ∧ e ≤ a*(b-1)+k := by
  let _ : NeZero a := ⟨ha.ne'⟩
  let el : ZMod a ≃ Fin a := Fintype.equivOfCardEq (by simp)
  let er : Rights a (b-a) ≃ Fin b := Fintype.equivOfCardEq (by simp [Rights,Fintype.card_sum,Nat.add_sub_of_le hab])
  rw [←existence_congr el er k e]
  simpa [Nat.add_sub_of_le hab] using edge_counts (a := a) (b-a) k e

end BipartiteSizes

import Mathlib

/-!
# Tutte polynomials of square grids

Source: https://mathoverflow.net/questions/476344
Credit: @seionwon

The graph has n by n vertices and open boundaries. Its individual edge subsets
define the usual rank-nullity expansion. The proposed independent construction
uses row-to-row Potts spin transfers and interpolation in the number of colors.
The coefficient identity gives every coefficient at the requested sizes and the
evaluation identity includes all the author's integer specializations.
-/
open Finset Polynomial
open scoped Polynomial
namespace OMA.S_mo_476344

abbrev Vertex (w h : ℕ) := Fin (h+1) × Fin (w+1)
abbrev Edge (w h : ℕ) := (Fin (h+1) × Fin w) ⊕ (Fin h × Fin (w+1))
abbrev Row (w q : ℕ) := Fin (w+1) → Fin q

def ends {w h : ℕ} : Edge w h → Vertex w h × Vertex w h
  | .inl (i,j) => ((i,j.castSucc),(i,j.succ))
  | .inr (i,j) => ((i.castSucc,j),(i.succ,j))

def relation {w h : ℕ} (s : Finset (Edge w h)) (a b : Vertex w h) :=
  ∃ e ∈ s, (ends e).1=a ∧ (ends e).2=b

noncomputable def components {w h : ℕ} (s : Finset (Edge w h)) := Nat.card (Quot (relation s))

noncomputable def tutte (w h : ℕ) (x y : ℚ) : ℚ :=
  ∑ s ∈ (univ : Finset (Edge w h)).powerset,
    (x-1)^(components s-1)*(y-1)^(s.card+components s-(w+1)*(h+1))

noncomputable def spinFactor {q : ℕ} (a b : Fin q) : ℚ[X] := 1+if a=b then X else 0

noncomputable def horiz {w q : ℕ} (a : Row w q) : ℚ[X] :=
  ∏ j : Fin w,spinFactor (a j.castSucc) (a j.succ)

noncomputable def vert {w q : ℕ} (a b : Row w q) : ℚ[X] :=
  ∏ j : Fin (w+1),spinFactor (a j) (b j)

noncomputable def transfer {w q : ℕ} : ℕ → Row w q → ℚ[X]
  | 0,a => horiz a
  | h+1,a => horiz a * ∑ b : Row w q,vert a b * transfer h b

noncomputable def countPoly (w h d : ℕ) : ℚ[X] :=
  Lagrange.interpolate (univ : Finset (Fin ((w+1)*(h+1)+1))) (fun j => (j.val:ℚ))
    (fun j => (∑ a : Row w j.val,transfer h a).coeff d)

noncomputable def fromRows (w h : ℕ) (x y : ℚ) : ℚ :=
  ∑ d ∈ range ((h+1)*w+h*(w+1)+1), ∑ k ∈ range ((w+1)*(h+1)+1),
    (countPoly w h d).coeff k*(x-1)^(k-1)*(y-1)^(d+k-(w+1)*(h+1))

end OMA.S_mo_476344
open OMA.S_mo_476344 Finset Polynomial
open scoped Polynomial
namespace GridTutte

variable {w h q : ℕ}

def allowed (s : Finset (Edge w h)) (q : ℕ) :=
  univ.filter (fun f : Vertex w h → Fin q => ∀ e ∈ s,f (ends e).1=f (ends e).2)

def liftColors (s : Finset (Edge w h)) (q : ℕ) :
    ↥(allowed s q) ≃ (Quot (relation s) → Fin q) where
  toFun f := Quot.lift f.val (by
    rintro a b ⟨e,he,rfl,rfl⟩
    exact (mem_filter.mp f.property).2 e he)
  invFun g := ⟨fun a => g (Quot.mk _ a),mem_filter.mpr ⟨mem_univ _,by
    intro e he
    exact congrArg g (Quot.sound ⟨e,he,rfl,rfl⟩)⟩⟩
  left_inv _ := rfl
  right_inv g := by funext a; induction a using Quot.ind; rfl

theorem coloring_count (s : Finset (Edge w h)) (q : ℕ) :
    (univ.filter (fun f : Vertex w h → Fin q => ∀ e ∈ s,f (ends e).1=f (ends e).2)).card
      =q^components s := by
  change (allowed s q).card=_
  have a := Nat.card_congr (liftColors s q)
  rw [Nat.card_eq_fintype_card (α:=↥(allowed s q)),Fintype.card_coe,Nat.card_fun,Nat.card_fin] at a
  exact a

theorem components_le (s : Finset (Edge w h)) : components s ≤ (w+1)*(h+1) := by
  have hcard := Nat.card_le_card_of_surjective (Quot.mk (relation s)) Quot.exists_rep
  simpa [components,Nat.card_eq_fintype_card,Fintype.card_prod,mul_comm] using hcard

theorem potts (q : ℕ) :
    (∑ f : Vertex w h → Fin q, ∏ e : Edge w h,spinFactor (f (ends e).1) (f (ends e).2)) =
      ∑ s ∈ (univ : Finset (Edge w h)).powerset,(q:ℚ[X])^components s*X^s.card := by
  classical
  simp only [spinFactor,Finset.prod_one_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have factor (f : Vertex w h → Fin q) :
      (∏ e ∈ s,if f (ends e).1=f (ends e).2 then (X:ℚ[X]) else 0)=
      if ∀ e ∈ s,f (ends e).1=f (ends e).2 then X^s.card else 0 := by
    split_ifs with ha
    · simpa using prod_congr (s₁:=s) (s₂:=s) rfl (fun e he => if_pos (ha e he) :
        ∀ e ∈ s,(if f (ends e).1=f (ends e).2 then (X:ℚ[X]) else 0)=X)
    · push Not at ha
      obtain ⟨e,he,hn⟩ := ha
      exact prod_eq_zero he (if_neg hn)
  simp_rw [factor]
  rw [←Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,coloring_count,Nat.cast_pow]

noncomputable def rowWeight (a : Fin (h+1) → Row w q) : ℚ[X] :=
  (∏ i,horiz (a i)) * ∏ i : Fin h,vert (a i.castSucc) (a i.succ)

theorem rowWeight_zero (a : Row w q) (t : Fin 0 → Row w q) :
    rowWeight (Fin.cons a t)=horiz a := by simp [rowWeight]

theorem rowWeight_cons (a : Row w q) (t : Fin (h+1) → Row w q) :
    rowWeight (Fin.cons a t)=horiz a*(vert a (t 0)*rowWeight t) := by
  unfold rowWeight
  conv_lhs => lhs; rw [Fin.prod_univ_succ]
  conv_lhs => rhs; rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,← Fin.succ_castSucc]
  ring

theorem sum_tuples {A : Type} [Fintype A] (h : ℕ) (f : (Fin (h+1) → A) → ℚ[X]) :
    (∑ t,f t)=∑ b,∑ s : Fin h → A,f (Fin.cons b s) := by
  rw [← Fintype.sum_prod_type (fun z : A × (Fin h → A) => f (Fin.cons z.1 z.2))]
  exact ((Fin.consEquiv (fun _ : Fin (h+1) => A)).sum_comp f).symm

theorem transfer_first (a : Row w q) (h : ℕ) :
    (∑ t : Fin h → Row w q,rowWeight (Fin.cons a t))=transfer h a := by
  induction h generalizing a with
  | zero => simp [rowWeight_zero,transfer]
  | succ h ih =>
    rw [sum_tuples]
    simp_rw [rowWeight_cons,Fin.cons_zero,←mul_assoc,←mul_sum,ih,mul_assoc]
    rw [←mul_sum,transfer]

theorem strip_sum (w h q : ℕ) : (∑ a : Row w q,transfer h a) =
    ∑ f : Vertex w h → Fin q, ∏ e : Edge w h,spinFactor (f (ends e).1) (f (ends e).2) := by
  calc
    _ = ∑ t : Fin (h+1) → Row w q,rowWeight t := by
      rw [sum_tuples (h:=h) (f:=fun t : Fin (h+1) → Row w q => rowWeight t)]
      simp_rw [transfer_first]
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.curry (Fin (h+1)) (Fin (w+1)) (Fin q)).symm
      intro t
      rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
      rfl

noncomputable def bySubsets (w h d : ℕ) : ℚ[X] :=
  ∑ s ∈ (univ : Finset (Edge w h)).powerset, if s.card=d then X^components s else 0

theorem subset_coeff (w h d k : ℕ) : (bySubsets w h d).coeff k =
    (((univ : Finset (Edge w h)).powerset.filter (fun s => s.card=d ∧ components s=k)).card:ℚ) := by
  classical
  rw [bySubsets,Polynomial.finsetSum_coeff,←Finset.sum_boole]
  apply sum_congr rfl
  intro s _
  by_cases e : s.card=d <;> by_cases f : components s=k <;> simp [e,f,Ne.symm,Polynomial.coeff_X_pow]

theorem from_nodes (w h d : ℕ) : countPoly w h d=bySubsets w h d := by
  classical
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro i _ j _ hij
    change (i.val:ℚ)=(j.val:ℚ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  · rw [card_univ,Fintype.card_fin,Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [subset_coeff]
    have hem : ((univ : Finset (Edge w h)).powerset.filter (fun s => s.card=d ∧ components s=k))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      have e := (mem_filter.mp hs).2.2
      have b := components_le s
      omega
    rw [hem]
    norm_num
  · intro i _
    rw [strip_sum,potts,bySubsets,Polynomial.eval_finsetSum,Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro s _
    have coe : (i.val:ℚ[X])^components s=C ((i.val:ℚ)^components s) := by simp
    rw [coe,Polynomial.coeff_C_mul_X_pow]
    by_cases he : s.card=d
    · subst d
      simp
    · simp [he,Ne.symm he]

theorem edge_bound (s : Finset (Edge w h)) : s.card≤(h+1)*w+h*(w+1) := by
  simpa [Edge] using s.card_le_univ

theorem regroup (w h : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ d ∈ range ((h+1)*w+h*(w+1)+1),∑ k ∈ range ((w+1)*(h+1)+1),
      (countPoly w h d).coeff k*f d k)=
    ∑ s ∈ (univ : Finset (Edge w h)).powerset,f s.card (components s) := by
  classical
  simp_rw [from_nodes,subset_coeff,←Finset.sum_boole,Finset.sum_mul]
  calc
    _ = ∑ s ∈ (univ : Finset (Edge w h)).powerset,∑ d ∈ range ((h+1)*w+h*(w+1)+1),
        ∑ k ∈ range ((w+1)*(h+1)+1), (if s.card=d ∧ components s=k then (1:ℚ) else 0)*f d k := by
      exact Finset.sum_comm_cycle
    _ = _ := by
      apply sum_congr rfl
      intro s _
      have he := edge_bound s
      have hc := components_le s
      have eqTerm (d k : ℕ) : (if s.card=d ∧ components s=k then (1:ℚ) else 0)*f d k =
          if s.card=d then (if components s=k then f d k else 0) else 0 := by
        by_cases a : s.card=d <;> by_cases b : components s=k <;> simp [a,b]
      simp_rw [eqTerm,Finset.sum_ite_irrel,Finset.sum_const_zero]
      have ed : s.card ∈ range ((h+1)*w+h*(w+1)+1) := mem_range.mpr (Nat.lt_succ_of_le he)
      have ec : components s ∈ range ((w+1)*(h+1)+1) := mem_range.mpr (Nat.lt_succ_of_le hc)
      simp [ed,ec]

end GridTutte

theorem OMA.solution :
    (∀ w h d k : ℕ, (countPoly w h d).coeff k =
      (((univ : Finset (Edge w h)).powerset.filter
        (fun s => s.card=d ∧ components s=k)).card:ℚ)) ∧
    (∀ w h (x y : ℚ), fromRows w h x y=tutte w h x y) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 16 → ∀ x y : ℤ,
      fromRows (n-1) (n-1) x y=tutte (n-1) (n-1) x y) := by
  have all (w h : ℕ) (x y : ℚ) : fromRows w h x y=tutte w h x y := by
    unfold fromRows tutte
    simpa only [mul_assoc] using GridTutte.regroup w h (fun d k => (x-1)^(k-1)*(y-1)^(d+k-(w+1)*(h+1)))
  exact ⟨fun w h d k => GridTutte.from_nodes w h d ▸ GridTutte.subset_coeff w h d k,
    all,fun n _ _ x y => all (n-1) (n-1) x y⟩

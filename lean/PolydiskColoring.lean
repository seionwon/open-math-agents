import Mathlib

/-!
# A polynomial-size graph reduction for the multiaffine zero problem

Source: https://mathoverflow.net/questions/401492
Credit: @seionwon

The source asks for an efficient decision method for zeros of multiaffine
complex polynomials in a polydisk. The input encoding matters. With sparse
monomials, or a matrix of coefficients for a bilinear form, the decision
problem is NP-hard even for the fixed unit disk. This theorem gives the
explicit many-one reduction from graph 3-colourability for open and closed
disks. There are m+2n triangles, each giving at most twelve signed integer
monomials. The integer constant is linear in m+n. Writing the construction
and collecting equal monomials takes polynomial time. The input size here
does not include a padded array of all subset coefficients.
-/

namespace OMA.S_mo_401492

/-- Vertices at the first stage: one anchor, one connector per graph vertex,
and the original vertices. -/
abbrev Core (n : ℕ) := Unit ⊕ (Fin n ⊕ Fin n)

/-- One index for each of the m original edges and the two new edges at
each vertex. Each edge gets one private third vertex. -/
abbrev Edge (n m : ℕ) := Fin m ⊕ (Fin n ⊕ Fin n)
abbrev Vertex (n m : ℕ) := Core n ⊕ Edge n m

def anchor {n : ℕ} : Core n := .inl ()
def connector {n : ℕ} (i : Fin n) : Core n := .inr (.inl i)
def original {n : ℕ} (i : Fin n) : Core n := .inr (.inr i)

def endpoints {n m : ℕ} (a b : Fin m → Fin n) :
    Edge n m → Core n × Core n
  | .inl j => (original (a j), original (b j))
  | .inr (.inl i) => (anchor, connector i)
  | .inr (.inr i) => (connector i, original i)

def colourable {n m : ℕ} (a b : Fin m → Fin n) : Prop :=
  ∃ c : Fin n → Fin 3, ∀ j, c (a j) ≠ c (b j)

noncomputable def edgeForm (x y t u v s : ℂ) : ℂ :=
  (x-y)*(u-v)+(y-t)*(v-s)+(t-x)*(s-u)

noncomputable def form {n m : ℕ} (a b : Fin m → Fin n)
    (z w : Vertex n m → ℂ) : ℂ :=
  ∑ e : Edge n m, let (i,j) := endpoints a b e
                  edgeForm (z (.inl i)) (z (.inl j)) (z (.inr e))
                           (w (.inl i)) (w (.inl j)) (w (.inr e))

/-- An integer constant plus a bilinear polynomial in two independent
blocks of variables. The expression factors each triangle's contribution. -/
noncomputable def polynomial {n m : ℕ} (a b : Fin m → Fin n)
    (z w : Vertex n m → ℂ) : ℂ :=
  10000 * (9 * (Fintype.card (Edge n m) : ℂ) - form a b z w) - 1

def hasZero {n m : ℕ} (a b : Fin m → Fin n) (disk : ℂ → Prop) : Prop :=
  ∃ z w : Vertex n m → ℂ, (∀ i, disk (z i)) ∧ (∀ i, disk (w i)) ∧ polynomial a b z w = 0

end OMA.S_mo_401492

namespace PolydiskGeometry

open scoped ComplexConjugate
noncomputable section

def ω : ℂ := ⟨-1/2, Real.sqrt 3/2⟩
def ν : ℂ := ⟨-1/2, -(Real.sqrt 3)/2⟩

private theorem root_sum : ω + ν = -1 := by
  apply Complex.ext
  · norm_num [ω,ν]
  · simp [ω,ν]; ring

private theorem root_mul : ω * ν = 1 := by
  apply Complex.ext <;> norm_num [ω,ν,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]

private theorem root_sq : ω * ω = ν := by
  apply Complex.ext <;> norm_num [ω,ν,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]

private theorem other_sq : ν * ν = ω := by
  apply Complex.ext <;> norm_num [ω,ν,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]

def palette : Fin 3 → ℂ := ![1, ω, ν]

theorem palette_norm (c : Fin 3) : ‖palette c‖ = 1 := by
  fin_cases c
  · simp [palette]
  all_goals
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [palette,ω,ν,Complex.sq_norm,Complex.normSq_apply]
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]

theorem palette_sq_dist {c d : Fin 3} (h : c ≠ d) : ‖palette c - palette d‖ ^ 2 = 3 := by
  fin_cases c <;> fin_cases d <;> norm_num [palette,ω,ν,Complex.sq_norm,Complex.normSq_apply] at * <;>
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]

theorem palette_mul (c d : Fin 3) : ∃ e : Fin 3, palette e = palette c * palette d := by
  fin_cases c <;> fin_cases d
  · exact ⟨0, by simp [palette]⟩
  · exact ⟨1, by simp [palette]⟩
  · exact ⟨2, by simp [palette]⟩
  · exact ⟨1, by simp [palette]⟩
  · exact ⟨2, root_sq.symm⟩
  · exact ⟨0, root_mul.symm⟩
  · exact ⟨2, by simp [palette]⟩
  · exact ⟨0, by change 1=ν*ω; rw [mul_comm,root_mul]⟩
  · exact ⟨1, other_sq.symm⟩

def energy (x y t : ℂ) : ℝ := ‖x-y‖^2 + ‖y-t‖^2 + ‖t-x‖^2

theorem deficit (x y t : ℂ) :
    9-energy x y t = 3*(3-‖x‖^2-‖y‖^2-‖t‖^2)+‖x+y+t‖^2 := by
  simp only [energy,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im]
  ring

theorem energy_le (x y t : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    energy x y t ≤ 9 := by
  have h := deficit x y t
  nlinarith [sq_le_sq₀ (norm_nonneg x) zero_le_one |>.2 hx,
    sq_le_sq₀ (norm_nonneg y) zero_le_one |>.2 hy,
    sq_le_sq₀ (norm_nonneg t) zero_le_one |>.2 ht,sq_nonneg ‖x+y+t‖]

def phase (x : ℂ) : ℂ := if x = 0 then 1 else x / (‖x‖ : ℂ)

theorem phase_norm (x : ℂ) : ‖phase x‖ = 1 := by
  by_cases h : x = 0
  · simp [phase,h]
  · simp [phase,h,Complex.norm_real]

theorem undo_phase (x : ℂ) : (‖x‖ : ℂ) * phase x = x := by
  by_cases h : x = 0
  · simp [h]
  · have e : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    simp only [phase,if_neg h]
    field_simp

theorem phase_error (x : ℂ) (h : ‖x‖ ≤ 1) : ‖phase x - x‖ = 1-‖x‖ := by
  calc
    ‖phase x-x‖ = ‖(1-(‖x‖:ℂ))*phase x‖ := by congr 1; rw [sub_mul,one_mul,undo_phase]
    _ = 1-‖x‖ := by
      rw [norm_mul,phase_norm,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
          Complex.norm_of_nonneg (sub_nonneg.mpr h)]

theorem norm_chain (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem near_phase {X Y T : ℂ} (hx : ‖X‖=1) (hy : ‖Y‖=1) (ht : ‖T‖=1)
    (small : ‖X+Y+T‖ ≤ 1/50) :
    ∃ c : Fin 3, c ≠ 0 ∧ ‖Y-palette c*X‖ ≤ 1/10 := by
  have d := abs_norm_sub_norm_le (X+Y) (-T)
  rw [norm_neg,ht,sub_neg_eq_add] at d
  have len := (abs_le.mp (d.trans small))
  have cap : ‖X+Y‖ ≤ 2 := by linarith [norm_add_le X Y]
  have sqdist : |‖X+Y‖^2-1| ≤ 3/50 := by
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ ‖X+Y‖+1 by positivity) (show 0 ≤ ‖X+Y‖-1+1/50 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ ‖X+Y‖+1 by positivity) (show 0 ≤ 1/50-(‖X+Y‖-1) by linarith)]
  have ix : X*conj X=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx]; norm_num
  have iy : Y*conj Y=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hy]; norm_num
  have poly : (Y-ω*X)*(Y-ν*X) = Y^2+X*Y+X^2 := by
    calc
      _ = Y^2-(ω+ν)*X*Y+(ω*ν)*X^2 := by ring
      _ = _ := by rw [root_sum,root_mul]; ring
  have id : Y^2+X*Y+X^2 = X*Y*((↑(‖X+Y‖^2):ℂ)-1) := by
    rw [Complex.sq_norm,← Complex.mul_conj,map_add]
    linear_combination -(X*Y+Y^2)*ix - (X^2+X*Y)*iy
  have prod := congrArg norm (poly.trans id)
  simp only [norm_mul,hx,hy,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at prod
  have sep0 := palette_sq_dist (show (1:Fin 3) ≠ 2 by decide)
  change ‖ω-ν‖ ^ 2 = 3 at sep0
  have sep1 : 3/2 < ‖ω-ν‖ := by nlinarith [norm_nonneg (ω-ν)]
  have sep : 3/2 < ‖Y-ω*X‖+‖Y-ν*X‖ := by
    have e := norm_chain (ω*X) Y (ν*X)
    rw [← sub_mul,norm_mul,hx,mul_one,norm_sub_rev (ω*X) Y] at e
    linarith
  by_cases left : ‖Y-ω*X‖ ≤ 1/10
  · exact ⟨1, by decide, left⟩
  · refine ⟨2, by decide, ?_⟩
    change ‖Y-ν*X‖ ≤ 1/10
    by_contra! bad
    nlinarith [mul_pos (show 0 < ‖Y-ω*X‖-1/10 by linarith)
      (show 0 < ‖Y-ν*X‖-1/10 by linarith)]

theorem edge_round {x y t : ℂ} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (ht : ‖t‖≤1)
    (near : 9 - energy x y t ≤ 1/10000) :
    ∃ c : Fin 3, c ≠ 0 ∧ ‖phase y-palette c*phase x‖ ≤ 1/10 := by
  have ident := deficit x y t
  have control (s : ℂ) (hs : ‖s‖ ≤ 1) : 0 ≤ 1-‖s‖^2 := by
    nlinarith [(sq_le_sq₀ (norm_nonneg s) zero_le_one).2 hs]
  have ex := control x hx
  have ey := control y hy
  have et := control t ht
  have sur : ‖x+y+t‖ ≤ 1/100 := by nlinarith [sq_nonneg ‖x+y+t‖]
  have eps (s : ℂ) (hs : ‖s‖ ≤ 1) (b : 1-‖s‖^2 ≤ 1/30000) :
      ‖phase s - s‖ ≤ 1/30000 := by
    rw [phase_error s hs]
    nlinarith [mul_nonneg (norm_nonneg s) (sub_nonneg.mpr hs)]
  have bx := eps x hx (by nlinarith [sq_nonneg ‖x+y+t‖])
  have by' := eps y hy (by nlinarith [sq_nonneg ‖x+y+t‖])
  have bt := eps t ht (by nlinarith [sq_nonneg ‖x+y+t‖])
  apply near_phase (phase_norm x) (phase_norm y) (phase_norm t)
  calc
    ‖phase x+phase y+phase t‖ = ‖(x+y+t) + ((phase x-x)+(phase y-y)+(phase t-t))‖ := by congr 1; ring
    _ ≤ ‖x+y+t‖ + (‖phase x-x‖ + ‖phase y-y‖ + ‖phase t-t‖) := by
      have h1 := norm_add_le (x+y+t) ((phase x-x)+(phase y-y)+(phase t-t))
      have h2 := norm_add_le ((phase x-x)+(phase y-y)) (phase t-t)
      linarith [norm_add_le (phase x-x) (phase y-y)]
    _ ≤ 1/50 := by linarith

end
end PolydiskGeometry

#print axioms PolydiskGeometry.edge_round

namespace OMA.S_mo_401492

open PolydiskGeometry
open scoped ComplexConjugate
noncomputable section

variable {n m : ℕ}

private def localEnergy (a b : Fin m → Fin n) (z : Vertex n m → ℂ) (e : Edge n m) : ℝ :=
  energy (z (.inl (endpoints a b e).1)) (z (.inl (endpoints a b e).2)) (z (.inr e))

private def total (a b : Fin m → Fin n) (z : Vertex n m → ℂ) : ℝ :=
  ∑ e, localEnergy a b z e

private theorem edge_agm (x y t u v s : ℂ) :
    2*‖edgeForm x y t u v s‖ ≤ energy x y t + energy u v s := by
  let A := (x-y)*(u-v)
  let B := (y-t)*(v-s)
  let C := (t-x)*(s-u)
  have h : ‖A+B+C‖ ≤ ‖A‖+‖B‖+‖C‖ := by
    linarith [norm_add_le (A+B) C,norm_add_le A B]
  change 2*‖A+B+C‖ ≤ _
  simp only [A,B,C,norm_mul] at h
  dsimp only [A,B,C,energy]
  nlinarith [sq_nonneg (‖x-y‖-‖u-v‖),sq_nonneg (‖y-t‖-‖v-s‖),sq_nonneg (‖t-x‖-‖s-u‖)]

private theorem form_le (a b : Fin m → Fin n) (z w : Vertex n m → ℂ) :
    2*‖form a b z w‖ ≤ total a b z + total a b w := by
  let f (e : Edge n m) := edgeForm (z (.inl (endpoints a b e).1))
    (z (.inl (endpoints a b e).2)) (z (.inr e)) (w (.inl (endpoints a b e).1))
    (w (.inl (endpoints a b e).2)) (w (.inr e))
  change 2*‖∑ e, f e‖ ≤ _
  calc
    _ ≤ 2*∑ e, ‖f e‖ := by linarith [norm_sum_le (Finset.univ : Finset (Edge n m)) f]
    _ = ∑ e, 2*‖f e‖ := Finset.mul_sum ..
    _ ≤ ∑ e, (localEnergy a b z e + localEnergy a b w e) := by
      apply Finset.sum_le_sum
      intro e _
      exact edge_agm ..
    _ = _ := Finset.sum_add_distrib

private theorem zero_high {a b : Fin m → Fin n} {z w : Vertex n m → ℂ}
    (hz : polynomial a b z w = 0) :
    9*(Fintype.card (Edge n m):ℝ)-1/10000 ≤ total a b z ∨
    9*(Fintype.card (Edge n m):ℝ)-1/10000 ≤ total a b w := by
  have eq : form a b z w = ↑(9*(Fintype.card (Edge n m):ℝ)-1/10000) := by
    push_cast
    unfold polynomial at hz
    linear_combination -(1/10000:ℂ)*hz
  have h := form_le a b z w
  rw [eq,Complex.norm_real,Real.norm_eq_abs] at h
  have h' := le_abs_self (9*(Fintype.card (Edge n m):ℝ)-1/10000)
  by_contra! hn
  rcases hn with ⟨hn1,hn2⟩
  linarith

private theorem round_edges {a b : Fin m → Fin n} {z : Vertex n m → ℂ}
    (disk : ∀ i, ‖z i‖ ≤ 1) (near : 9*(Fintype.card (Edge n m):ℝ)-1/10000 ≤ total a b z)
    (e : Edge n m) : ∃ c : Fin 3, c ≠ 0 ∧
    ‖phase (z (.inl (endpoints a b e).2)) - palette c * phase (z (.inl (endpoints a b e).1))‖ ≤ 1/10 := by
  have nonneg (i : Edge n m) : 0 ≤ 9-localEnergy a b z i := by
    apply sub_nonneg.mpr
    exact energy_le _ _ _ (disk _) (disk _) (disk _)
  have one := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => 9-localEnergy a b z i)
    (fun i _ => nonneg i) (Finset.mem_univ e)
  rw [Finset.sum_sub_distrib] at one
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at one
  apply edge_round (disk _) (disk _) (disk _)
  change 9-localEnergy a b z e ≤ 1/10000
  unfold total at near
  linarith

private theorem unit_transport (r x y : ℂ) (h : ‖r‖=1) :
    ‖r*x-r*y‖ = ‖x-y‖ := by rw [← mul_sub,norm_mul,h,one_mul]

private theorem recover_colours {a b : Fin m → Fin n} (X : Core n → ℂ)
    (unit : ∀ i, ‖X i‖=1)
    (good : ∀ e, ∃ c : Fin 3, c ≠ 0 ∧
      ‖X (endpoints a b e).2-palette c * X (endpoints a b e).1‖ ≤ 1/10) : colourable a b := by
  classical
  have rooted (i : Fin n) : ∃ d : Fin 3, ‖X (original i)-palette d*X anchor‖ ≤ 1/5 := by
    obtain ⟨c,_,hc⟩ := good (.inr (.inl i))
    obtain ⟨e,_,he⟩ := good (.inr (.inr i))
    change ‖X (connector i)-palette c*X anchor‖ ≤ 1/10 at hc
    change ‖X (original i)-palette e*X (connector i)‖ ≤ 1/10 at he
    obtain ⟨d,hd⟩ := palette_mul e c
    refine ⟨d,?_⟩
    rw [hd,mul_assoc]
    have h := norm_chain (X (original i)) (palette e*X (connector i)) (palette e*(palette c*X anchor))
    rw [unit_transport _ _ _ (palette_norm e)] at h
    linarith
  choose colour hc using rooted
  refine ⟨colour,?_⟩
  intro j same
  obtain ⟨c,nontriv,hedge⟩ := good (.inl j)
  change ‖X (original (b j))-palette c*X (original (a j))‖ ≤ 1/10 at hedge
  let A := X (original (a j))
  let B := X (original (b j))
  let Z := palette (colour (b j))*X anchor
  have ha : ‖A-Z‖ ≤ 1/5 := by simpa only [A,Z,same] using hc (a j)
  have hb : ‖B-Z‖ ≤ 1/5 := hc (b j)
  have hun : ‖Z‖=1 := by simp only [Z,norm_mul,palette_norm,unit,one_mul]
  have h1 := norm_chain Z B (palette c*Z)
  have h2 := norm_chain B (palette c*A) (palette c*Z)
  rw [unit_transport _ _ _ (palette_norm c)] at h2
  rw [norm_sub_rev Z B] at h1
  have cap : ‖Z-palette c*Z‖ ≤ 1/2 := by
    change ‖B-palette c*A‖ ≤ 1/10 at hedge
    linarith
  have factor : Z-palette c*Z = (1-palette c)*Z := by ring
  rw [factor,norm_mul,hun,mul_one] at cap
  have chord := palette_sq_dist (Ne.symm nontriv)
  change ‖1-palette c‖ ^ 2 = 3 at chord
  nlinarith [norm_nonneg (1-palette c), (sq_le_sq₀ (norm_nonneg (1-palette c))
    (show (0:ℝ) ≤ 1/2 by norm_num)).2 cap]

private theorem from_closed (a b : Fin m → Fin n) :
    hasZero a b (fun z => ‖z‖ ≤ 1) → colourable a b := by
  rintro ⟨z,w,dz,dw,h⟩
  rcases zero_high h with left | right
  · exact recover_colours (fun i => phase (z (.inl i))) (fun _ => phase_norm _) (round_edges dz left)
  · exact recover_colours (fun i => phase (w (.inl i))) (fun _ => phase_norm _) (round_edges dw right)

private theorem third (c d : Fin 3) : ∃ e : Fin 3, e ≠ c ∧ e ≠ d := by
  decide +revert

private theorem extend_colour {a b : Fin m → Fin n} (h : colourable a b) :
    ∃ c : Vertex n m → Fin 3, ∀ e,
      let i := c (.inl (endpoints a b e).1)
      let j := c (.inl (endpoints a b e).2)
      let t := c (.inr e)
      i ≠ j ∧ j ≠ t ∧ t ≠ i := by
  classical
  obtain ⟨colour,proper⟩ := h
  choose mid hm using fun i => third 0 (colour i)
  let core : Core n → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim mid colour)
  have distinct (e : Edge n m) : core (endpoints a b e).1 ≠ core (endpoints a b e).2 := by
    cases e with
    | inl j => exact proper j
    | inr side =>
      cases side with
      | inl i => exact (hm i).1.symm
      | inr i => exact (hm i).2
  choose aux ht using fun e => third (core (endpoints a b e).1) (core (endpoints a b e).2)
  exact ⟨Sum.elim core aux,fun e => ⟨distinct e,(ht e).2.symm,(ht e).1⟩⟩

private theorem edge_conj (x y t : ℂ) : edgeForm x y t (conj x) (conj y) (conj t) = ↑(energy x y t) := by
  unfold edgeForm energy
  rw [← map_sub,← map_sub,← map_sub]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_add]

private theorem balanced (a b : Fin m → Fin n) (h : colourable a b) :
    ∃ z : Vertex n m → ℂ, (∀ i, ‖z i‖=1) ∧ form a b z (fun i => conj (z i)) = 9*(Fintype.card (Edge n m):ℂ) := by
  obtain ⟨c,proper⟩ := extend_colour h
  refine ⟨fun i => palette (c i),fun i => palette_norm _,?_⟩
  unfold form
  trans ∑ _e : Edge n m, (9:ℂ)
  · apply Finset.sum_congr rfl
    intro e _
    dsimp only
    obtain ⟨h1,h2,h3⟩ := proper e
    rw [edge_conj]
    unfold energy
    rw [palette_sq_dist h1,palette_sq_dist h2,palette_sq_dist h3]
    norm_num
  · simp [mul_comm]

private theorem scale_form (a b : Fin m → Fin n) (z w : Vertex n m → ℂ) (r : ℂ) :
    form a b (fun i => r*z i) (fun i => r*w i) = r^2 * form a b z w := by
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp [edgeForm]
  ring

private theorem to_open (hn : 0<n) (a b : Fin m → Fin n) (h : colourable a b) :
    hasZero a b (fun z => ‖z‖ < 1) := by
  let v := Fintype.card (Edge n m)
  have hv : 0 < v := by
    have : Nonempty (Edge n m) := ⟨.inr (.inl ⟨0,hn⟩)⟩
    exact Fintype.card_pos
  have hv' : 1 ≤ (v:ℝ) := by exact_mod_cast hv
  have den : 0 < 9*(v:ℝ) := by linarith
  let q : ℝ := (9*v-1/10000)/(9*v)
  have qp : 0 ≤ q := by apply div_nonneg _ den.le; linarith
  have q1 : q < 1 := by unfold q; apply (div_lt_one den).2; linarith
  let r := Real.sqrt q
  have rp : 0 ≤ r := Real.sqrt_nonneg q
  have rs : r^2=q := Real.sq_sqrt qp
  have r1 : r < 1 := by nlinarith [Real.sqrt_nonneg q]
  obtain ⟨z,unit,top⟩ := balanced a b h
  refine ⟨fun i => (r:ℂ)* z i,fun i => (r:ℂ)*conj (z i),?_,?_,?_⟩
  · intro i
    simp only [norm_mul,Complex.norm_of_nonneg rp,unit,mul_one]
    exact r1
  · intro i
    simp only [norm_mul,Complex.norm_conj,Complex.norm_of_nonneg rp,unit,mul_one]
    exact r1
  · unfold polynomial
    rw [scale_form,top]
    change 10000*((9:ℂ)*(v:ℂ)-(↑r:ℂ)^2*(9*(v:ℂ)))-1=0
    have key : r^2*(9*(v:ℝ))=9*v-1/10000 := by rw [rs]; exact div_mul_cancel₀ _ den.ne'
    have goal : 10000*((9:ℝ)*v-r^2*(9*v))-1=0 := by linarith
    exact_mod_cast goal

theorem polydisk_reduction (n m : ℕ) (hn : 0<n) (a b : Fin m → Fin n) :
    (colourable a b ↔ hasZero a b (fun z => ‖z‖ < 1)) ∧
    (colourable a b ↔ hasZero a b (fun z => ‖z‖ ≤ 1)) := by
  have incl : hasZero a b (fun z => ‖z‖ < 1) → hasZero a b (fun z => ‖z‖ ≤ 1) := by
    rintro ⟨z,w,hz,hw,h⟩
    exact ⟨z,w,fun i => (hz i).le,fun i => (hw i).le,h⟩
  exact ⟨⟨to_open hn a b,fun h => from_closed a b (incl h)⟩,⟨fun h => incl (to_open hn a b h),from_closed a b⟩⟩

end
end OMA.S_mo_401492

#print axioms OMA.S_mo_401492.polydisk_reduction

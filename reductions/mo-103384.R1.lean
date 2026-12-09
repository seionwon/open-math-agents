import OMAStatements.S_mo_103384

/-! Reduction of MO 103384. Credit: @seionwon. The arithmetic saturation argument is verified for every dimension. The geometric obligations concern five explicit sphere increments and two standard face incidences. -/

open OMA.S_mo_103384 Finset
open scoped BigOperators
namespace OMA.R_mo_103384_R1

/-- A positive integer vector in the kernel of a signed linear functional. -/
theorem balanced {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)
    (lo hi : ι) (hl : w lo < 0) (hh : 0 < w hi) :
    ∃ v : ι → ℤ, (∀ i, 0 < v i) ∧ ∑ i, v i*w i = 0 := by
  let s := ∑ i, w i
  let d := -(w lo)*w hi
  let a := w hi*(|s|+s+1)
  let b := -(w lo)*(|s|+1)
  have hd : 0 < d := mul_pos (neg_pos.mpr hl) hh
  have ha : 0 ≤ a := by
    apply mul_nonneg hh.le
    linarith [neg_abs_le s]
  have hb : 0 ≤ b := mul_nonneg (neg_nonneg.mpr hl.le) (by linarith [abs_nonneg s])
  refine ⟨fun i => d+(if i=lo then a else 0)+(if i=hi then b else 0), ?_, ?_⟩
  · intro i
    have ha' : 0 ≤ (if i=lo then a else 0) := by split <;> omega
    have hb' : 0 ≤ (if i=hi then b else 0) := by split <;> omega
    change 0 < d+(if i=lo then a else 0)+(if i=hi then b else 0)
    linarith only [hd,ha',hb']
  · simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',
       mem_univ,if_true,← Finset.mul_sum]
    change d*s+a*w lo+b*w hi = 0
    dsimp [a,b,d]
    ring

/-- Shift a signed representation along a positive kernel element. The lower
bound on every coefficient gives arbitrary growth in the number of facets. -/
theorem nonnegative_counts {ι : Type*} [Fintype ι] [DecidableEq ι] (w z : ι → ℤ)
    (lo hi : ι) (hl : w lo < 0) (hh : 0 < w hi) (K : ℕ) :
    ∃ m : ι → ℕ, (∀ i, K ≤ m i) ∧ ∑ i, (m i:ℤ)*w i = ∑ i, z i*w i := by
  obtain ⟨v,hv,hzero⟩ := balanced w lo hi hl hh
  let t : ℤ := K + ∑ i, |z i|
  have ht : 0 ≤ t := add_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  have enough (i : ι) : (K:ℤ) ≤ z i+t*v i := by
    have hab : |z i| ≤ ∑ j, |z j| := single_le_sum (fun j _ => abs_nonneg (z j)) (mem_univ i)
    have hmul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ v i by have := hv i; omega) ht
    dsimp [t] at hmul ⊢
    simp only [mul_one] at hmul
    linarith [neg_abs_le (z i)]
  have hcast (i : ι) : ((z i+t*v i).toNat:ℤ)=z i+t*v i :=
    Int.toNat_of_nonneg (le_trans (by positivity) (enough i))
  refine ⟨fun i => (z i+t*v i).toNat, ?_, ?_⟩
  · intro i
    exact_mod_cast (hcast i ▸ enough i : (K:ℤ) ≤ ((z i+t*v i).toNat:ℤ))
  · simp_rw [hcast,add_mul,mul_assoc]
    rw [sum_add_distrib,← Finset.mul_sum,hzero,mul_zero,add_zero]

/-- Iterate arbitrary specified facet replacements on the same PL class. -/
theorem realize_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (X Y : ι → ℤ)
    (step : ∀ U, pure d U → ∀ i, ∃ V, pure d V ∧ PL U V ∧
        (counts d V).1=(counts d U).1+X i ∧ (counts d V).2=(counts d U).2+Y i)
    (T : OMA.S_mo_103384.Complex) (hT : pure d T) (m : ι → ℕ) :
    ∃ V, pure d V ∧ PL T V ∧
      (counts d V).1=(counts d T).1+∑ i, (m i:ℤ)*X i ∧
      (counts d V).2=(counts d T).2+∑ i, (m i:ℤ)*Y i := by
  have repeatStep (U : OMA.S_mo_103384.Complex) (hU : pure d U) (i : ι) (k : ℕ) :
      ∃ V, pure d V ∧ PL U V ∧ (counts d V).1=(counts d U).1+(k:ℤ)*X i ∧
        (counts d V).2=(counts d U).2+(k:ℤ)*Y i := by
    induction k with
    | zero => exact ⟨U,hU,.refl _,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨V,hV,hUV,hx,hy⟩ := ih
      obtain ⟨W,hW,hVW,hx',hy'⟩ := step V hV i
      refine ⟨W,hW,.trans _ _ _ hUV hVW,?_,?_⟩ <;> push_cast <;> linarith
  suffices ∀ S : Finset ι, ∃ V, pure d V ∧ PL T V ∧
      (counts d V).1=(counts d T).1+∑ i∈S, (m i:ℤ)*X i ∧
      (counts d V).2=(counts d T).2+∑ i∈S, (m i:ℤ)*Y i by exact this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨T,hT,.refl _,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨U,hU,hTU,hx,hy⟩ := ih
    obtain ⟨V,hV,hUV,hx',hy'⟩ := repeatStep U hU i (m i)
    refine ⟨V,hV,.trans _ _ _ hTU hUV,?_,?_⟩ <;> rw [sum_insert hi] <;> linarith

/-- The two incidence and link-Euler equations give the exact index-four lattice. -/
theorem even_lattice (h F B R E L : ℤ)
    (hridge : (2*h+1)*F=2*R)
    (heuler : 2*L=(2*h-1)*B-h*(2*h-1)*R+E*F) :
    ∃ x y : ℤ, F=2*x ∧ B=h^2*x+2*y := by
  let x := R-h*F
  have hx : F=2*x := by dsimp [x]; linarith only [hridge]
  have hr : R=(2*h+1)*x := calc
    R = h*F+x := by dsimp [x]; ring
    _ = _ := by rw [hx]; ring
  have divisible : (2:ℤ) ∣ h*(h-1) := by
    by_cases hh : 2 ∣ h
    · exact dvd_mul_of_dvd_left hh _
    · exact dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ h-1) _
  obtain ⟨j,hj⟩ := divisible
  refine ⟨x,h*B-L-2*h^3*x+E*x-j*x,hx,?_⟩
  rw [hx,hr] at heuler
  linear_combination heuler - x*hj

theorem choose_size (h : ℕ) (hh : 2 ≤ h) (a b c : ℤ) (ha : 0<a) :
    ∃ N : ℕ, 3 ≤ N ∧ 0 < a*(N:ℤ)^h - b*(N:ℤ)^(h-1)+c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|b|+|c|+3:ℤ)
  have h3 : (3:ℤ) < N := by linarith [abs_nonneg b,abs_nonneg c]
  have fac : (N:ℤ)^h=(N:ℤ)^(h-1)*N := by
    conv_lhs => rw [show h=h-1+1 by omega,pow_succ]
  have top : |c|+1 ≤ a*(N:ℤ)-b := by
    have H := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a by omega) (show (0:ℤ) ≤ N by positivity)
    linarith [le_abs_self b]
  have hp : 1 ≤ (N:ℤ)^(h-1) := one_le_pow₀ (by omega)
  have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ a*(N:ℤ)-b by linarith [abs_nonneg c])
  refine ⟨N,by omega,?_⟩
  rw [fac]
  nlinarith only [hm,top,neg_abs_le c]

/-- Five geometric blocks: a stacked simplex, three adjacent joins of simplex
boundaries at the middle index, and a join of polygons (suspended if e=1).
The displayed differences avoid needing the two absolute middle face numbers. -/
def H1 : Prop := ∀ (h e N : ℕ), 2 ≤ h → e ≤ 1 → 3 ≤ N →
  let d := sizeD h e
  let C := incidence h e
  let t : ℤ := h.choose 2
  let z : ℤ := 1+(e:ℤ)
  ∃ X Y : Fin 5 → ℤ, (∀ i, 0 < X i) ∧
    X 0=(d:ℤ)-1 ∧ Y 0=(d.choose 3:ℤ) ∧
    X 4=z*(N:ℤ)^h-2 ∧ Y 4=(z*t+(e:ℤ)*h)*(N:ℤ)^h+z*h*(N:ℤ)^(h-1)-C ∧
    X 3-X 2=(if e=0 then 1 else 2) ∧ Y 3-Y 2=(if e=0 then t else (h:ℤ)^2) ∧
    X 2-X 1=(if e=0 then 3 else 4) ∧ Y 2-Y 1=(if e=0 then 3*t+1 else 2*(h:ℤ)^2+2) ∧
    ∀ U, pure d U → ∀ i, ∃ V, pure d V ∧ PL U V ∧
      (counts d V).1=(counts d U).1+X i ∧ (counts d V).2=(counts d U).2+Y i

/-- Every ridge has degree two, and each codimension-three face has a 2-sphere
as its link. R,L,E can respectively be f_(n−1), f_(n−3), choose(n+1,3). -/
def H2 : Prop := ∀ (h : ℕ), 2 ≤ h → ∀ T, closed (sizeD h 1) T →
  let F := (counts (sizeD h 1) T).1
  let B := (counts (sizeD h 1) T).2
  ∃ R L E : ℤ, (2*(h:ℤ)+1)*F=2*R ∧
    2*L=(2*(h:ℤ)-1)*B-(h:ℤ)*(2*(h:ℤ)-1)*R+E*F

theorem main : H1 → H2 → type_of% @OMA.S_mo_103384.main := by
  intro blocks links h e hh he p q hin T hT K
  let d := sizeD h e
  let C := incidence h e
  let t : ℤ := h.choose 2
  let z : ℤ := 1+(e:ℤ)
  let F := (counts d T).1
  let B := (counts d T).2
  rcases hin with ⟨hp,hq,hl,hu⟩
  change q*C*((d:ℤ)-1)<p*(d.choose 3:ℤ) at hl
  change p*((((1+e:ℕ):ℤ))*t+(e:ℤ)*h)<q*C*(((1+e:ℕ):ℤ)) at hu
  push_cast at hu
  have ha : 0 < q*C*z-p*(z*t+(e:ℤ)*h) := by dsimp [z]; linarith
  obtain ⟨N,hN,hpos⟩ := choose_size h hh (q*C*z-p*(z*t+(e:ℤ)*h)) (p*z*h) (p*C-2*q*C) ha
  obtain ⟨X,Y,hX,x0,y0,x4,y4,xa,ya,xb,yb,step⟩ := blocks h e N hh he hN
  let w (i : Fin 5) := q*C*X i-p*Y i
  have negw : w 0 < 0 := by dsimp [w]; rw [x0,y0]; linarith only [hl]
  have posw : 0 < w 4 := by
    dsimp [w]; rw [x4,y4]
    change 0 < q*C*(z*(N:ℤ)^h-2)-p*((z*t+(e:ℤ)*h)*(N:ℤ)^h+z*h*(N:ℤ)^(h-1)-C)
    linarith only [hpos]
  have repr : ∃ a b : ℤ, F=a*(X 3-X 2)+b*(X 2-X 1) ∧ B=a*(Y 3-Y 2)+b*(Y 2-Y 1) := by
    rcases (show e=0 ∨ e=1 by omega) with ev|ev
    · norm_num [ev] at xa ya xb yb
      let b := B-t*F
      refine ⟨F-3*b,b,?_,?_⟩
      · rw [xa,xb]; ring
      · rw [ya,yb]; change B = (F-3*b)*t+b*(3*t+1); dsimp [b]; ring
    · subst e
      obtain ⟨R,L,E,hr,heul⟩ := links h hh T hT
      obtain ⟨x,y,hf,hb⟩ := even_lattice h F B R E L hr heul
      norm_num at xa ya xb yb
      refine ⟨x-2*y,y,?_,?_⟩
      · rw [xa,xb,hf]; ring
      · rw [ya,yb,hb]; ring
  obtain ⟨a,b,hF,hB⟩ := repr
  let k : Fin 5 → ℤ := ![0,b,a-b,-a,0]
  have ksum : q*C*F-p*B + ∑ i, k i*w i = 0 := by
    simp [Fin.sum_univ_succ,k,w]
    rw [hF,hB]
    ring
  obtain ⟨m,hm,hms⟩ := nonnegative_counts w k 0 4 negw posw K
  obtain ⟨U,hU,hTU,hFU,hBU⟩ := realize_counts d X Y step T hT.1 m
  have enough : (K:ℤ) ≤ ∑ i, (m i:ℤ)*X i := by
    have H := single_le_sum (f:=fun i => (m i:ℤ)*X i)
      (fun i _ => mul_nonneg (by positivity) (hX i).le) (mem_univ (0:Fin 5))
    have hd := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ X 0 by have := hX 0; omega)
      (show (0:ℤ) ≤ m 0 by positivity)
    have hc : (K:ℤ) ≤ m 0 := by exact_mod_cast hm 0
    linarith only [H,hd,hc]
  have sumw : ∑ i, (m i:ℤ)*w i =
      q*C*(∑ i, (m i:ℤ)*X i)-p*(∑ i, (m i:ℤ)*Y i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [w];ring
  refine ⟨U,hU,hTU,?_,?_⟩
  · change (U.card:ℕ) ≥ K
    change (U.card:ℤ)=(T.card:ℤ)+_ at hFU
    omega
  · change q*C*(counts d U).1=p*(counts d U).2
    rw [hFU,hBU]
    change q*C*(F+_)=p*(B+_)
    rw [← hms,sumw] at ksum
    linarith only [ksum]

end OMA.R_mo_103384_R1

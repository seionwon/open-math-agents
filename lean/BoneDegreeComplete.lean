import Mathlib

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

def realization : Prop := ∀ (h e : ℕ), 2 ≤ h → e ≤ 1 → ∀ (p q : ℤ), interior h e p q →
    ∀ T : Complex, closed (sizeD h e) T → ∀ K : ℕ,
    ∃ U : Complex, pure (sizeD h e) U ∧ PL T U ∧ K ≤ U.card ∧
      q * incidence h e * (counts (sizeD h e) U).1 = p * (counts (sizeD h e) U).2

end OMA.S_mo_103384

/-!
A complete proof of the rational interior-interval realization theorem for every
closed combinatorial n-manifold, n≥3. Source: https://mathoverflow.net/questions/103384
Credit: @seionwon. The construction uses actual stellar subdivisions and verifies
their effect on finite face sets, proves invariance of every needed link Euler sum,
and realizes every rational slope by nonnegative integral block multiplicities.
-/

open OMA.S_mo_103384 Finset
open scoped BigOperators
namespace BoneArithmetic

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

theorem main : H1 → H2 → OMA.S_mo_103384.realization := by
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

end BoneArithmetic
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
open OMA.S_mo_103384 Finset Polynomial
open scoped BigOperators Polynomial
namespace BoneGeometry

abbrev FC := OMA.S_mo_103384.Complex

def verts (A : FC) : Facet := A.biUnion id

def joinF (A B : FC) : FC :=
  (A ×ˢ B).image (fun p => p.1 ∪ p.2)

theorem jmem {A B : FC} {s : Facet} :
    s∈joinF A B ↔ ∃ a∈A, ∃ b∈B, a∪b=s := by
  simp only [joinF,mem_image,Prod.exists,mem_product]
  aesop

theorem vertex_mem {A : FC} {x : ℕ} : x∈verts A ↔ ∃ f∈A, x∈f := by
  simp [verts]

theorem in_verts {A : FC} {f : Facet} (hf : f∈A) : f⊆verts A :=
  fun _ hx => vertex_mem.mpr ⟨f,hf,hx⟩

theorem all_in_verts {A : FC} {f : Facet} (hf : f∈BoneEuler.allFaces A) : f⊆verts A := by
  obtain ⟨a,ha,hf⟩ := BoneEuler.all_mem.mp hf
  exact hf.trans (in_verts ha)

theorem join_comm (A B : FC) : joinF A B=joinF B A := by
  ext s
  simp only [jmem]
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,union_comm ..⟩

theorem join_assoc (A B C : FC) : joinF (joinF A B) C=joinF A (joinF B C) := by
  ext s
  constructor
  · intro hs
    obtain ⟨ab,hab,c,hc,rfl⟩ := jmem.mp hs
    obtain ⟨a,ha,b,hb,rfl⟩ := jmem.mp hab
    exact jmem.mpr ⟨a,ha,b∪c,jmem.mpr ⟨b,hb,c,hc,rfl⟩,(union_assoc ..).symm⟩
  · intro hs
    obtain ⟨a,ha,bc,hbc,rfl⟩ := jmem.mp hs
    obtain ⟨b,hb,c,hc,rfl⟩ := jmem.mp hbc
    exact jmem.mpr ⟨a∪b,jmem.mpr ⟨a,ha,b,hb,rfl⟩,c,hc,union_assoc ..⟩

theorem join_unit (A : FC) : joinF {∅} A=A := by ext s; simp [jmem]

theorem join_verts (A B : FC) (ha : A.Nonempty) (hb : B.Nonempty) :
    verts (joinF A B)=verts A∪verts B := by
  ext x
  simp only [vertex_mem,mem_union,jmem]
  constructor
  · rintro ⟨f,⟨a,ha,b,hb,rfl⟩,hm⟩
    rcases mem_union.mp hm with h|h
    · exact Or.inl ⟨a,ha,h⟩
    · exact Or.inr ⟨b,hb,h⟩
  · rintro (⟨a,ha',hx⟩|⟨b,hb',hx⟩)
    · obtain ⟨b,hb'⟩ := hb
      exact ⟨_,⟨a,ha',b,hb',rfl⟩,mem_union_left _ hx⟩
    · obtain ⟨a,ha'⟩ := ha
      exact ⟨_,⟨a,ha',b,hb',rfl⟩,mem_union_right _ hx⟩

theorem pure_join {A B : FC} {d e : ℕ} (ha : pure d A) (hb : pure e B)
    (sep : Disjoint (verts A) (verts B)) : pure (d+e) (joinF A B) := by
  obtain ⟨a,h1⟩ := ha.1
  obtain ⟨b,h2⟩ := hb.1
  refine ⟨⟨a∪b,jmem.mpr ⟨a,h1,b,h2,rfl⟩⟩,?_⟩
  intro g hg
  obtain ⟨f,hf,k,hk,rfl⟩ := jmem.mp hg
  rw [card_union_of_disjoint (sep.mono (in_verts hf) (in_verts hk)),ha.2 _ hf,hb.2 _ hk]

theorem all_join (A B : FC) :
    BoneEuler.allFaces (joinF A B)=joinF (BoneEuler.allFaces A) (BoneEuler.allFaces B) := by
  ext s
  rw [BoneEuler.all_mem,jmem]
  constructor
  · rintro ⟨f,hf,hs⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := jmem.mp hf
    refine ⟨s∩a,BoneEuler.all_mem.mpr ⟨a,ha,inter_subset_right⟩,
      s∩b,BoneEuler.all_mem.mpr ⟨b,hb,inter_subset_right⟩,?_⟩
    ext x
    simp only [mem_union,mem_inter]
    constructor
    · tauto
    · intro hx; rcases mem_union.mp (hs hx) with h|h <;> tauto
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨f,hf,haf⟩ := BoneEuler.all_mem.mp ha
    obtain ⟨g,hg,hbg⟩ := BoneEuler.all_mem.mp hb
    exact ⟨f∪g,jmem.mpr ⟨f,hf,g,hg,rfl⟩,union_subset_union haf hbg⟩

theorem unique_join {A B : FC} (sep : Disjoint (verts A) (verts B)) :
    Set.InjOn (fun p : Facet × Facet => p.1∪p.2)
      (↑((BoneEuler.allFaces A) ×ˢ (BoneEuler.allFaces B)) : Set (Facet × Facet)) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  have L {x y : Facet} (hx : x∈BoneEuler.allFaces A) (hy : y∈BoneEuler.allFaces B) :
      (x∪y)∩verts A=x := by
    ext i; simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨hi,hv⟩
      exact hi.resolve_right (fun h => disjoint_left.mp sep hv (all_in_verts hy h))
    · intro h; exact ⟨Or.inl h,all_in_verts hx h⟩
  have R {x y : Facet} (hx : x∈BoneEuler.allFaces A) (hy : y∈BoneEuler.allFaces B) :
      (x∪y)∩verts B=y := by
    ext i; simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨hi,hv⟩
      exact hi.resolve_left (fun h => disjoint_left.mp sep (all_in_verts hx h) hv)
    · intro h; exact ⟨Or.inr h,all_in_verts hy h⟩
  change a∪b=c∪d at heq
  apply Prod.ext
  · exact (L ha hb).symm.trans ((congrArg (fun f : Facet => f∩verts A) heq).trans (L hc hd))
  · exact (R ha hb).symm.trans ((congrArg (fun f : Facet => f∩verts B) heq).trans (R hc hd))

/-- The exponent records codimension, so only the first three coefficients are needed. -/
noncomputable def reverseFaces (d : ℕ) (T : FC) : ℤ[X] :=
  ∑ f∈BoneEuler.allFaces T, X^(d-f.card)

theorem reverse_join {A B : FC} {d e : ℕ} (ha : pure d A) (hb : pure e B)
    (sep : Disjoint (verts A) (verts B)) :
    reverseFaces (d+e) (joinF A B)=reverseFaces d A*reverseFaces e B := by
  unfold reverseFaces
  rw [all_join,joinF,sum_image (unique_join sep)]
  rw [sum_product (BoneEuler.allFaces A) (BoneEuler.allFaces B) (fun p : Facet × Facet => (X:ℤ[X]) ^ (d+e-(p.1∪p.2).card)),sum_mul_sum]
  apply sum_congr rfl
  intro a hae
  apply sum_congr rfl
  intro b hbe
  have hle {T : FC} {n : ℕ} {f : Facet} (hT : pure n T) (hf : f∈BoneEuler.allFaces T) :
      f.card ≤ n := by
    obtain ⟨g,hg,hfg⟩ := BoneEuler.all_mem.mp hf
    exact (card_le_card hfg).trans (hT.2 _ hg).le
  have h1 := hle ha hae
  have h2 := hle hb hbe
  rw [← pow_add]
  congr 1
  rw [card_union_of_disjoint (sep.mono (all_in_verts hae) (all_in_verts hbe))]
  omega

theorem reverse_coeff {T : FC} {d : ℕ} (h : pure d T) (j : ℕ) :
    (reverseFaces d T).coeff j = if j≤d then ((faces T (d-j)).card:ℤ) else 0 := by
  simp only [reverseFaces,finsetSum_coeff,coeff_X_pow]
  have heq {f : Facet} (hf : f∈BoneEuler.allFaces T) : f.card≤d := by
    obtain ⟨g,hg,hfg⟩ := BoneEuler.all_mem.mp hf
    exact (card_le_card hfg).trans (h.2 _ hg).le
  by_cases hj : j≤d
  · rw [if_pos hj]
    have eq : ((BoneEuler.allFaces T).filter fun f=>j=d-f.card)=faces T (d-j) := by
      ext f
      rw [mem_filter,BoneEuler.faces_mem]
      by_cases hf : f∈BoneEuler.allFaces T
      · have := heq hf
        simp only [hf,true_and];omega
      · simp [hf]
    simp only [Finset.sum_boole]
    rw [← eq]
  · rw [if_neg hj]
    apply sum_eq_zero
    intro f hf
    have : j≠d-f.card := by omega
    simp [this]

def bd (W : Facet) : FC := W.image (fun i => W.erase i)

theorem bd_subset {W f : Facet} (hf : f∈bd W) : f⊆W := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  exact erase_subset ..

theorem bd_verts_subset (W : Facet) : verts (bd W)⊆W := by
  intro x hx
  obtain ⟨f,hf,hxf⟩ := vertex_mem.mp hx
  exact bd_subset hf hxf

theorem pure_bd {W : Facet} {d : ℕ} (hw : W.card=d+1) : pure d (bd W) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<W.card by omega)
  refine ⟨⟨W.erase i,mem_image.mpr ⟨i,hi,rfl⟩⟩,?_⟩
  intro f hf
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
  rw [card_erase_of_mem hj,hw];omega

theorem bd_all (W : Facet) : BoneEuler.allFaces (bd W)=W.ssubsets := by
  ext g
  rw [BoneEuler.all_mem,mem_ssubsets,ssubset_iff_exists_subset_erase]
  constructor
  · rintro ⟨f,hf,hg⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact ⟨i,hi,hg⟩
  · rintro ⟨i,hi,hg⟩
    exact ⟨W.erase i,mem_image.mpr ⟨i,hi,rfl⟩,hg⟩

theorem bd_faces {W : Facet} {k : ℕ} (hk : k<W.card) : faces (bd W) k=W.powersetCard k := by
  ext f
  rw [BoneEuler.faces_mem,bd_all,mem_ssubsets,mem_powersetCard]
  constructor
  · rintro ⟨hf,hc⟩;exact ⟨hf.le,hc⟩
  · rintro ⟨hf,hc⟩;exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hf,fun eq => by rw [eq] at hc;omega⟩,hc⟩

theorem bd_coeff {W : Facet} {d : ℕ} (hw : W.card=d+1) (j : ℕ) :
    (reverseFaces d (bd W)).coeff j = ((d+1).choose (j+1):ℤ) := by
  rw [reverse_coeff (pure_bd hw)]
  by_cases hj : j≤d
  · rw [if_pos hj,bd_faces (show d-j<W.card by omega),card_powersetCard,hw]
    have h := Nat.choose_symm (show j+1≤d+1 by omega)
    rw [show d+1-(j+1)=d-j by omega] at h
    exact_mod_cast h
  · rw [if_neg hj,Nat.choose_eq_zero_of_lt (by omega)];simp

theorem mul_coeff_two (P Q : ℤ[X]) :
    (P*Q).coeff 2=P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0 := by
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ,add_comm,add_assoc]

def polyFacets (a b : ℕ) : ℤ := (a:ℤ)*b
def polyBones (a b : ℕ) : ℤ := (a:ℤ)*(b.choose 3:ℤ)+(a.choose 2:ℤ)*(b.choose 2:ℤ)+(a.choose 3:ℤ)*b

theorem p_counts {A B : Facet} {a b : ℕ} (ha : A.card=a+1) (hb : B.card=b+1)
    (sep : Disjoint A B) (hd : 2≤a+b) :
    (counts (a+b) (joinF (bd A) (bd B))).1 = polyFacets (a+1) (b+1) ∧
    (counts (a+b) (joinF (bd A) (bd B))).2 = polyBones (a+1) (b+1) := by
  have hs := sep.mono (bd_verts_subset A) (bd_verts_subset B)
  have hp := pure_join (pure_bd ha) (pure_bd hb) hs
  have H := reverse_join (pure_bd ha) (pure_bd hb) hs
  have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) H
  have h2 := congrArg (fun P : ℤ[X] => P.coeff 2) H
  rw [reverse_coeff hp,if_pos (Nat.zero_le _),Nat.sub_zero,BoneEuler.top_faces hp,mul_coeff_zero,
      bd_coeff ha,bd_coeff hb] at h0
  rw [reverse_coeff hp,if_pos hd,mul_coeff_two,bd_coeff ha,bd_coeff ha,bd_coeff ha,
    bd_coeff hb,bd_coeff hb,bd_coeff hb] at h2
  constructor
  · simpa [counts,polyFacets] using h0
  · simpa [counts,polyBones] using h2

theorem choose_three_rat (n : ℕ) :
    (n.choose 3:ℚ)=(n:ℚ)*(n-1)*(n-2)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show (n+1).choose 3=n.choose 2+n.choose 3 from Nat.choose_succ_succ n 2]
    push_cast
    rw [Nat.cast_choose_two,ih]
    ring

/-- Degree-two face coefficients of h polygon joins. -/
theorem polygon_coeffs (P : ℤ[X]) (N : ℤ)
    (c0 : P.coeff 0=N) (c1 : P.coeff 1=N) (c2 : P.coeff 2=1) (h : ℕ) :
    (P^h).coeff 0=N^h ∧ (P^h).coeff 1=(h:ℤ)*N^h ∧
      (P^h).coeff 2=(h.choose 2:ℤ)*N^h+(h:ℤ)*N^(h-1) := by
  induction h with
  | zero => simp [coeff_one]
  | succ h ih =>
    obtain ⟨i0,i1,i2⟩:=ih
    rw [pow_succ,mul_coeff_zero,mul_coeff_one,mul_coeff_two,i0,i1,i2,c0,c1,c2,
      show (h+1).choose 2=h.choose 1+h.choose 2 from Nat.choose_succ_succ h 1,Nat.choose_one_right]
    push_cast
    have H : (h:ℤ)*N^(h-1)*N=h*N^h := by
      cases h with
      | zero => simp
      | succ h => simp only [Nat.add_one_sub_one,pow_succ];ring
    simp only [pow_succ]
    refine ⟨True.intro,?_,?_⟩
    · ring
    · linear_combination H


theorem fresh (W : Facet) : ∃ v : ℕ, v∉W := by
  refine ⟨W.sup id+1,?_⟩
  intro h
  have hh := Finset.le_sup (f:=id) h
  change W.sup id+1≤W.sup id at hh
  omega

theorem stmem {A : FC} {s g : Facet} {v : ℕ} : g∈stellar A s v ↔
    (g∈A ∧ ¬s⊆g) ∨ ∃ f∈A, s⊆f ∧ ∃ i∈s, insert v (f.erase i)=g := by
  simp only [stellar,mem_union,mem_filter,mem_biUnion,mem_image]
  aesop

theorem pure_star {A : FC} {d : ℕ} (ha : pure d A) {s : Facet} {v : ℕ}
    (hs : s.Nonempty) (hv : v∉verts A) : pure d (stellar A s v) := by
  obtain ⟨f,hf⟩ := ha.1
  constructor
  · by_cases h : s⊆f
    · obtain ⟨i,hi⟩ := hs
      exact ⟨_,stmem.mpr (Or.inr ⟨f,hf,h,i,hi,rfl⟩)⟩
    · exact ⟨f,stmem.mpr (Or.inl ⟨hf,h⟩)⟩
  · intro g hg
    rcases stmem.mp hg with ⟨hg,_⟩|⟨f,hf,h,i,hi,rfl⟩
    · exact ha.2 _ hg
    · have hn : v∉f.erase i := fun H => hv (in_verts hf ((erase_subset ..) H))
      rw [card_insert_of_notMem hn,card_erase_of_mem (h hi)]
      have hpos := card_pos.mpr (show f.Nonempty from ⟨_,h hi⟩)
      rw [ha.2 _ hf] at hpos ⊢
      omega

theorem uniform_max {A : FC} {d : ℕ} (ha : pure d A) {a f : Facet}
    (haa : a∈A) (hf : f∈A) (h : a⊆f) : a=f :=
  eq_of_subset_of_card_le h (by rw [ha.2 _ haa,ha.2 _ hf])

theorem star_verts_subset (A : FC) (s : Facet) (v : ℕ) :
    verts (stellar A s v)⊆insert v (verts A) := by
  intro x hx
  obtain ⟨g,hg,hx⟩ := vertex_mem.mp hx
  rcases stmem.mp hg with ⟨hg,_⟩|⟨f,hf,_,i,_,rfl⟩
  · exact mem_insert_of_mem (in_verts hg hx)
  · rcases mem_insert.mp hx with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (in_verts hf ((erase_subset ..) h))

theorem star_join_left (A B : FC) (s : Facet) (v : ℕ)
    (sep : Disjoint s (verts B)) :
    stellar (joinF A B) s v=joinF (stellar A s v) B := by
  have inc {a b : Facet} (hb : b∈B) : s⊆a∪b ↔ s⊆a := by
    constructor
    · intro h i hi
      exact (mem_union.mp (h hi)).resolve_right (fun h' => disjoint_left.mp sep hi (in_verts hb h'))
    · intro h; exact h.trans subset_union_left
  have eq {a b : Facet} (hb : b∈B) {i : ℕ} (hi : i∈s) :
      insert v ((a∪b).erase i)=(insert v (a.erase i))∪b := by
    have hn : i∉b := fun h => disjoint_left.mp sep hi (in_verts hb h)
    ext x
    simp only [mem_insert,mem_erase,mem_union]
    by_cases hx : x=i
    · subst x;simp [hn]
    · tauto
  ext g
  constructor
  · intro hg
    rcases stmem.mp hg with ⟨hg,hn⟩|⟨f,hf,h,i,hi,rfl⟩
    · obtain ⟨a,ha,b,hb,rfl⟩ := jmem.mp hg
      exact jmem.mpr ⟨a,stmem.mpr (Or.inl ⟨ha,fun h => hn ((inc hb).mpr h)⟩),b,hb,rfl⟩
    · obtain ⟨a,ha,b,hb,rfl⟩ := jmem.mp hf
      exact jmem.mpr ⟨_,stmem.mpr (Or.inr ⟨a,ha,(inc hb).mp h,i,hi,rfl⟩),b,hb,(eq hb hi).symm⟩
  · intro hg
    obtain ⟨a,ha,b,hb,rfl⟩ := jmem.mp hg
    rcases stmem.mp ha with ⟨ha,hn⟩|⟨f,hf,h,i,hi,rfl⟩
    · exact stmem.mpr (Or.inl ⟨jmem.mpr ⟨a,ha,b,hb,rfl⟩,fun h => hn ((inc hb).mp h)⟩)
    · exact stmem.mpr (Or.inr ⟨f∪b,jmem.mpr ⟨f,hf,b,hb,rfl⟩,(inc hb).mpr h,i,hi,eq hb hi⟩)

theorem bd_split (W s : Facet) (v : ℕ) (hs : s⊆W) (hv : v∉W) :
    stellar (bd W) s v=joinF (bd s) (bd (insert v (W \ s))) := by
  have eq1 {i : ℕ} (hi : i∈s) : (s.erase i)∪(W\s)=W.erase i := by
    ext x
    simp only [mem_union,mem_erase,mem_sdiff]
    by_cases h : x∈s
    · have hw := hs h;tauto
    · have hx : x≠i := fun H => h (H ▸ hi)
      tauto
  have eq2 {i j : ℕ} (hi : i∈s) (hj : j∈W\s) :
      (s.erase i)∪((insert v (W\s)).erase j)=insert v ((W.erase j).erase i) := by
    have hn : j≠v := fun H => hv (H ▸ (mem_sdiff.mp hj).1)
    have hiW := hs hi
    have hiv : i≠v := fun H => hv (H ▸ hiW)
    ext x
    simp only [mem_union,mem_erase,mem_sdiff,mem_insert]
    by_cases h : x∈s
    · have hw := hs h
      have hx : x≠j := fun H => (mem_sdiff.mp hj).2 (H ▸ h)
      have hxv : x≠v := fun H => hv (H ▸ hw)
      tauto
    · have hxi : x≠i := fun H => h (H ▸ hi)
      by_cases h' : x=v
      · subst x;tauto
      · tauto
  have hvs : v∉W\s := fun H => hv (mem_sdiff.mp H).1
  have subsetE {i : ℕ} : s⊆W.erase i ↔ i∉s := by rw [subset_erase];simp [hs]
  ext g
  constructor
  · intro hg
    rcases stmem.mp hg with ⟨hg,hn⟩|⟨f,hf,h,i,hi,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      have his : i∈s := by by_contra H;exact hn (subsetE.mpr H)
      refine jmem.mpr ⟨s.erase i,mem_image.mpr ⟨i,his,rfl⟩,W\s,?_,eq1 his⟩
      exact mem_image.mpr ⟨v,mem_insert_self ..,erase_insert hvs⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
      have hjs := mem_sdiff.mpr ⟨hj,subsetE.mp h⟩
      exact jmem.mpr ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,_,mem_image.mpr ⟨j,mem_insert_of_mem hjs,rfl⟩,eq2 hi hjs⟩
  · intro hg
    obtain ⟨a,ha,b,hb,rfl⟩ := jmem.mp hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rcases mem_insert.mp hj with rfl|hjs
    · rw [erase_insert hvs,eq1 hi]
      exact stmem.mpr (Or.inl ⟨mem_image.mpr ⟨i,hs hi,rfl⟩,fun H => (subsetE.mp H) hi⟩)
    · rw [eq2 hi hjs]
      exact stmem.mpr (Or.inr ⟨W.erase j,mem_image.mpr ⟨j,(mem_sdiff.mp hjs).1,rfl⟩,
        subsetE.mpr (mem_sdiff.mp hjs).2,i,hi,rfl⟩)

def paste (T : FC) (m : Facet) (S : FC) : FC := T.erase m ∪ S.erase m

structure Patch (d : ℕ) (T : FC) (m : Facet) (S : FC) : Prop where
  full : pure d S
  marked : m∈S
  restrict : ∀ {i}, i∈verts T → i∈verts S → i∈m
  cover : ∀ {a : Facet}, a ⊂ m → ∃ f∈S.erase m, a⊆f
  equivalent : PL T (paste T m S)

theorem paste_vertex {T S : FC} {m : Facet} : verts (paste T m S)⊆verts T∪verts S := by
  intro x hx
  obtain ⟨f,hf,hx⟩ := vertex_mem.mp hx
  rcases mem_union.mp hf with h|h
  · exact mem_union_left _ (in_verts (mem_of_mem_erase h) hx)
  · exact mem_union_right _ (in_verts (mem_of_mem_erase h) hx)

theorem star_union (A B : FC) (s : Facet) (v : ℕ) :
    stellar (A∪B) s v=stellar A s v∪stellar B s v := by
  ext a
  simp only [stmem,mem_union]
  aesop

theorem star_untouched (A : FC) (s : Facet) (v : ℕ) (h : ∀ f∈A, ¬s⊆f) :
    stellar A s v=A := by
  ext f
  rw [stmem]
  constructor
  · rintro (⟨hf,_⟩|⟨g,hg,hs,_⟩)
    · exact hf
    · exact (h _ hg hs).elim
  · intro hf;exact Or.inl ⟨hf,h _ hf⟩

theorem star_erase (A : FC) (m s : Facet) (v : ℕ) (hn : ¬s⊆m) (hv : v∉m) :
    stellar (A.erase m) s v=(stellar A s v).erase m := by
  ext g
  simp only [stmem,mem_erase]
  constructor
  · rintro (⟨⟨hne,hg⟩,hs⟩|⟨f,⟨_,hf⟩,h,i,hi,rfl⟩)
    · exact ⟨hne,Or.inl ⟨hg,hs⟩⟩
    · exact ⟨fun e => hv (e ▸ mem_insert_self v (f.erase i)),Or.inr ⟨f,hf,h,i,hi,rfl⟩⟩
  · rintro ⟨hne,hg⟩
    rcases hg with ⟨hg,hs⟩|⟨f,hf,h,i,hi,rfl⟩
    · exact Or.inl ⟨⟨hne,hg⟩,hs⟩
    · exact Or.inr ⟨f,⟨fun e => hn (e ▸ h),hf⟩,h,i,hi,rfl⟩

theorem patch_next {d : ℕ} {T S : FC} {m s : Facet} {v : ℕ} (hm : m∈T)
    (H : Patch d T m S) (hs : s.Nonempty) (hf : ∃ f∈S, s⊆f)
    (hn : ¬s⊆m) (hvT : v∉verts T) (hvS : v∉verts S) : Patch d T m (stellar S s v) := by
  have hvm : v∉m := fun hv => hvT (in_verts hm hv)
  have hvs : s⊆verts S := by obtain ⟨f,hf,h⟩ := hf; exact h.trans (in_verts hf)
  have outside : ∀ f∈T.erase m, ¬s⊆f := by
    intro f hf hass
    exact hn (fun i hi => H.restrict (in_verts (mem_of_mem_erase hf) (hass hi)) (hvs hi))
  have eq : stellar (paste T m S) s v=paste T m (stellar S s v) := by
    rw [paste,star_union,star_untouched _ _ _ outside,star_erase _ _ _ _ hn hvm];rfl
  refine ⟨pure_star H.full hs hvS,stmem.mpr (Or.inl ⟨H.marked,hn⟩),?_,?_,?_⟩
  · intro i hi h
    rcases mem_insert.mp (star_verts_subset S s v h) with rfl|h
    · exact (hvT hi).elim
    · exact H.restrict hi h
  · intro a ha
    obtain ⟨f,hf,haf⟩ := H.cover ha
    have hsg : ¬s⊆a := fun h => hn (h.trans ha.le)
    by_cases contains : s⊆f
    · obtain ⟨i,hi,hia⟩ := not_subset.mp hsg
      refine ⟨_,mem_erase.mpr ⟨fun e => hvm (e ▸ mem_insert_self v (f.erase i)),
        stmem.mpr (Or.inr ⟨f,mem_of_mem_erase hf,contains,i,hi,rfl⟩)⟩,?_⟩
      exact (subset_erase.mpr ⟨haf,hia⟩).trans (subset_insert ..)
    · exact ⟨f,mem_erase.mpr ⟨(mem_erase.mp hf).1,stmem.mpr (Or.inl ⟨mem_of_mem_erase hf,contains⟩)⟩,haf⟩
  · rw [← eq]
    refine .trans _ _ _ H.equivalent (.rel _ _ (.subdiv _ _ _ hs ?_ ?_))
    · obtain ⟨f,hf,h⟩ := hf
      exact ⟨f,mem_union_right _ (mem_erase.mpr ⟨fun eq => hn (eq ▸ h),hf⟩),h⟩
    · intro f hf h
      rcases mem_union.mp (paste_vertex (in_verts hf h)) with h|h
      · exact hvT h
      · exact hvS h

theorem patch_start {d : ℕ} {T : FC} {m : Facet} {v : ℕ} (hT : pure d T)
    (hm : m∈T) (hne : m.Nonempty) (hv : v∉verts T) :
    Patch d T m (bd (insert v m)) := by
  have hvm : v∉m := fun h => hv (in_verts hm h)
  have hmark : m∈bd (insert v m) := mem_image.mpr ⟨v,mem_insert_self ..,erase_insert hvm⟩
  have erased {i : ℕ} (hi : i∈m) : (insert v m).erase i=insert v (m.erase i) := by
    have hiv : i≠v := fun e => hvm (e ▸ hi)
    ext x; simp only [mem_erase,mem_insert]
    by_cases hx : x=v <;> (try subst x) <;> tauto
  have eq : paste T m (bd (insert v m))=stellar T m v := by
    ext g
    rw [paste,mem_union,stmem]
    constructor
    · rintro (h | h)
      · obtain ⟨hne,hg⟩ := mem_erase.mp h
        exact Or.inl ⟨hg,fun h => hne (uniform_max hT hm hg h).symm⟩
      · obtain ⟨hne,hg⟩ := mem_erase.mp h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
        rcases mem_insert.mp hi with rfl|hi
        · exact (hne (erase_insert hvm)).elim
        · exact Or.inr ⟨m,hm,Subset.rfl,i,hi,(erased hi).symm⟩
    · rintro (⟨hg,hn⟩|⟨f,hf,hs,i,hi,rfl⟩)
      · exact Or.inl (mem_erase.mpr ⟨fun e => hn (e ▸ Subset.rfl),hg⟩)
      · have H := uniform_max hT hm hf hs;subst f
        exact Or.inr (mem_erase.mpr ⟨fun e => hvm (e ▸ mem_insert_self ..),
          mem_image.mpr ⟨i,mem_insert_of_mem hi,erased hi⟩⟩)
  refine ⟨pure_bd (by rw [card_insert_of_notMem hvm,hT.2 _ hm]),hmark,?_,?_,?_⟩
  · intro x hx h
    exact (mem_insert.mp (bd_verts_subset _ h)).resolve_left (fun e => hv (e ▸ hx))
  · intro a ha
    obtain ⟨i,hi,hai⟩ := ssubset_iff_exists_subset_erase.mp ha
    refine ⟨insert v (m.erase i),mem_erase.mpr ⟨fun e => hvm (e ▸ mem_insert_self ..),
      mem_image.mpr ⟨i,mem_insert_of_mem hi,erased hi⟩⟩,hai.trans (subset_insert ..)⟩
  · rw [eq]
    exact .rel _ _ (.subdiv _ _ _ hne ⟨m,hm,Subset.rfl⟩ (fun f hf h => hv (in_verts hf h)))

theorem patch_counts {d : ℕ} {T S : FC} {m : Facet} (hd : 2≤d)
    (hT : pure d T) (hm : m∈T) (H : Patch d T m S) :
    pure d (paste T m S) ∧ PL T (paste T m S) ∧
    (counts d (paste T m S)).1=(counts d T).1+(counts d S).1-2 ∧
    (counts d (paste T m S)).2=(counts d T).2+(counts d S).2-(d.choose 2:ℤ) := by
  have hc := hT.2 _ hm
  have hne : m.Nonempty := card_pos.mp (by omega)
  have dis : Disjoint (T.erase m) (S.erase m) := by
    apply disjoint_left.mpr
    intro f hf hs
    have sub : f⊆m := fun i hi => H.restrict (in_verts (mem_of_mem_erase hf) hi) (in_verts (mem_of_mem_erase hs) hi)
    exact (mem_erase.mp hf).1 (uniform_max hT (mem_of_mem_erase hf) hm sub)
  obtain ⟨a,ha,_⟩ := H.cover (Finset.empty_ssubset.mpr hne)
  refine ⟨⟨⟨a,mem_union_right _ ha⟩,?_⟩,H.equivalent,?_,?_⟩
  · intro f hf
    rcases mem_union.mp hf with h|h
    · exact hT.2 _ (mem_of_mem_erase h)
    · exact H.full.2 _ (mem_of_mem_erase h)
  · have hz := card_union_of_disjoint dis
    rw [card_erase_of_mem hm,card_erase_of_mem H.marked] at hz
    have htp := card_pos.mpr hT.1
    have hsp := card_pos.mpr H.full.1
    change (((T.erase m ∪ S.erase m).card:ℕ):ℤ)=_+_-2
    change (((T.erase m ∪ S.erase m).card:ℕ):ℤ)=(T.card:ℤ)+(S.card:ℤ)-2
    omega
  · let k := d-2
    have hk : k<d := by dsimp [k];omega
    have whole : faces (paste T m S) k=faces T k∪faces S k := by
      ext b
      simp only [BoneEuler.faces_mem,BoneEuler.all_mem,mem_union]
      constructor
      · rintro ⟨⟨f,hf,hb⟩,hc⟩
        rcases mem_union.mp hf with h|h
        · exact Or.inl ⟨⟨f,mem_of_mem_erase h,hb⟩,hc⟩
        · exact Or.inr ⟨⟨f,mem_of_mem_erase h,hb⟩,hc⟩
      · have bridge {b f : Facet} (hf : f∈T∨f∈S) (hb : b⊆f) (card : b.card=k) :
            ∃ g∈paste T m S, b⊆g := by
          by_cases hfm : f=m
          · subst f
            have ne : b≠m := fun h => by rw [h,hc] at card;omega
            obtain ⟨g,hg,hbg⟩ := H.cover (Finset.ssubset_iff_subset_ne.mpr ⟨hb,ne⟩)
            exact ⟨g,mem_union_right _ hg,hbg⟩
          · rcases hf with h|h
            · exact ⟨f,mem_union_left _ (mem_erase.mpr ⟨hfm,h⟩),hb⟩
            · exact ⟨f,mem_union_right _ (mem_erase.mpr ⟨hfm,h⟩),hb⟩
        rintro (⟨⟨f,hf,hb⟩,card⟩|⟨⟨f,hf,hb⟩,card⟩)
        · exact ⟨bridge (Or.inl hf) hb card,card⟩
        · exact ⟨bridge (Or.inr hf) hb card,card⟩
    have meet : faces T k∩faces S k=m.powersetCard k := by
      ext b
      simp only [mem_inter,BoneEuler.faces_mem,mem_powersetCard]
      constructor
      · rintro ⟨⟨hbt,hc⟩,hbs,_⟩
        exact ⟨fun i hi => H.restrict (all_in_verts hbt hi) (all_in_verts hbs hi),hc⟩
      · rintro ⟨hb,card⟩
        exact ⟨⟨BoneEuler.all_mem.mpr ⟨m,hm,hb⟩,card⟩,BoneEuler.all_mem.mpr ⟨m,H.marked,hb⟩,card⟩
    have count := card_union_add_card_inter (faces T k) (faces S k)
    rw [← whole,meet,card_powersetCard,hc,Nat.choose_symm hd] at count
    change ((faces (paste T m S) k).card:ℤ)=((faces T k).card:ℤ)+((faces S k).card:ℤ)-(d.choose 2:ℤ)
    omega

noncomputable def graphPoly (N : ℕ) : ℤ[X] := C (N:ℤ)+C (N:ℤ)*X+X^2

structure Polygon (N : ℕ) (P : FC) : Prop where
  pure : OMA.S_mo_103384.pure 2 P
  edges : P.card=N
  vertices : (verts P).card=N

theorem singletons (A : FC) : faces A 1=(verts A).image singleton := by
  ext g
  rw [BoneEuler.faces_mem,BoneEuler.all_mem,mem_image]
  constructor
  · rintro ⟨⟨f,hf,hg⟩,hc⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    exact ⟨i,in_verts hf (hg (mem_singleton_self i)),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨f,hf,hi⟩ := vertex_mem.mp hi
    exact ⟨⟨f,hf,singleton_subset_iff.mpr hi⟩,card_singleton ..⟩

theorem empty_layer {A : FC} (hn : A.Nonempty) : faces A 0={∅} := by
  ext g
  rw [BoneEuler.faces_mem,mem_singleton]
  obtain ⟨f,hf⟩ := hn
  constructor
  · intro h; exact card_eq_zero.mp h.2
  · rintro rfl; exact ⟨BoneEuler.all_mem.mpr ⟨f,hf,empty_subset _⟩,rfl⟩

theorem graph_coeff (N j : ℕ) :
    (graphPoly N).coeff j = (if j=0 then (N:ℤ) else 0)+(if j=1 then (N:ℤ) else 0)+(if j=2 then (1:ℤ) else 0) := by
  simp only [graphPoly,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow]
  by_cases h : j=1 <;> simp [h,eq_comm]

theorem graph_reverse {N : ℕ} {P : FC} (H : Polygon N P) : reverseFaces 2 P=graphPoly N := by
  ext j
  rw [reverse_coeff H.pure,graph_coeff]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ 2<j by omega) with rfl|rfl|rfl|hj
  · simp [BoneEuler.top_faces H.pure,H.edges]
  · norm_num [singletons,card_image_of_injective _ Finset.singleton_injective,H.vertices]
  · norm_num [empty_layer H.pure.1]
  · simp [show ¬j≤2 by omega,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega]

theorem geom_bd_verts {W : Facet} (hw : 2≤W.card) : verts (bd W)=W := by
  apply Subset.antisymm (bd_verts_subset _)
  intro i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(W.erase i).card by rw [card_erase_of_mem hi];omega)
  exact vertex_mem.mpr ⟨W.erase j,mem_image.mpr ⟨j,(mem_erase.mp hj).2,rfl⟩,mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩⟩

theorem triangle {W : Facet} (hw : W.card=3) : Polygon 3 (bd W) := by
  have hp : pure 2 (bd W) := pure_bd hw
  refine ⟨hp,?_,by rw [geom_bd_verts (by omega),hw]⟩
  rw [← BoneEuler.top_faces hp,bd_faces (by omega),card_powersetCard,hw];decide

theorem edge_star {N : ℕ} {P : FC} (H : Polygon N P) {a : Facet} (ha : a∈P) {v : ℕ}
    (hv : v∉verts P) : Polygon (N+1) (stellar P a v) := by
  have ac := H.pure.2 _ ha
  have an : a.Nonempty := card_pos.mp (by omega)
  have hve {f : Facet} (hf:f∈P) : v∉f := fun h => hv (in_verts hf h)
  have eq : stellar P a v=P.erase a ∪ a.image (fun i => insert v (a.erase i)) := by
    ext g
    rw [stmem,mem_union,mem_erase,mem_image]
    constructor
    · rintro (⟨hg,hn⟩|⟨f,hf,hs,i,hi,rfl⟩)
      · exact Or.inl ⟨fun h => hn (h ▸ Subset.rfl),hg⟩
      · have h := uniform_max H.pure ha hf hs; subst f;exact Or.inr ⟨i,hi,rfl⟩
    · rintro (⟨hn,hg⟩|⟨i,hi,rfl⟩)
      · exact Or.inl ⟨hg,fun h => hn (uniform_max H.pure ha hg h).symm⟩
      · exact Or.inr ⟨a,ha,Subset.rfl,i,hi,rfl⟩
  have inj : Set.InjOn (fun i => insert v (a.erase i)) (↑a : Set ℕ) := by
    intro i hi j hj heq
    change insert v (a.erase i)=insert v (a.erase j) at heq
    by_contra hne
    have hic : i∈insert v (a.erase j) := mem_insert_of_mem (mem_erase.mpr ⟨hne,hi⟩)
    rw [← heq] at hic
    rcases mem_insert.mp hic with hiv|hic
    · exact hve ha (hiv ▸ hi)
    · exact (notMem_erase _ _ hic)
  have dis : Disjoint (P.erase a) (a.image (fun i => insert v (a.erase i))) := by
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact hve (mem_of_mem_erase hf) (mem_insert_self ..)
  have vert : verts (stellar P a v)=insert v (verts P) := by
    apply Subset.antisymm (star_verts_subset ..)
    intro x hx
    rw [eq,vertex_mem]
    rcases mem_insert.mp hx with rfl|hx
    · obtain ⟨i,hi⟩:=an
      exact ⟨_,mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩),mem_insert_self ..⟩
    · obtain ⟨f,hf,hx⟩:=vertex_mem.mp hx
      by_cases he : f=a
      · subst f
        obtain ⟨j,hj⟩:=card_pos.mp (show 0<(a.erase x).card by rw [card_erase_of_mem hx,ac];decide)
        exact ⟨_,mem_union_right _ (mem_image.mpr ⟨j,(mem_erase.mp hj).2,rfl⟩),
          mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hx⟩)⟩
      · exact ⟨f,mem_union_left _ (mem_erase.mpr ⟨he,hf⟩),hx⟩
  refine ⟨pure_star H.pure an hv,?_,?_⟩
  · rw [eq,card_union_of_disjoint dis,card_erase_of_mem ha,card_image_of_injOn inj,ac,H.edges]
    have hp := card_pos.mpr H.pure.1
    rw [H.edges] at hp
    omega
  · rw [vert,card_insert_of_notMem hv,H.vertices]

theorem grow_polygon {d N : ℕ} {T O P : FC} {m F : Facet}
    (hm : m∈T) (poly : Polygon N P) (o : O.Nonempty) (ho : verts O⊆F)
    (sep : Disjoint (verts P) F) (H : Patch d T m (joinF P O)) (a0 : ∃ a∈P, ¬a⊆m)
    (k : ℕ) :
    ∃ Q : FC, Polygon (N+k) Q ∧ Disjoint (verts Q) F ∧ Patch d T m (joinF Q O) ∧ ∃ a∈Q, ¬a⊆m := by
  induction k with
  | zero => exact ⟨P,by simpa using poly,sep,H,a0⟩
  | succ k ih =>
    obtain ⟨Q,hQ,sep,H,a,ha,ham⟩:=ih
    obtain ⟨v,hv⟩:=fresh (verts T∪verts (joinF Q O)∪verts Q∪F)
    have vt : v∉verts T := fun h => hv (by simp [h])
    have vs : v∉verts (joinF Q O) := fun h => hv (by simp [h])
    have vq : v∉verts Q := fun h => hv (by simp [h])
    have vf : v∉F := fun h => hv (by simp [h])
    have an : a.Nonempty := card_pos.mp (by rw [hQ.pure.2 _ ha];decide)
    obtain ⟨b,hb⟩:=o
    have hh := patch_next hm H an ⟨a∪b,jmem.mpr ⟨a,ha,b,hb,rfl⟩,subset_union_left⟩ ham vt vs
    rw [star_join_left _ _ _ _ (sep.mono (in_verts ha) ho)] at hh
    refine ⟨stellar Q a v,edge_star hQ ha vq,?_,hh,?_⟩
    · apply disjoint_left.mpr
      intro x hx h
      rcases mem_insert.mp (star_verts_subset _ _ _ hx) with rfl|hx
      · exact vf h
      · exact disjoint_left.mp sep hx h
    · obtain ⟨i,hi⟩:=an
      exact ⟨insert v (a.erase i),stmem.mpr (Or.inr ⟨a,ha,Subset.rfl,i,hi,rfl⟩),
        fun h => vt (in_verts hm (h (mem_insert_self ..)))⟩

theorem join_swap (A B F : FC) : joinF A (joinF B F)=joinF B (joinF A F) := by
  rw [← join_assoc,join_comm A B,join_assoc]

theorem verts_join_sub (A B : FC) : verts (joinF A B)⊆verts A∪verts B := by
  intro i hi
  obtain ⟨f,hf,hi⟩:=vertex_mem.mp hi
  obtain ⟨a,ha,b,hb,rfl⟩:=jmem.mp hf
  exact (union_subset_union (in_verts ha) (in_verts hb)) hi

theorem subset_with {W : Facet} {w r : ℕ} (hw : w∈W) (hr : r+1≤W.card) :
    ∃ s ⊆ W, w∈s ∧ s.card=r+1 := by
  obtain ⟨b,hb,hc⟩:=Finset.exists_subset_card_eq (show r≤(W.erase w).card by rw [card_erase_of_mem hw];omega)
  have hwb : w∉b := fun H => notMem_erase _ _ (hb H)
  exact ⟨insert w b,insert_subset hw (hb.trans (erase_subset ..)),mem_insert_self ..,by rw [card_insert_of_notMem hwb,hc]⟩

theorem split_patch {d : ℕ} {T A : FC} {m W s : Facet} (hm : m∈T)
    (H : Patch d T m (joinF A (bd W))) (ha : A.Nonempty) (sep : Disjoint (verts A) W)
    (hs : s ⊆ W) (hproper : s.card<W.card) (hsn : s.Nonempty) (hsm : ¬s⊆m) :
    ∃ V : Facet, V.card=W.card-s.card+1 ∧ (∃ w∈V,w∉m) ∧ Disjoint s V ∧
      Disjoint (verts A) V ∧ Patch d T m (joinF A (joinF (bd s) (bd V))) := by
  obtain ⟨v,hv⟩:=fresh (verts T∪verts (joinF A (bd W))∪W∪verts A)
  have ht : v∉verts T := fun h => hv (by simp [h])
  have hvs : v∉verts (joinF A (bd W)) := fun h => hv (by simp [h])
  have hw : v∉W := fun h => hv (by simp [h])
  have hva : v∉verts A := fun h => hv (by simp [h])
  let V := insert v (W\s)
  have hvd : v∉W\s := fun h => hw (mem_sdiff.mp h).1
  have inc : s∈BoneEuler.allFaces (bd W) := by
    rw [bd_all,mem_ssubsets,Finset.ssubset_iff_subset_ne]
    exact ⟨hs,fun he => by rw [he] at hproper;omega⟩
  obtain ⟨b,hb,hsb⟩:=BoneEuler.all_mem.mp inc
  obtain ⟨a,hfa⟩:=ha
  have H' := patch_next hm H hsn ⟨a∪b,jmem.mpr ⟨a,hfa,b,hb,rfl⟩,hsb.trans subset_union_right⟩ hsm ht hvs
  have expr : stellar (joinF A (bd W)) s v=joinF A (joinF (bd s) (bd V)) := by
    rw [join_comm A (bd W),star_join_left _ _ _ _ (sep.symm.mono_left hs),bd_split _ _ _ hs hw,join_comm]
  rw [expr] at H'
  refine ⟨V,by dsimp [V];rw [card_insert_of_notMem hvd,card_sdiff_of_subset hs],
    ⟨v,mem_insert_self ..,fun h => ht (in_verts hm h)⟩,?_,?_,H'⟩
  · apply disjoint_left.mpr
    intro i hi h
    rcases mem_insert.mp h with rfl|h
    · exact hw (hs hi)
    · exact (mem_sdiff.mp h).2 hi
  · apply disjoint_left.mpr
    intro i hi h
    rcases mem_insert.mp h with rfl|h
    · exact hva hi
    · exact disjoint_left.mp sep hi (mem_sdiff.mp h).1

theorem marked_edge {W m : Facet} (hw : 2≤W.card) (out : ∃ w∈W,w∉m) :
    ∃ a∈bd W, ¬a⊆m := by
  obtain ⟨w,hw',hn⟩:=out
  obtain ⟨i,hi⟩:=card_pos.mp (show 0<(W.erase w).card by rw [card_erase_of_mem hw'];omega)
  exact ⟨W.erase i,mem_image.mpr ⟨i,(mem_erase.mp hi).2,rfl⟩,
    fun h => hn (h (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hw'⟩))⟩

theorem peel {d N : ℕ} {T A : FC} {m W : Facet} (hm : m∈T)
    (H : Patch d T m (joinF A (bd W))) (ha : A.Nonempty) (sep : Disjoint (verts A) W)
    (hW : 4≤W.card) (out : ∃ w∈W,w∉m) (hN : 3≤N) :
    ∃ (P : FC) (V : Facet), Polygon N P ∧ V.card=W.card-2 ∧ (∃ w∈V,w∉m) ∧
      Disjoint (verts A) (verts P) ∧ Disjoint (verts (joinF A P)) V ∧
      Patch d T m (joinF (joinF A P) (bd V)) := by
  obtain ⟨w,hw,hno⟩:=out
  obtain ⟨s,hs,hw',hc⟩:=subset_with (r:=2) hw (by omega)
  obtain ⟨V,vc,vo,sv,av,H'⟩:=split_patch hm H ha sep hs (by omega) ⟨w,hw'⟩ (fun sub => hno (sub hw'))
  rw [join_swap] at H'
  let O := joinF A (bd V)
  let F := verts A∪V
  have vo' : (bd V).Nonempty := by obtain ⟨u,hu,_⟩:=vo; exact ⟨V.erase u,mem_image.mpr ⟨u,hu,rfl⟩⟩
  have o : O.Nonempty := by obtain ⟨a,ha⟩:=ha;obtain ⟨b,hb⟩:=vo';exact ⟨a∪b,jmem.mpr ⟨a,ha,b,hb,rfl⟩⟩
  have Ho : verts O⊆F := (verts_join_sub ..).trans (union_subset_union Subset.rfl (bd_verts_subset V))
  have sd : Disjoint (verts (bd s)) F := by
    apply disjoint_left.mpr
    intro i hi hh
    have hsi := bd_verts_subset s hi
    rcases mem_union.mp hh with hi'|hi'
    · exact disjoint_left.mp sep hi' (hs hsi)
    · exact disjoint_left.mp sv hsi hi'
  obtain ⟨P,hp,pf,patch,_⟩:=grow_polygon hm (triangle hc) o Ho sd H'
      (marked_edge (by omega) ⟨w,hw',hno⟩) (N-3)
  rw [show 3+(N-3)=N by omega] at hp
  refine ⟨P,V,hp,by omega,vo,(pf.mono_right subset_union_left).symm,?_,?_⟩
  · apply disjoint_left.mpr
    intro i hi hiv
    rcases mem_union.mp (verts_join_sub _ _ hi) with hi|hi
    · exact disjoint_left.mp av hi hiv
    · exact disjoint_left.mp pf hi (mem_union_right _ hiv)
  · change Patch d T m (joinF P (joinF A (bd V))) at patch
    rwa [join_swap P A,← join_assoc] at patch

noncomputable def suspension (e : ℕ) : ℤ[X] := if e=0 then 1 else C 2+X

theorem bottom_poly {W : Facet} {e : ℕ} (he : e≤1) (hw : W.card=e+1) :
    reverseFaces e (bd W) = suspension e := by
  ext j
  rw [bd_coeff hw]
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · rcases (show j=0 ∨ 0<j by omega) with rfl|hj
    · norm_num [suspension]
    · simp [suspension,coeff_one,Nat.choose_eq_zero_of_lt (show 1<j+1 by omega),show j≠0 by omega]
  · rcases (show j=0 ∨ j=1 ∨ 1<j by omega) with rfl|rfl|hj
    · norm_num [suspension]
    · norm_num [suspension,coeff_C]
    · unfold suspension
      rw [if_neg (by decide : (1:ℕ)≠0),coeff_add,coeff_C,coeff_X,Nat.choose_eq_zero_of_lt (show 2<j+1 by omega)]
      simp [show j≠0 by omega,show (1:ℕ)≠j by omega]

theorem fill_polygons {d N e : ℕ} {T : FC} {m : Facet} (hm : m∈T) (hN : 3≤N) (he : e≤1)
    (k : ℕ) : ∀ (a : ℕ) (A : FC) (W : Facet), pure a A → Disjoint (verts A) W →
      W.card=2*k+e+1 → d=a+(2*k+e) → (∃ w∈W,w∉m) → Patch d T m (joinF A (bd W)) →
      ∃ S, Patch d T m S ∧ reverseFaces d S=reverseFaces a A*(graphPoly N)^k*suspension e := by
  induction k with
  | zero =>
    intro a A W ha sep hw hd out H
    simp only [Nat.mul_zero,zero_add] at hw hd
    refine ⟨_,H,?_⟩
    rw [hd,reverse_join ha (pure_bd hw) (sep.mono_right (bd_verts_subset _)),bottom_poly he hw,pow_zero,mul_one]
  | succ k ih =>
    intro a A W ha sep hw hd out H
    by_cases last : k=0 ∧ e=0
    · obtain ⟨rfl,rfl⟩:=last
      have hW : W.card=3 := by omega
      rw [join_comm A (bd W)] at H
      obtain ⟨P,hP,ps,patch,_⟩:=grow_polygon hm (triangle hW) ha.1 (Subset.rfl : verts A⊆verts A)
        (sep.symm.mono_left (bd_verts_subset _)) H (marked_edge (by omega) out) (N-3)
      rw [show 3+(N-3)=N by omega] at hP
      refine ⟨_,patch,?_⟩
      rw [show d=2+a by omega,reverse_join hP.pure ha ps,graph_reverse hP]
      simp [suspension,mul_comm]
    · obtain ⟨P,V,hP,vc,vo,ap,sep',H'⟩:=peel hm H ha.1 sep (by omega) out hN
      obtain ⟨S,Hs,pol⟩:=ih (a+2) (joinF A P) V (pure_join ha hP.pure ap) sep'
        (by omega) (by omega) vo H'
      refine ⟨S,Hs,?_⟩
      rw [pol,reverse_join ha hP.pure ap,graph_reverse hP,pow_succ]
      ring

def action (d : ℕ) (x y : ℤ) : Prop :=
  ∀ T : FC, pure d T → ∃ V, pure d V ∧ PL T V ∧
    (counts d V).1=(counts d T).1+x ∧ (counts d V).2=(counts d T).2+y

theorem simplex_action (d : ℕ) (hd : 2≤d) :
    action d ((d:ℤ)-1) (d.choose 3) := by
  intro T ht
  obtain ⟨m,hm⟩:=ht.1
  obtain ⟨v,hv⟩:=fresh (verts T)
  have mc := ht.2 _ hm
  have vm : v∉m:=fun H => hv (in_verts hm H)
  have hw : (insert v m).card=d+1 := by rw [card_insert_of_notMem vm,mc]
  have H := patch_start ht hm (card_pos.mp (by omega)) hv
  obtain ⟨hp,he,ha,hb⟩:=patch_counts hd ht hm H
  have c0 := bd_coeff hw 0
  have c2 := bd_coeff hw 2
  rw [reverse_coeff (pure_bd hw),if_pos (Nat.zero_le _),Nat.sub_zero,BoneEuler.top_faces (pure_bd hw)] at c0
  rw [reverse_coeff (pure_bd hw),if_pos hd] at c2
  simp only [Nat.zero_add,Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at c0
  have cb : ((d+1).choose 3:ℤ)=(d.choose 2:ℤ)+(d.choose 3:ℤ) := by exact_mod_cast Nat.choose_succ_succ d 2
  refine ⟨_,hp,he,?_,?_⟩
  · change _=(counts d T).1+((bd (insert v m)).card:ℤ)-2 at ha
    linarith only [ha,c0]
  · change _=(counts d T).2+((faces (bd (insert v m)) (d-2)).card:ℤ)-(d.choose 2:ℤ) at hb
    linarith only [hb,c2,cb]

theorem middle_action (d a b : ℕ) (hd : 2≤d) (hab : d=a+b) (hb : 0<b) :
    action d (polyFacets (a+1) (b+1)-2) (polyBones (a+1) (b+1)-(d.choose 2:ℤ)) := by
  intro T ht
  obtain ⟨m,hm⟩:=ht.1
  obtain ⟨v,hv⟩:=fresh (verts T)
  have mc := ht.2 _ hm
  have vm : v∉m:=fun h => hv (in_verts hm h)
  let W := insert v m
  have hw : W.card=d+1 := by dsimp [W];rw [card_insert_of_notMem vm,mc]
  have hbase : Patch d T m (joinF {∅} (bd W)) := by
    rw [join_unit];exact patch_start ht hm (card_pos.mp (by omega)) hv
  obtain ⟨s,hs,vs,hc⟩:=subset_with (W:=W) (r:=a) (mem_insert_self ..) (by omega)
  obtain ⟨V,vc,_,sv,_,H⟩:=split_patch hm hbase (by simp) (by simp [verts]) hs (by omega) ⟨v,vs⟩ (fun h=>vm (h vs))
  rw [join_unit] at H
  have hvc : V.card=b+1 := by omega
  have pc := p_counts hc hvc sv (show 2≤a+b by omega)
  rw [← hab] at pc
  obtain ⟨hp,he,hx,hy⟩:=patch_counts hd ht hm H
  exact ⟨_,hp,he,by linarith only [hx,pc.1],by linarith only [hy,pc.2]⟩

theorem suspension_values {e : ℕ} (he : e≤1) :
    (suspension e).coeff 0=1+(e:ℤ) ∧ (suspension e).coeff 1=(e:ℤ) ∧ (suspension e).coeff 2=0 := by
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> norm_num [suspension,coeff_one,coeff_C,coeff_X]

theorem polygon_action (h e N : ℕ) (hh : 2≤h) (he : e≤1) (hN : 3≤N) :
    let d:=sizeD h e
    let z:ℤ:=1+(e:ℤ)
    action d (z*(N:ℤ)^h-2)
      ((z*(h.choose 2:ℤ)+(e:ℤ)*h)*(N:ℤ)^h+z*h*(N:ℤ)^(h-1)-incidence h e) := by
  intro d z T ht
  obtain ⟨m,hm⟩:=ht.1
  obtain ⟨v,hv⟩:=fresh (verts T)
  have mc := ht.2 _ hm
  have hd : 2≤d := by dsimp [d,sizeD];omega
  have vm : v∉m:=fun h=>hv (in_verts hm h)
  let W:=insert v m
  have hw : W.card=d+1 := by dsimp [W];rw [card_insert_of_notMem vm,mc]
  have hbase : Patch d T m (joinF {∅} (bd W)) := by
    rw [join_unit];exact patch_start ht hm (card_pos.mp (by omega)) hv
  have unitPure : pure 0 ({∅}:FC) := ⟨by simp,by simp⟩
  obtain ⟨S,H,phi⟩:=fill_polygons hm hN he h 0 {∅} W unitPure (by simp [verts]) hw (by simp [d,sizeD])
      ⟨v,mem_insert_self ..,vm⟩ hbase
  have u : reverseFaces 0 ({∅}:FC)=1 := by simp [reverseFaces,BoneEuler.allFaces]
  rw [u,one_mul] at phi
  obtain ⟨p0,p1,p2⟩:=polygon_coeffs (graphPoly N) (N:ℤ)
    (by norm_num [graph_coeff]) (by norm_num [graph_coeff]) (by norm_num [graph_coeff]) h
  obtain ⟨s0,s1,s2⟩:=suspension_values he
  have ha := congrArg (fun P : ℤ[X]=>P.coeff 0) phi
  have hb := congrArg (fun P : ℤ[X]=>P.coeff 2) phi
  rw [reverse_coeff H.full,if_pos (Nat.zero_le _),Nat.sub_zero,BoneEuler.top_faces H.full,mul_coeff_zero,p0,s0] at ha
  rw [reverse_coeff H.full,if_pos hd,mul_coeff_two,p0,p1,p2,s0,s1,s2] at hb
  obtain ⟨hU,heq,hx,hy⟩:=patch_counts hd ht hm H
  refine ⟨_,hU,heq,?_,?_⟩
  · change _=(counts d T).1+(S.card:ℤ)-2 at hx
    dsimp [z]
    linarith only [ha,hx]
  · change _=(counts d T).2+((faces S (d-2)).card:ℤ)-(d.choose 2:ℤ) at hy
    change _=(counts d T).2+((z*(h.choose 2:ℤ)+(e:ℤ)*h)*(N:ℤ)^h+z*h*(N:ℤ)^(h-1)-(d.choose 2:ℤ))
    dsimp [z]
    linarith only [hb,hy]

theorem central_bones (k e : ℕ) (he : e≤1) :
    polyBones (k+3) (k+3+e)-polyBones (k+2) (k+4+e)=
      (if e=0 then ((k+2).choose 2:ℤ) else ((k:ℤ)+2)^2) ∧
    polyBones (k+2) (k+4+e)-polyBones (k+1) (k+5+e)=
      (if e=0 then 3*((k+2).choose 2:ℤ)+1 else 2*((k:ℤ)+2)^2+2) := by
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> norm_num only [ite_true,ite_false,Nat.zero_ne_one,
      Nat.one_ne_zero,reduceCtorEq,Nat.add_zero] <;> constructor <;>
    apply (Int.cast_injective (α:=ℚ)) <;> push_cast [polyBones] <;>
    simp only [choose_three_rat,Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] <;> ring

theorem geometry : BoneArithmetic.H1 := by
  intro h e N hh he hn
  obtain ⟨k,rfl⟩ : ∃ k,h=k+2 := ⟨h-2,by omega⟩
  let d:=sizeD (k+2) e
  let C:=incidence (k+2) e
  let t : ℤ := (k+2).choose 2
  let z : ℤ := 1+e
  let X : Fin 5 → ℤ := ![(d:ℤ)-1,polyFacets (k+1) (k+5+e)-2,
    polyFacets (k+2) (k+4+e)-2,polyFacets (k+3) (k+3+e)-2,z*(N:ℤ)^(k+2)-2]
  let Y : Fin 5 → ℤ := ![(d.choose 3:ℤ),polyBones (k+1) (k+5+e)-C,
    polyBones (k+2) (k+4+e)-C,polyBones (k+3) (k+3+e)-C,
    (z*t+(e:ℤ)*(k+2:ℕ))*(N:ℤ)^(k+2)+z*(k+2:ℕ)*(N:ℤ)^(k+2-1)-C]
  have hd : 2≤d := by dsimp [d,sizeD];omega
  have low (a b : ℤ) (ha : 1≤a) (hb : 3≤b) : 0<a*b-2 := by
    have H := mul_le_mul_of_nonneg_right ha (show 0≤b by omega)
    linarith
  have mid (a b : ℕ) (ha : 1≤a) (hb : 3≤b) : 0<polyFacets a b-2 :=
    low _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)
  have pos : ∀ i, 0<X i := by
    intro i
    fin_cases i
    · change 0<(d:ℤ)-1;omega
    · exact mid _ _ (by omega) (by omega)
    · exact mid _ _ (by omega) (by omega)
    · exact mid _ _ (by omega) (by omega)
    · change 0<z*(N:ℤ)^(k+2)-2
      apply low _ _ (by dsimp [z];omega)
      have hk : 1≤(N:ℤ)^k := one_le_pow₀ (by omega)
      have hn3 : (3:ℤ)≤N := by exact_mod_cast hn
      rw [pow_add]
      have hm:=mul_le_mul_of_nonneg_right hk (sq_nonneg (N:ℤ))
      nlinarith only [hm,hn3,mul_nonneg (show (0:ℤ)≤(N:ℤ)-3 by omega) (show (0:ℤ)≤N by positivity)]
  have bones := central_bones k e he
  refine ⟨X,Y,pos,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · change (polyFacets (k+3) (k+3+e)-2)-(polyFacets (k+2) (k+4+e)-2)=_
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> simp [polyFacets] <;> ring
  · change (polyBones (k+3) (k+3+e)-C)-(polyBones (k+2) (k+4+e)-C)=_
    rw [show (polyBones (k+3) (k+3+e)-C)-(polyBones (k+2) (k+4+e)-C)=
      polyBones (k+3) (k+3+e)-polyBones (k+2) (k+4+e) by ring,bones.1]
    push_cast;rfl
  · change (polyFacets (k+2) (k+4+e)-2)-(polyFacets (k+1) (k+5+e)-2)=_
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> simp [polyFacets] <;> ring
  · change (polyBones (k+2) (k+4+e)-C)-(polyBones (k+1) (k+5+e)-C)=_
    rw [show (polyBones (k+2) (k+4+e)-C)-(polyBones (k+1) (k+5+e)-C)=
      polyBones (k+2) (k+4+e)-polyBones (k+1) (k+5+e) by ring,bones.2]
    push_cast;rfl
  · intro U hu i
    fin_cases i
    · exact simplex_action d hd U hu
    · have sa:=middle_action d k (k+4+e) hd (by dsimp [d,sizeD];omega) (by omega) U hu
      rw [show k+4+e+1=k+5+e by omega] at sa
      exact sa
    · have sa:=middle_action d (k+1) (k+3+e) hd (by dsimp [d,sizeD];omega) (by omega) U hu
      rw [show k+3+e+1=k+4+e by omega] at sa
      exact sa
    · have sa:=middle_action d (k+2) (k+2+e) hd (by dsimp [d,sizeD];omega) (by omega) U hu
      rw [show k+2+e+1=k+3+e by omega] at sa
      exact sa
    · exact polygon_action (k+2) e N hh he hn U hu

end BoneGeometry

theorem OMA.solution : OMA.S_mo_103384.realization :=
  BoneArithmetic.main BoneGeometry.geometry BoneEuler.even_equations

#print axioms OMA.solution

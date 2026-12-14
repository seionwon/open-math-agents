import OMAReductions.R_mo_491655_R1
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
noncomputable section
private abbrev PS:=PowerSeries
private abbrev Pl:=Polynomial
private abbrev LP:=LaurentPolynomial
private abbrev A0:=OMA.S_mo_491655.a
namespace MO491655H2
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators
abbrev L1:=LP ℤ
abbrev L2:=LP (LP ℤ)
abbrev L3:=LP (LP (LP ℤ))
def ct {R:Type} [CommRing R]:LP R →+ R :=
 (Finsupp.applyAddHom (0:ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
lemma q16 {R:Type} [CommRing R] (f:LP R):ct f=f.coeff 0:=rfl
lemma q4 {R:Type} [CommRing R] (f:LP R) (r:R) :
  ct (f*C r)=ct f*r:=by
 rw[← single_eq_C]
 exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _
lemma q10 {R:Type} [CommRing R] (r:R) (f:LP R) :
  ct (C r*f)=r*ct f:=by
 rw[mul_comm,q4,mul_comm]
lemma q9 {R:Type} [CommRing R] (n i:ℕ) :
  (((1+T 1:LP R)^n).coeff (i:ℤ))=(n.choose i:R):=by
 let q:Pl R:=(1+Polynomial.X)^n
 have h:(Polynomial.toLaurent q:LP R)=(1+T 1)^n:=by simp[q]
 rw[← h,coeff_toLaurent]
 change (Finsupp.mapDomain (Nat.castEmbedding:ℕ ↪ ℤ) q.toFinsupp.coeff) (Nat.castEmbedding i)=_
 rw[Finsupp.mapDomain_apply Nat.castEmbedding.injective]
 exact Polynomial.coeff_one_add_X_pow R n i
lemma q13 {R:Type} [CommRing R] (f:LP R) (r:R) (i:ℕ) :
  ct (f*(C r*T (-(i:ℤ))))=f.coeff i*r:=by
 rw[← single_eq_C_mul_T,q16,AddMonoidAlgebra.coeff_mul_single_apply]
 simp
def q1 {R:Type} [CommRing R] (u:R):LP R :=
 (1+T 1)*(1+C u*T (-1))
lemma q17 {R:Type} [CommRing R] (u:R) (n:ℕ) :
  ct ((q1 u)^n)=∑ i∈range (n+1),(n.choose i:R)^2*u^i:=by
 classical
 dsimp only[q1]
 rw[mul_pow,add_comm (1:LP R) (C u*T (-1)),add_pow (C u*T (-1)) 1,mul_sum,map_sum]
 apply sum_congr rfl
 intro i _
 simp only[mul_pow,T_pow,mul_neg_one,one_pow,mul_one]
 have hc:((n.choose i:ℕ):LP R)=C (n.choose i:R):=by simp
 rw[hc]
 rw[show C u^i*T (-(i:ℤ))*C (n.choose i:R) =
   C (u^i*(n.choose i:R))*T (-(i:ℤ)) by rw[map_mul,map_pow];ring,
  q13,q9]
 ring
lemma q24 {R:Type} [CommRing R] (i j:ℕ) :
  ct ((1+T 1:LP R)^i*(1+T (-1))^j)=((i+j).choose i:R):=by
 have hm:(1+T (-1):LP R)=(1+T 1)*T (-1):=by
  rw[add_mul,one_mul,← T_add]
  norm_num [T_zero,add_comm]
 rw[hm,mul_pow,T_pow,mul_neg_one,← mul_assoc,← pow_add]
 have hh:=q13 (R:=R) ((1+T 1)^(i+j)) 1 j
 simp only[map_one,one_mul,mul_one] at hh
 rw[hh,q9,Nat.choose_symm_add (a:=i) (b:=j)]
def zp:L1:=2*(1+T 1)
def zm:L1:=2*(1+T (-1))
def lam:L3:=q1 (C zp)*C (q1 zm)
def period:L3 →+ ℤ:=ct.comp (ct.comp ct)
lemma q19 {R:Type} [CommRing R] (c:ℕ) (u:LP R) :
  ct ((c:LP R)*u)=(c:R)*ct u:=by
 rw[show (c:LP R)=C (c:R) by simp,q10]
lemma q23 (n:ℕ) :
  ct (lam^n)=∑ i∈range (n+1),C ((n.choose i:L1)^2*zp^i)*(q1 zm)^n:=by
 dsimp only[lam]
 rw[mul_pow (q1 (C zp)) (C (q1 zm)) n,← map_pow,q4,q17,sum_mul]
 apply sum_congr rfl
 intro i _
 simp
lemma period_eq (n:ℕ):period (lam^n)=A0 n:=by
 change ct (ct (ct (lam^n)))=_
 rw[q23,map_sum,map_sum,A0]
 apply sum_congr rfl
 intro i _
 rw[q10,q17,mul_sum,map_sum]
 apply sum_congr rfl
 intro j _
 let c:=n.choose i^2*n.choose j^2*2^(i+j)
 have hm:((n.choose i:L1)^2*zp^i)*((n.choose j:L1)^2*zm^j) =
   (c:L1)*((1+T 1)^i*(1+T (-1))^j):=by
  simp only[c,zp,zm,mul_pow,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring
 rw[hm,q19,q24]
 simp only[c,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 ring
def q5 {R:Type} [CommRing R] :
  LP (LP R) ≃+* LP (LP R) :=
 (AddMonoidAlgebra.curryRingEquiv (R:=R) (M:=ℤ) (N:=ℤ)).symm.trans
  ((AddMonoidAlgebra.domCongr R R (AddEquiv.prodComm:(ℤ × ℤ) ≃+ (ℤ × ℤ))).toRingEquiv.trans
   AddMonoidAlgebra.curryRingEquiv)
lemma q2 {R:Type} [CommRing R] (i j:ℤ) (v:R) :
  q5 (single i (single j v))=single j (single i v):=by
 simp[q5,-single_eq_C_mul_T]
lemma q22 {R:Type} [CommRing R] (f:LP (LP R)) (i j:ℤ) :
  (((q5 f).coeff i).coeff j)=(f.coeff j).coeff i:=by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=>simp
 | add a b ha hb=>simp[ha,hb]
 | single a u =>
  induction u using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add g h hg hh =>
   simpa only [AddMonoidAlgebra.single_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using congrArg₂ (·+·) hg hh
  | single b r =>
   rw[q2]
   simp only[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
   by_cases bi:b=i<;>by_cases aj:a=j <;>
    simp[bi,aj,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single]
lemma swap_T {R:Type} [CommRing R] (i:ℤ) :
  q5 (T i:LP (LP R))=C (T i):=by
 change q5 (single i (single 0 1))=single 0 (single i 1)
 exact q2 ..
lemma swap_CT {R:Type} [CommRing R] (i:ℤ) :
  q5 (C (T i):LP (LP R))=T i:=by
 change q5 (single 0 (single i 1))=single i (single 0 1)
 exact q2 ..
lemma swap_CC {R:Type} [CommRing R] (r:R):q5 (C (C r))=C (C r) :=
 q2 0 0 r
def q3:L3 →+* L3:=AddMonoidAlgebra.mapRingHom ℤ q5.toRingHom
lemma inner_C (f:L2):q3 (C f)=C (q5 f):=AddMonoidAlgebra.mapRingHom_single ..
lemma inner_T (i:ℤ):q3 (T i)=T i:=by
 simp[q3,T,-single_eq_C_mul_T]
def q7:L3 →+* L3:=q5.toRingHom.comp q3
lemma q8 (f:L3):period (q7 f)=period f:=by
 change ((((q5 (q3 f)).coeff 0).coeff 0).coeff 0)=_
 rw[q22]
 change (((AddMonoidAlgebra.mapRingHom ℤ q5.toRingHom f).coeff 0).coeff 0).coeff 0=_
 rw[AddMonoidAlgebra.coeff_mapRingHom]
 exact q22 _ _ _
def tri {R:Type} [CommRing R] (a b c:R):LP R :=
 C a+(C b*T 1+C c*T (-1))
lemma ct_mono {R:Type} [CommRing R] (r:R) (v:ℤ) :
  ct (C r*T v)=if v=0 then r else 0:=by
 rw[← single_eq_C_mul_T,q16]
 exact Finsupp.single_apply
lemma q14 {R:Type} [CommRing R] (b c:R) (m i:ℕ) (hi:i≤ m) :
  ct ((C b*T 1)^i*(C c*T (-1))^(m - i)*(m.choose i:LP R)) =
  if 2*i=m then (m.choose i:R)*(b*c)^i else 0:=by
 have hc:((m.choose i:ℕ):LP R)=C (m.choose i:R):=by simp
 have z:((m - i:ℕ):ℤ)=(m:ℤ) - i:=Nat.cast_sub hi
 rw[hc]
 have he:(C b*T 1)^i*(C c*T (-1))^(m - i)*C (m.choose i:R) =
   C ((m.choose i:R)*b^i*c^(m - i))*T ((i:ℤ) - (m - i:ℕ)):=by
  simp only[mul_pow,T_pow,mul_one,mul_neg_one,T_sub,map_mul,map_pow]
  ring
 rw[he,ct_mono]
 by_cases hm : 2*i=m
 ·have hzero:(i:ℤ) - (m - i:ℕ)=0:=by omega
  rw[if_pos hzero,if_pos hm,show m - i=i by omega,mul_pow]
  ring
 ·rw[if_neg (by omega),if_neg hm]
lemma sided {R:Type} [CommRing R] (b c:R) (m:ℕ) :
  ct ((C b*T 1+C c*T (-1))^m) =
   if 2*(m / 2)=m then (m.choose (m / 2):R)*(b*c)^(m / 2) else 0:=by
 rw[add_pow,map_sum,sum_eq_single (m / 2)]
 ·exact q14 _ _ _ _ (Nat.div_le_self _ _)
 ·intro i hi hne
  rw[q14 _ _ _ _ (by simpa using hi),if_neg (by omega)]
 ·simp[Nat.lt_succ_of_le (Nat.div_le_self m 2)]
lemma tri_ct {R:Type} [CommRing R] (a b c:R) (n:ℕ) :
  ct ((tri a b c)^n) =
   ∑ j∈range (n / 2+1),(n.choose (2*j):R)*(Nat.centralBinom j:R)*(b*c)^j*a^(n - 2*j):=by
 dsimp only[tri]
 rw[add_comm,add_pow,map_sum]
 let f (m:ℕ):R :=
  (if 2*(m / 2)=m then (m.choose (m / 2):R)*(b*c)^(m / 2) else 0)*a^(n - m)*(n.choose m:R)
 trans ∑ m∈range (n+1),f m
 ·apply sum_congr rfl
  intro m _
  have hc:((n.choose m:ℕ):LP R)=C (n.choose m:R):=by simp
  rw[hc,q4,← map_pow,q4,sided]
 ·symm
  apply Finset.sum_bij_ne_zero (fun j _ _=>2*j)
  ·intro j hj _;simp only[mem_range] at *;omega
  ·intro i _ _ j _ _ e;omega
  ·intro m hm hn
   have he : 2*(m / 2)=m:=by
    by_contra h
    simp[f,h] at hn
   exact ⟨m / 2,by simp only[mem_range] at *;omega,by
    intro h
    apply hn
    simp only[f,if_pos he]
    rw[← he] at *
    simp only[Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at *
    simpa [Nat.centralBinom,mul_assoc,mul_comm,mul_left_comm] using h,he⟩
  ·intro j _ _
   dsimp[f]
   simp[Nat.centralBinom,mul_comm,mul_left_comm]
def xU:L2:=(1+T 1)*(1+2*T (-1))
def xV:L2:=(1+T 1)*2*T (-1)
def yU:L2:=C ((1+T 1)*(1+2*T (-1)))
def yV:L2:=C ((1+T 1)*2*T (-1))
def midL:L2:=xU*yU+xV*yV - 1
def q12:L2:=xV*yU
def lowL:L2:=xU*yV
def deltaL:L2:=midL^2 - 4*q12*lowL
lemma q21 {R:Type} [CommRing R] (a b d e:R) :
  (C a+C b*T 1)*(C d+C e*T (-1)) - 1 =
   tri (a*d+b*e - 1) (b*d) (a*e):=by
 have h:(T 1:LP R)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
 have hb:C b*T 1*(C e*T (-1))=C b*C e:=by
  calc
   _=C b*C e*(T 1*T (-1)):=by ring
   _=_:=by rw[h,mul_one]
 rw[add_mul,mul_add,mul_add,hb]
 simp only[tri,map_sub,map_add,map_mul,map_one]
 ring
lemma q18:q7 (lam - 1)=tri midL q12 lowL:=by
 have hrot:q7 (lam - 1)=(C xU+C xV*T 1)*(C yU+C yV*T (-1)) - 1:=by
  simp only[q7,RingHom.comp_apply,lam,map_sub,map_mul,map_one,q1,map_add,inner_C,inner_T,zp,zm,map_ofNat,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,swap_T,swap_CT,swap_CC,xU,xV,yU,yV]
  ring
 rw[hrot,q21]
 rfl
lemma q15 {p:ℕ} [Fact p.Prime] {R:Type} [CommRing R] [Algebra (ZMod p) R]
  (m:ℕ) (hm : 2*m+1=p) (a b c:R) :
  ct ((tri a b c)^(p - 1))=(a^2 - 4*b*c)^m:=by
 rw[tri_ct,show p - 1=2*m by omega]
 simp only[Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
 rw[show a^2 - 4*b*c=(-4*(b*c))+a^2 by ring,add_pow]
 apply sum_congr rfl
 intro j hj
 have hjm:j≤ m:=by simpa using hj
 have ht:=congrArg (algebraMap (ZMod p) R) (OMA.R_mo_491655_R1.choose_top (p:=p) (2*j) (by omega))
 have hc:=congrArg (algebraMap (ZMod p) R) (OMA.R_mo_491655_R1.central_half m hm j hjm)
 rw[show p - 1=2*m by omega] at ht
 simp only[map_natCast,map_mul,map_pow,map_neg,map_one,map_ofNat,pow_mul,neg_one_sq,one_pow] at ht hc
 rw[ht,hc,show 2*m - 2*j=2*(m - j) by omega,pow_mul,mul_pow]
 ring
lemma q11 {p:ℕ} [Fact p.Prime] {R:Type} [CommRing R] [Algebra (ZMod p) R]
  (m:ℕ) (hm : 2*m+1=p) (a b c:R) :
  ct ((tri a b c)^(p - 2))=a*(a^2 - 4*b*c)^(m - 1):=by
 have hp:=(Fact.out:p.Prime).two_le
 have hh:(p - 2) / 2=m - 1:=by omega
 rw[tri_ct,hh,show a^2 - 4*b*c=(-4*(b*c))+a^2 by ring,add_pow,mul_sum]
 apply sum_congr rfl
 intro j hj
 have hjm:j < m:=by simp only[mem_range] at hj;omega
 have ht:=congrArg (algebraMap (ZMod p) R) (OMA.R_mo_491655_R1.choose_second (p:=p) (2*j) (by omega))
 have hc:=congrArg (algebraMap (ZMod p) R) (OMA.R_mo_491655_R1.central_lower m hm j hjm)
 simp only[map_natCast,map_pow,map_neg,map_one,map_ofNat,map_mul,map_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,pow_mul,neg_one_sq,one_pow,one_mul] at ht hc
 rw[ht,hc,show p - 2 - 2*j=2*(m - 1 - j)+1 by omega,pow_succ,pow_mul,mul_pow]
 ring
def Lmap {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) :
  LP R →+* LP S :=
 AddMonoidAlgebra.mapRingHom ℤ f
lemma q20 {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (v:LP R) :
  ct (Lmap f v)=f (ct v):=AddMonoidAlgebra.coeff_mapRingHom ..
lemma map_tri {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (a b c:R) :
  Lmap f (tri a b c)=tri (f a) (f b) (f c):=by
 have hc (v:R):Lmap f (C v)=C (f v):=AddMonoidAlgebra.mapRingHom_single ..
 have ht (i:ℤ):Lmap f (T i)=T i:=by simp[Lmap,T,-single_eq_C_mul_T]
 simp[tri,map_add,map_mul,hc,ht]
def red2 (p:ℕ):L2 →+* LP (LP (ZMod p)) :=
 Lmap (Lmap (Int.castRingHom _))
lemma q0 (p:ℕ) (v:L2) :
  ct (ct (red2 p v))=((ct (ct v):ℤ):ZMod p):=by
 dsimp only[red2];rw[q20,q20];rfl
lemma q6 (p:ℕ) (n:ℕ) :
  ((A0 n:ℤ):ZMod p) =
   ct (ct (ct ((tri (red2 p midL) (red2 p q12) (red2 p lowL)+1)^n))):=by
 rw[← period_eq,← q8,map_pow]
 have he:q7 lam=tri midL q12 lowL+1:=by
  have hh:=q18
  rw[map_sub,map_one] at hh
  linear_combination hh
 rw[he]
 let v:=(tri midL q12 lowL+1)^n
 change ((ct (ct (ct v)):ℤ):ZMod p)=_
 rw[← q0,← q20 (red2 p) v]
 simp only[v,map_pow,map_add,map_one,map_tri]
theorem weighted_bridge (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
  (∑ n∈range p,(8*(n:ℤ)+5)*A0 n:ℤ) ≡
   -3*(((deltaL^m).coeff 0).coeff 0) - 8*(((midL*deltaL^(m - 1)).coeff 0).coeff 0)
    [ZMOD (p:ℤ)]:=by
 apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
 push_cast
 let R:=LP (LP (LP (ZMod p)))
 let U:R:=tri (red2 p midL) (red2 p q12) (red2 p lowL)
 let eval:=Polynomial.eval₂RingHom (algebraMap (ZMod p) R) (U+1)
 let ctt:R →+ ZMod p:=ct.comp (ct.comp ct)
 have ex:eval Polynomial.X=U+1:=Polynomial.eval₂_X ..
 have hu:U+1 - 1=U:=by abel
 have eq:=congrArg eval (OMA.R_mo_491655_R1.geom_weighted p)
 change eval _=eval _ at eq
 simp only[map_sum,map_mul,map_add,map_natCast,map_ofNat,map_sub,map_one,map_neg,map_pow,ex,hu] at eq
 have transfer (n:ℕ) :
   ctt ((8*(n:R)+5)*(U+1)^n) =
    (8*(n:ZMod p)+5)*(A0 n:ZMod p):=by
  have hct:(A0 n:ZMod p)=ctt ((U+1)^n):=q6 p n
  rw[hct]
  have hs:=ctt.map_nsmul (8*n+5) ((U+1)^n)
  simpa only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hs
 have hw:=congrArg ctt eq
 simp only[map_sum,transfer,map_sub] at hw
 have sz (k:ℤ) (v:R):ctt ((k:R)*v)=(k:ZMod p)*ctt v:=by
  simpa only [zsmul_eq_mul] using ctt.map_zsmul k v
 have top:ctt (U^(p - 1))=((ct (ct (deltaL^m)):ℤ):ZMod p):=by
  change ct (ct (ct ((tri _ _ _)^(p - 1))))=_
  rw[q15 m hm,← q0]
  simp[deltaL,map_ofNat]
 have lower:ctt (U^(p - 2))=((ct (ct (midL*deltaL^(m - 1))):ℤ):ZMod p):=by
  change ct (ct (ct ((tri _ _ _)^(p - 2))))=_
  rw[q11 m hm,← q0]
  simp[deltaL,map_ofNat]
 have s3:=sz (-3) (U^(p - 1))
 have s8:=sz 8 (U^(p - 2))
 norm_num only [Int.cast_neg,Int.cast_ofNat] at s3 s8
 rw[s3,s8,top,lower] at hw
 exact hw
theorem unweighted_bridge (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
  (∑ n∈range p,A0 n:ℤ) ≡
   (((deltaL^m).coeff 0).coeff 0) [ZMOD (p:ℤ)]:=by
 apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
 push_cast
 let R:=LP (LP (LP (ZMod p)))
 let U:R:=tri (red2 p midL) (red2 p q12) (red2 p lowL)
 let ctt:R →+ ZMod p:=ct.comp (ct.comp ct)
 have hx:(Polynomial.X:Pl (ZMod p)) - 1≠0:=by
  simpa using Polynomial.X_sub_C_ne_zero (1:ZMod p)
 have hg:(∑ n∈range p,(Polynomial.X:Pl (ZMod p))^n)=(Polynomial.X - 1)^(p - 1):=by
  apply mul_right_cancel₀ hx
  have hp:=(Fact.out:p.Prime).two_le
  rw[geom_sum_mul,← pow_succ,show p - 1+1=p by omega,sub_pow_char,one_pow]
 let eval:=Polynomial.eval₂RingHom (algebraMap (ZMod p) R) (U+1)
 have ex:eval Polynomial.X=U+1:=Polynomial.eval₂_X ..
 have hu:U+1 - 1=U:=by abel
 have eq:=congrArg (fun q=>ctt (eval q)) hg
 simp only[map_sum,map_pow,map_sub,map_one,ex,hu] at eq
 have tr:∀ n∈range p,ctt ((U+1)^n)=(A0 n:ZMod p) :=
  fun n _=>(q6 p n).symm
 rw[sum_congr rfl tr] at eq
 rw[eq]
 change ct (ct (ct ((tri _ _ _)^(p - 1))))=((ct (ct (deltaL^m)):ℤ):ZMod p)
 rw[q15 m hm,← q0]
 simp[deltaL,map_ofNat]
lemma small_p3 :
  (∑ n∈range 3,(8*(n:ℤ)+5)*A0 n) ≡ 0 [ZMOD (3:ℤ)]:=by
 decide
lemma small_p7 :
  (∑ n∈range 7,(8*(n:ℤ)+5)*A0 n) ≡ 0 [ZMOD (7:ℤ)]:=by
 decide
end MO491655H2

namespace MO491655H2_A
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators
abbrev L1:=LP ℤ
abbrev L2:=LP (LP ℤ)
abbrev L3:=LP (LP (LP ℤ))
def ct {R:Type} [CommRing R]:LP R →+ R :=
 (Finsupp.applyAddHom (0:ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
def period:L3 →+ ℤ:=ct.comp (ct.comp ct)
def r36 {R:Type} [CommRing R] (u:R):LP R :=
 (1+T 1)*(1+C u*T (-1))
def zp:L1:=2*(1+T 1)
def zm:L1:=2*(1+T (-1))
def lam:L3:=r36 (C zp)*C (r36 zm)
def r21 {R:Type} [CommRing R]:LP R →+ LP R where
 toFun f:=AddMonoidAlgebra.coeffAddEquiv.symm
  (Finsupp.onFinset (AddMonoidAlgebra.coeffAddEquiv f).support
   (fun i=>(i:R)*f.coeff i) (fun i hi=>by
    by_contra h
    have h0:f.coeff i=0:=by
     simpa [Finsupp.mem_support_iff] using h
    exact hi (by simp[h0])))
 map_zero':=by ext i;simp
 map_add' f g:=by ext i;simp[AddMonoidAlgebra.coeff_add,mul_add]
lemma r50 {R:Type} [CommRing R] (f:LP R) (i:ℤ) :
  (r21 f).coeff i=(i:R)*f.coeff i:=by
 change (AddMonoidAlgebra.coeffAddEquiv (r21 f)) i=_
 simp[r21]
lemma r12 {R:Type} [CommRing R] (i:ℤ) (r:R) :
  r21 (single i r)=single i ((i:R)*r):=by
 ext j
 simp only[r50,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
 split_ifs with h
 ·subst h;rfl
 ·simp
lemma r56 {R:Type} [CommRing R] (f:LP R):ct (r21 f)=0:=by
 change (r21 f).coeff 0=0
 simp[r50]
lemma r44 {R:Type} [CommRing R] (f g:LP R) :
  r21 (f*g)=r21 f*g+f*r21 g:=by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=>simp
 | add a b ha hb=>simp only[add_mul,map_add,ha,hb];ring
 | single i r =>
  induction g using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add a b ha hb=>simp only[mul_add,map_add,ha,hb];ring
  | single j s =>
   simp only[single_mul_single,r12,Int.cast_add]
   rw[← single_add]
   congr 1
   ring
def r18 {R:Type} [CommRing R] (D:R →+ R):LP R →+ LP R where
 toFun f:=AddMonoidAlgebra.coeffAddEquiv.symm
  (Finsupp.mapRange D D.map_zero (AddMonoidAlgebra.coeffAddEquiv f))
 map_zero':=by ext i;simp
 map_add' f g:=by ext i;simp
lemma r40 {R:Type} [CommRing R] (D:R →+ R) (f:LP R) (i:ℤ) :
  (r18 D f).coeff i=D (f.coeff i):=by
 change (AddMonoidAlgebra.coeffAddEquiv (r18 D f)) i=_
 simp[r18]
lemma r9 {R:Type} [CommRing R] (D:R →+ R) (i:ℤ) (r:R) :
  r18 D (single i r)=single i (D r):=by
 ext j
 simp only[r40,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
 split_ifs<;>simp
lemma r43 {R:Type} [CommRing R] (D:R →+ R) (f:LP R) :
  ct (r18 D f)=D (ct f):=r40 D f 0
lemma r38 {R:Type} [CommRing R] (D:R →+ R)
  (hD:∀ a b:R,D (a*b)=D a*b+a*D b) (f g:LP R) :
  r18 D (f*g)=r18 D f*g+f*r18 D g:=by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=>simp
 | add a b ha hb=>simp only[add_mul,map_add,ha,hb];ring
 | single i r =>
  induction g using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add a b ha hb=>simp only[mul_add,map_add,ha,hb];ring
  | single j s =>
   simp only[single_mul_single,r9,hD,single_add]
def thX:L3 →+ L3:=r21
def thY:L3 →+ L3:=r18 r21
def thZ:L3 →+ L3:=r18 (r18 r21)
lemma r81 (f:L3):period (thX f)=0:=by
 change ct (ct (ct (r21 f)))=0
 rw[r56,map_zero,map_zero]
lemma r79 (f:L3):period (thY f)=0:=by
 change ct (ct (ct (r18 r21 f)))=0
 rw[r43,r56,map_zero]
lemma r84 (f:L3):period (thZ f)=0:=by
 change ct (ct (ct (r18 (r18 r21) f)))=0
 rw[r43,r43,r56]
lemma r67 (f g:L3):thX (f*g)=thX f*g+f*thX g:=r44 f g
lemma r69 (f g:L3):thY (f*g)=thY f*g+f*thY g:=r38 _ r44 f g
lemma r64 (f g:L3):thZ (f*g)=thZ f*g+f*thZ g :=
 r38 _ (r38 _ r44) f g
lemma r93 {R:Type} [CommRing R] (D:R →+ R)
  (hD:∀ a b:R,D (a*b)=D a*b+a*D b) (g:R) :
  ∀ n:ℕ,D (g^n)=(n:R)*D g*g^(n - 1)
 | 0=>by
  have h1:D 1=0:=by
   have h:=hD 1 1
   simp only[mul_one,one_mul] at h
   linear_combination -h
  simp[h1]
 | n+1=>by
  rw[pow_succ,hD,r93 D hD g n]
  cases n with
  | zero=>simp
  | succ k =>
   simp only[Nat.succ_sub_one,Nat.cast_add,Nat.cast_one]
   rw[pow_succ g k]
   ring
lemma r39 {R:Type} [CommRing R] (D:R →+ R)
  (hD:∀ a b:R,D (a*b)=D a*b+a*D b) (u g:R) (n:ℕ) (hn : 1≤ n) :
  D (u*g^n)=(D u*g+(n:R)*u*D g)*g^(n - 1):=by
 rw[hD,r93 D hD g n]
 have hgn:g^n=g*g^(n - 1):=by
  conv_lhs=>rw[← Nat.sub_add_cancel hn,pow_succ']
 rw[hgn]
 ring
abbrev P1:=List (ℤ × ℤ)
abbrev P2:=List (ℤ × P1)
abbrev P3:=List (ℤ × P2)
abbrev r23:=List (ℤ × ℤ × ℤ × ℤ)
def r24:P1→ L1
 | []=>0
 | (k,c) :: rs=>single k c+r24 rs
def r22:P2→ L2
 | []=>0
 | (j,p1) :: rs=>single j (r24 p1)+r22 rs
def r5:P3→ L3
 | []=>0
 | (i,p2) :: rs=>single i (r22 p2)+r5 rs
def r30:P1→ ℤ→ ℤ
 | [],_=>0
 | (k,c) :: rs,d=>if k == d then c+r30 rs d else r30 rs d
def r31:P2→ ℤ→ ℤ→ ℤ
 | [],_,_=>0
 | (j,p1) :: rs,b,d=>if j == b then r30 p1 d+r31 rs b d else r31 rs b d
def r11:P3→ ℤ→ ℤ→ ℤ→ ℤ
 | [],_,_,_=>0
 | (i,p2) :: rs,a,b,d=>if i == a then r31 p2 b d+r11 rs a b d else r11 rs a b d
lemma r13 (u v:L3) (a b d:ℤ) :
  (((u+v).coeff a).coeff b).coeff d =
   (((u.coeff a).coeff b).coeff d)+(((v.coeff a).coeff b).coeff d):=by
 simp only[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
lemma r34 (u v:L3) (a b d:ℤ) :
  (((u - v).coeff a).coeff b).coeff d =
   (((u.coeff a).coeff b).coeff d) - (((v.coeff a).coeff b).coeff d):=by
 simp only[AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
lemma r70 (p:P1) (d:ℤ):(r24 p).coeff d=r30 p d:=by
 induction p with
 | nil=>simp[r24,r30]
 | cons t rs ih =>
  rcases t with ⟨k,c⟩
  simp only[r24,r30,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ih]
  by_cases h:k=d
  ·subst h;simp
  ·simp[h]
lemma r68 (p:P2) (b d:ℤ):((r22 p).coeff b).coeff d=r31 p b d:=by
 induction p with
 | nil=>simp[r22,r31]
 | cons t rs ih =>
  rcases t with ⟨j,p1⟩
  simp only[r22,r31,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ih]
  by_cases h:j=b
  ·subst h;simp[r70]
  ·simp[h]
lemma r14 (p:P3) (a b d:ℤ) :
  (((r5 p).coeff a).coeff b).coeff d=r11 p a b d:=by
 induction p with
 | nil=>simp[r5,r11]
 | cons t rs ih =>
  rcases t with ⟨i,p2⟩
  simp only[r5,r11,r13,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ih]
  by_cases h:i=a
  ·subst h;simp[r68]
  ·simp[h]
def mon3 (i j k:ℤ):L3:=single i (single j (single k 1))
lemma r60 (c:ℤ):(c:L3)=single 0 (single 0 (single 0 c)):=by
 rw[single_eq_C,single_eq_C,single_eq_C];simp
lemma r41 (c i j k:ℤ) :
  (c:L3)*mon3 i j k=single i (single j (single k c)):=by
 rw[r60,mon3,single_mul_single,zero_add,single_mul_single,zero_add,single_mul_single,zero_add,mul_one]
lemma r35 (c:ℤ):thX (c:L3)=0∧thY (c:L3)=0∧thZ (c:L3)=0:=by
 rw[r60]
 refine ⟨?_,?_,?_⟩
 ·rw[thX,r12];simp
 ·rw[thY,r9,r12];simp
 ·rw[thZ,r9,r9,r12];simp
lemma r25 (c i j k:ℤ) (g:L3) (a b d:ℤ) :
  ((((c:L3)*mon3 i j k*g).coeff a).coeff b).coeff d =
   c*(((g.coeff (a - i)).coeff (b - j)).coeff (d - k)):=by
 induction g using AddMonoidAlgebra.induction_linear with
 | zero=>simp
 | add g1 g2 h1 h2 =>
  simp only[mul_add,r13,h1,h2,mul_add]
 | single i2 u =>
  induction u using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add u1 u2 h1 h2 =>
   simp only[AddMonoidAlgebra.single_add,mul_add,r13,h1,h2,mul_add]
  | single j2 v =>
   induction v using AddMonoidAlgebra.induction_linear with
   | zero=>simp
   | add v1 v2 h1 h2 =>
    simp only[AddMonoidAlgebra.single_add,mul_add,r13,h1,h2,mul_add]
   | single k2 r =>
    rw[r41,single_mul_single,single_mul_single,single_mul_single]
    by_cases h1:i+i2=a
    ·have h1':i2=a - i:=by omega
     subst h1'
     rw[show i+(a - i)=a by omega]
     simp only[AddMonoidAlgebra.coeff_single,Finsupp.single_apply,↓reduceIte]
     by_cases h2:j+j2=b
     ·have h2':j2=b - j:=by omega
      subst h2'
      rw[show j+(b - j)=b by omega]
      simp only[AddMonoidAlgebra.coeff_single,Finsupp.single_apply,↓reduceIte]
      by_cases h3:k+k2=d
      ·have h3':k2=d - k:=by omega
       subst h3'
       rw[show k+(d - k)=d by omega]
       simp only[↓reduceIte]
      ·have h3':k2≠d - k:=by omega
       simp only[if_neg h3,if_neg h3',mul_zero]
     ·have h2':j2≠b - j:=by omega
      simp only[if_neg h2,if_neg h2',AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_zero]
    ·have h1':i2≠a - i:=by omega
     simp only[AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg h1,if_neg h1',AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_zero]
lemma r17 (c:ℤ) (v:L3) (a b d:ℤ) :
  ((((c:L3)*v).coeff a).coeff b).coeff d=c*(((v.coeff a).coeff b).coeff d):=by
 have h:=r25 c 0 0 0 v a b d
 have hm:mon3 0 0 0=1:=by
  rw[mon3,single_eq_C,single_eq_C,single_eq_C];simp
 simpa only [hm,mul_one,sub_zero] using h
def r8:r23→ L3
 | []=>0
 | (i,j,k,c) :: rs=>(c:L3)*mon3 i j k+r8 rs
def r6:r23→ P3→ ℤ→ ℤ→ ℤ→ ℤ
 | [],_,_,_,_=>0
 | (i,j,k,c) :: rs,p,a,b,d =>
   c*r11 p (a - i) (b - j) (d - k)+r6 rs p a b d
lemma r26 (q:r23) (p:P3) (a b d:ℤ) :
  (((r8 q*r5 p).coeff a).coeff b).coeff d=r6 q p a b d:=by
 induction q with
 | nil=>simp[r8,r6]
 | cons t rs ih =>
  rcases t with ⟨i,j,k,c⟩
  simp only[r8,r6,add_mul,r13,r25,r14,ih]
lemma r10 (p:P3) (q:r23) (a b d:ℤ) :
  (((r5 p*r8 q).coeff a).coeff b).coeff d=r6 q p a b d:=by
 have h:r5 p*r8 q=r8 q*r5 p:=by ring
 rw[h,r26]
def r45 (m:ℤ):P1→ P1:=List.map fun (k,c)=>(k,m*c)
def r53 (m:ℤ):P2→ P2:=List.map fun (j,p1)=>(j,r45 m p1)
def r58:P3→ P3:=List.map fun (i,p2)=>(i,r53 i p2)
def r57:P3→ P3:=List.map fun (i,p2)=>(i,p2.map fun (j,p1)=>(j,r45 j p1))
def r59:P3→ P3:=List.map fun (i,p2)=>(i,p2.map fun (j,p1)=>(j,p1.map fun (k,c)=>(k,k*c)))
def r51 (q:r23):r23:=q.map fun (i,j,k,c)=>(i,j,k,i*c)
def r54 (q:r23):r23:=q.map fun (i,j,k,c)=>(i,j,k,j*c)
def r52 (q:r23):r23:=q.map fun (i,j,k,c)=>(i,j,k,k*c)
lemma r49 (m:ℤ) (p:P1):r24 (r45 m p)=(m:L1)*r24 p:=by
 induction p with
 | nil=>simp[r45,r24]
 | cons t rs ih =>
  rcases t with ⟨k,c⟩
  simp only[r45,List.map_cons,r24,mul_add]
  rw[← r45,ih]
  congr 1
  rw[show (m:L1)=single 0 m by rw[single_eq_C];simp,single_mul_single,zero_add]
lemma r75 (m:ℤ) (p:P2):r22 (r53 m p)=(m:L2)*r22 p:=by
 induction p with
 | nil=>simp[r53,r22]
 | cons t rs ih =>
  rcases t with ⟨j,p1⟩
  simp only[r53,List.map_cons,r22,mul_add,r49]
  rw[← r53,ih]
  congr 1
  rw[show (m:L2)=single 0 (m:L1) by rw[single_eq_C];simp,single_mul_single,zero_add]
lemma r47 (p:P3):r5 (r58 p)=thX (r5 p):=by
 induction p with
 | nil=>simp[r58,r5]
 | cons t rs ih =>
  rcases t with ⟨i,p2⟩
  simp only[r58,List.map_cons,r5,map_add,r75]
  rw[← r58,ih,thX,r12]
lemma r48 (p:P3):r5 (r57 p)=thY (r5 p):=by
 induction p with
 | nil=>simp[r57,r5]
 | cons t rs ih =>
  rcases t with ⟨i,p2⟩
  simp only[r57,List.map_cons,r5,map_add]
  rw[← r57,ih,thY,r9]
  congr 2
  induction p2 with
  | nil=>simp[r22]
  | cons u us ihu =>
   rcases u with ⟨j,p1⟩
   simp only[List.map_cons,r22,map_add,r49,r12,ihu]
lemma r46 (p:P3):r5 (r59 p)=thZ (r5 p):=by
 induction p with
 | nil=>simp[r59,r5]
 | cons t rs ih =>
  rcases t with ⟨i,p2⟩
  simp only[r59,List.map_cons,r5,map_add]
  rw[← r59,ih,thZ,r9]
  congr 2
  induction p2 with
  | nil=>simp[r22]
  | cons u us ihu =>
   rcases u with ⟨j,p1⟩
   simp only[List.map_cons,r22,map_add,r9,ihu]
   congr 2
   induction p1 with
   | nil=>simp[r24]
   | cons v vs ihv =>
    rcases v with ⟨k,c⟩
    simp only[List.map_cons,r24,map_add,r12,Int.cast_id,ihv]
lemma r100 (i j k:ℤ):thX (mon3 i j k)=(i:L3)*mon3 i j k:=by
 rw[r41,thX,mon3,r12]
 congr 1
 rw[show (i:L2)=single 0 (single 0 i) by rw[single_eq_C,single_eq_C];simp,single_mul_single,zero_add,single_mul_single,zero_add,mul_one]
lemma r101 (i j k:ℤ):thY (mon3 i j k)=(j:L3)*mon3 i j k:=by
 rw[r41,thY,mon3,r9,r12]
 congr 2
 rw[show (j:L1)=single 0 j by rw[single_eq_C];simp,single_mul_single,zero_add,mul_one]
lemma r99 (i j k:ℤ):thZ (mon3 i j k)=(k:L3)*mon3 i j k:=by
 rw[r41,thZ,mon3,r9,r9,r12]
 simp
lemma r29 (q:r23):r8 (r51 q)=thX (r8 q):=by
 induction q with
 | nil=>simp[r51,r8]
 | cons t rs ih =>
  rcases t with ⟨i,j,k,c⟩
  simp only[r51,List.map_cons,r8,map_add,r67,r100,Int.cast_mul,(r35 c).1,zero_mul,zero_add]
  rw[← r51,ih];ring
lemma r27 (q:r23):r8 (r54 q)=thY (r8 q):=by
 induction q with
 | nil=>simp[r54,r8]
 | cons t rs ih =>
  rcases t with ⟨i,j,k,c⟩
  simp only[r54,List.map_cons,r8,map_add,r69,r101,Int.cast_mul,(r35 c).2.1,zero_mul,zero_add]
  rw[← r54,ih];ring
lemma r28 (q:r23):r8 (r52 q)=thZ (r8 q):=by
 induction q with
 | nil=>simp[r52,r8]
 | cons t rs ih =>
  rcases t with ⟨i,j,k,c⟩
  simp only[r52,List.map_cons,r8,map_add,r64,r99,Int.cast_mul,(r35 c).2.2,zero_mul,zero_add]
  rw[← r52,ih];ring
def r94 (p:P1) (lo3 hi3:ℤ):Bool :=
 p.all fun (k,_)=>decide (lo3≤ k∧k≤ hi3)
def r86 (p:P2) (lo2 hi2 lo3 hi3:ℤ):Bool :=
 p.all fun (j,p1)=>decide (lo2≤ j∧j≤ hi2) && r94 p1 lo3 hi3
def r96 (p:P3) (lo1 hi1 lo2 hi2 lo3 hi3:ℤ):Bool :=
 p.all fun (i,p2)=>decide (lo1≤ i∧i≤ hi1) && r86 p2 lo2 hi2 lo3 hi3
def inBoxF (q:r23) (lo1 hi1 lo2 hi2 lo3 hi3:ℤ):Bool :=
 q.all fun (i,j,k,_) =>
  decide (lo1≤ i∧i≤ hi1∧lo2≤ j∧j≤ hi2∧lo3≤ k∧k≤ hi3)
lemma r19 (p:P1) (lo3 hi3 d:ℤ)
  (hb:r94 p lo3 hi3=true) (hout : ¬ (lo3≤ d∧d≤ hi3)) :
  r30 p d=0:=by
 induction p with
 | nil=>rfl
 | cons t rs ih =>
  rcases t with ⟨k,c⟩
  simp only[r94,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
  have hne:(k == d)=false:=by
   simp only[beq_eq_false_iff_ne]
   intro h;subst h;exact hout hb.1
  simp only[r30,hne,Bool.false_eq_true,↓reduceIte]
  exact ih hb.2
lemma r20 (p:P2) (lo2 hi2 lo3 hi3 b d:ℤ)
  (hb:r86 p lo2 hi2 lo3 hi3=true)
  (hout : ¬ (lo2≤ b∧b≤ hi2∧lo3≤ d∧d≤ hi3)) :
  r31 p b d=0:=by
 induction p with
 | nil=>rfl
 | cons t rs ih =>
  rcases t with ⟨j,p1⟩
  simp only[r86,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
  simp only[r31]
  split_ifs with h
  ·simp only[beq_iff_eq] at h;subst h
   have h1 : ¬ (lo3≤ d∧d≤ hi3):=fun hd=>hout ⟨hb.1.1.1,hb.1.1.2,hd.1,hd.2⟩
   rw[r19 p1 lo3 hi3 d hb.1.2 h1,zero_add]
   exact ih hb.2
  ·exact ih hb.2
lemma r4 (p:P3) (lo1 hi1 lo2 hi2 lo3 hi3 a b d:ℤ)
  (hb:r96 p lo1 hi1 lo2 hi2 lo3 hi3=true)
  (hout : ¬ (lo1≤ a∧a≤ hi1∧lo2≤ b∧b≤ hi2∧lo3≤ d∧d≤ hi3)) :
  r11 p a b d=0:=by
 induction p with
 | nil=>rfl
 | cons t rs ih =>
  rcases t with ⟨i,p2⟩
  simp only[r96,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
  simp only[r11]
  split_ifs with h
  ·simp only[beq_iff_eq] at h;subst h
   have h1 : ¬ (lo2≤ b∧b≤ hi2∧lo3≤ d∧d≤ hi3):=fun hbd =>
    hout ⟨hb.1.1.1,hb.1.1.2,hbd.1,hbd.2.1,hbd.2.2.1,hbd.2.2.2⟩
   rw[r20 p2 lo2 hi2 lo3 hi3 b d hb.1.2 h1,zero_add]
   exact ih hb.2
  ·exact ih hb.2
lemma r3 (q:r23) (p:P3)
  (q1 q2 q3 q4 q5 q6 p1 p2 p3 p4 p5 p6 a b d:ℤ)
  (hq:inBoxF q q1 q2 q3 q4 q5 q6=true)
  (hp:r96 p p1 p2 p3 p4 p5 p6=true)
  (hout : ¬ (q1+p1≤ a∧a≤ q2+p2∧q3+p3≤ b∧b≤ q4+p4∧q5+p5≤ d∧d≤ q6+p6)) :
  r6 q p a b d=0:=by
 induction q with
 | nil=>rfl
 | cons t rs ih =>
  rcases t with ⟨i,j,k,c⟩
  simp only[inBoxF,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hq
  have hp0:r11 p (a - i) (b - j) (d - k)=0:=by
   apply r4 p p1 p2 p3 p4 p5 p6 _ _ _ hp
   intro h
   exact hout ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  simp only[r6,hp0,mul_zero,zero_add]
  exact ih hq.2
def r42 (lo hi:ℤ):List ℤ :=
 (List.range (hi - lo+1).toNat).map fun (n:ℕ)=>lo+(n:ℤ)
lemma r32 {lo hi x:ℤ} (h1:lo≤ x) (h2:x≤ hi):x∈r42 lo hi:=by
 unfold r42
 rw[List.mem_map]
 refine ⟨(x - lo).toNat,?_,?_⟩
 ·rw[List.mem_range];omega
 ·omega
lemma r16 (f:ℤ→ ℤ→ ℤ→ ℤ) (lo1 hi1 lo2 hi2 lo3 hi3:ℤ)
  (hall:(r42 lo1 hi1).all (fun a=>(r42 lo2 hi2).all (fun b =>
   (r42 lo3 hi3).all (fun d=>f a b d == 0)))=true)
  (hout:∀ a b d,¬ (lo1≤ a∧a≤ hi1∧lo2≤ b∧b≤ hi2∧lo3≤ d∧d≤ hi3)→ f a b d=0)
  (a b d:ℤ):f a b d=0:=by
 by_cases h:lo1≤ a∧a≤ hi1∧lo2≤ b∧b≤ hi2∧lo3≤ d∧d≤ hi3
 ·rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  simp only[List.all_eq_true,beq_iff_eq] at hall
  exact hall a (r32 h1 h2) b (r32 h3 h4) d (r32 h5 h6)
 ·exact hout a b d h
lemma r37 (f g:L3) (h:∀ a b d,(((f.coeff a).coeff b).coeff d)=(((g.coeff a).coeff b).coeff d)) :
  f=g:=by
 ext a b d
 exact h a b d
lemma r95 (i j k:ℤ):mon3 i j k=C (C (T k))*C (T j)*T i:=by
 dsimp only[mon3]
 rw[single_eq_C_mul_T,single_eq_C_mul_T,single_eq_C_mul_T]
 simp[map_mul]
def r78:r23:=[
 (-1,0,0,2),(-1,0,1,2),(0,0,0,3),(0,0,1,2),(1,0,0,1)
]
def LyP3:P3:=[
 (0,[(-1,[(-1,2),(0,2)]),(0,[(-1,2),(0,3)]),(1,[(0,1)])])
]
def r7:r23:=[
 (-1,-1,-1,4),(-1,-1,0,8),(-1,-1,1,4),(-1,0,-1,4),(-1,0,0,10),(-1,0,1,6),(-1,1,0,2),(-1,1,1,2),(0,-1,-1,6),(0,-1,0,10),(0,-1,1,4),(0,0,-1,6),(0,0,0,13),(0,0,1,6),(0,1,0,3),(0,1,1,2),(1,-1,-1,2),(1,-1,0,2),(1,0,-1,2),(1,0,0,3),(1,1,0,1)
]
def r55:P3:=[
 (-1,[(-1,[(-1,4),(0,8),(1,4)]),(0,[(-1,4),(0,10),(1,6)]),(1,[(0,2),(1,2)])]),(0,[(-1,[(-1,6),(0,10),(1,4)]),(0,[(-1,6),(0,13),(1,6)]),(1,[(0,3),(1,2)])]),(1,[(-1,[(-1,2),(0,2)]),(0,[(-1,2),(0,3)]),(1,[(0,1)])])
]
def R0P3:P3:=[
 (-1,[(-1,[(-1,-2),(0,76),(1,-2)]),(0,[(-1,2),(0,94),(1,-1)])]),(0,[(-1,[(-1,-1),(0,94),(1,2)]),(0,[(0,94)])])
]
def R1P3:P3:=[
 (-1,[(-1,[(-1,120),(0,240),(1,120)]),(0,[(-1,-80),(0,80),(1,240)])]),(0,[(-1,[(-1,240),(0,80),(1,-80)])])
]
def R2P3:P3:=[
 (-1,[(-1,[(-1,100),(0,200),(1,100)]),(0,[(-1,-50),(0,-50)])]),(0,[(-1,[(0,-50),(1,-50)])])
]
def H0P3:P3:=[
 (-2,[(-2,[(-2,5104),(-1,21056),(0,31904),(1,21056),(2,5104)]),(-1,[(-2,2240),(-1,18312),(0,41712),(1,37128),(2,11488)]),(0,[(-2,-2864),(-1,-4176),(0,8592),(1,18204),(2,8300)]),(1,[(-1,-1432),(0,-1216),(1,2132),(2,1916)])]),(-1,[(-2,[(-2,11488),(-1,37128),(0,41712),(1,18312),(2,2240)]),(-1,[(-2,7192),(-1,33958),(0,53612),(1,33958),(2,7192)]),(0,[(-2,-4296),(-1,-4972),(0,10092),(1,17623),(2,6868)]),(1,[(-1,-2148),(0,-2200),(1,1998),(2,1916)])]),(0,[(-2,[(-2,8300),(-1,18204),(0,8592),(1,-4176),(2,-2864)]),(-1,[(-2,6868),(-1,17623),(0,10092),(1,-4972),(2,-4296)]),(0,[(-2,-1432),(-1,-1058),(1,-1058),(2,-1432)]),(1,[(-1,-716),(0,-1530),(1,-134)])]),(1,[(-2,[(-2,1916),(-1,2132),(0,-1216),(1,-1432)]),(-1,[(-2,1916),(-1,1998),(0,-2200),(1,-2148)]),(0,[(-1,-134),(0,-1530),(1,-716)]),(1,[(0,-546)])])
]
def H1P3:P3:=[
 (-2,[(-2,[(-2,6712),(-1,27168),(0,40912),(1,27168),(2,6712)]),(-1,[(-2,3040),(-1,22436),(0,49816),(1,44324),(2,13904)]),(0,[(-2,-3672),(-1,-6568),(0,6696),(1,18702),(2,9110)]),(1,[(-1,-1836),(0,-2208),(1,1546),(2,1918)])]),(-1,[(-2,[(-2,13904),(-1,44324),(0,49816),(1,22436),(2,3040)]),(-1,[(-2,8396),(-1,37058),(0,57324),(1,37058),(2,8396)]),(0,[(-2,-5508),(-1,-9174),(0,4474),(1,15494),(2,7274)]),(1,[(-1,-2754),(0,-4086),(1,813),(2,1918)])]),(0,[(-2,[(-2,9110),(-1,18702),(0,6696),(1,-6568),(2,-3672)]),(-1,[(-2,7274),(-1,15494),(0,4474),(1,-9174),(2,-5508)]),(0,[(-2,-1836),(-1,-3647),(0,-4936),(1,-3647),(2,-1836)]),(1,[(-1,-918),(0,-2724),(1,-733)])]),(1,[(-2,[(-2,1918),(-1,1546),(0,-2208),(1,-1836)]),(-1,[(-2,1918),(-1,813),(0,-4086),(1,-2754)]),(0,[(-1,-733),(0,-2724),(1,-918)]),(1,[(0,-846)])])
]
def H2P3:P3:=[
 (-2,[(-2,[(-2,2880),(-1,11520),(0,17280),(1,11520),(2,2880)]),(-1,[(-2,1360),(-1,9040),(0,19280),(1,16880),(2,5280)]),(0,[(-2,-1520),(-1,-3240),(0,800),(1,5400),(2,2880)]),(1,[(-1,-760),(0,-1200),(1,40),(2,480)])]),(-1,[(-2,[(-2,5280),(-1,16880),(0,19280),(1,9040),(2,1360)]),(-1,[(-2,3000),(-1,12780),(0,19560),(1,12780),(2,3000)]),(0,[(-2,-2280),(-1,-4590),(0,-830),(1,3600),(2,2120)]),(1,[(-1,-1140),(0,-2020),(1,-320),(2,480)])]),(0,[(-2,[(-2,2880),(-1,5400),(0,800),(1,-3240),(2,-1520)]),(-1,[(-2,2120),(-1,3600),(0,-830),(1,-4590),(2,-2280)]),(0,[(-2,-760),(-1,-1940),(0,-2820),(1,-1940),(2,-760)]),(1,[(-1,-380),(0,-1120),(1,-360)])]),(1,[(-2,[(-2,480),(-1,40),(0,-1200),(1,-760)]),(-1,[(-2,480),(-1,-320),(0,-2020),(1,-1140)]),(0,[(-1,-360),(0,-1120),(1,-380)]),(1,[(0,-300)])])
]
def H3P3:P3:=[
 (-2,[(-2,[(-2,400),(-1,1600),(0,2400),(1,1600),(2,400)]),(-1,[(-2,200),(-1,1200),(0,2400),(1,2000),(2,600)]),(0,[(-2,-200),(-1,-500),(0,-200),(1,300),(2,200)]),(1,[(-1,-100),(0,-200),(1,-100)])]),(-1,[(-2,[(-2,600),(-1,2000),(0,2400),(1,1200),(2,200)]),(-1,[(-2,300),(-1,1400),(0,2200),(1,1400),(2,300)]),(0,[(-2,-300),(-1,-600),(0,-200),(1,200),(2,100)]),(1,[(-1,-150),(0,-250),(1,-100)])]),(0,[(-2,[(-2,200),(-1,300),(0,-200),(1,-500),(2,-200)]),(-1,[(-2,100),(-1,200),(0,-200),(1,-600),(2,-300)]),(0,[(-2,-100),(-1,-150),(0,-100),(1,-150),(2,-100)]),(1,[(-1,-50),(0,-50)])]),(1,[(-2,[(-1,-100),(0,-200),(1,-100)]),(-1,[(-1,-100),(0,-250),(1,-150)]),(0,[(0,-50),(1,-50)])])
]
def r62:P3:=[
 (-2,[(-2,[(-2,19840),(-1,56132),(0,-15952),(1,-133188),(2,-80944)]),(-1,[(-2,20504),(-1,59188),(0,6036),(1,-94702),(2,-65116)]),(0,[(-2,-4480),(-1,-4588),(0,-8592),(1,-20142),(2,-9440)]),(1,[(-1,-808),(0,-5584),(1,-7172),(2,-2396)])]),(-1,[(-2,[(-2,27840),(-1,42770),(0,-95496),(1,-210736),(2,-97248)]),(-1,[(-2,33628),(-1,65522),(0,-53612),(1,-168674),(2,-83788)]),(0,[(-2,-6720),(-1,-6298),(0,-20184),(1,-35246),(2,-13736)]),(1,[(-1,-1212),(0,-9064),(1,-9462),(2,-2396)])]),(0,[(-2,[(-2,7040),(-1,-23442),(0,-93144),(1,-82028),(2,-16304)]),(-1,[(-2,14560),(-1,868),(0,-73112),(1,-79480),(2,-18672)]),(0,[(-2,-2240),(-1,-1978),(0,-14652),(1,-16536),(2,-4296)]),(1,[(-1,-404),(0,-4026),(1,-2290)])]),(1,[(-2,[(-2,-960),(-1,-10080),(0,-13600),(1,-4480)]),(-1,[(-2,1436),(-1,-5466),(0,-13464),(1,-5508)]),(0,[(-1,-268),(0,-3060),(1,-1432)]),(1,[(0,-546)])])
]
def r72:P3:=[
 (-2,[(-2,[(-2,-80944),(-1,-133188),(0,-15952),(1,56132),(2,19840)]),(-1,[(-2,-97248),(-1,-210736),(0,-95496),(1,42770),(2,27840)]),(0,[(-2,-16304),(-1,-82028),(0,-93144),(1,-23442),(2,7040)]),(1,[(-1,-4480),(0,-13600),(1,-10080),(2,-960)])]),(-1,[(-2,[(-2,-65116),(-1,-94702),(0,6036),(1,59188),(2,20504)]),(-1,[(-2,-83788),(-1,-168674),(0,-53612),(1,65522),(2,33628)]),(0,[(-2,-18672),(-1,-79480),(0,-73112),(1,868),(2,14560)]),(1,[(-1,-5508),(0,-13464),(1,-5466),(2,1436)])]),(0,[(-2,[(-2,-9440),(-1,-20142),(0,-8592),(1,-4588),(2,-4480)]),(-1,[(-2,-13736),(-1,-35246),(0,-20184),(1,-6298),(2,-6720)]),(0,[(-2,-4296),(-1,-16536),(0,-14652),(1,-1978),(2,-2240)]),(1,[(-1,-1432),(0,-3060),(1,-268)])]),(1,[(-2,[(-2,-2396),(-1,-7172),(0,-5584),(1,-808)]),(-1,[(-2,-2396),(-1,-9462),(0,-9064),(1,-1212)]),(0,[(-1,-2290),(0,-4026),(1,-404)]),(1,[(0,-546)])])
]
def r65:P3:=[
 (-2,[(-2,[(-2,56000),(-1,112000),(1,-112000),(2,-56000)]),(-1,[(-2,25880),(-1,55736),(0,-2814),(1,-72378),(2,-39708)]),(0,[(-2,7344),(-1,17528),(0,7448),(1,-3876),(2,-1140)])]),(-1,[(-2,[(-2,39708),(-1,72378),(0,2814),(1,-55736),(2,-25880)]),(-1,[(-2,17888),(-1,35236),(1,-35236),(2,-17888)]),(0,[(-2,7656),(-1,16242),(0,7477)])]),(0,[(-2,[(-2,1140),(-1,3876),(0,-7448),(1,-17528),(2,-7344)]),(-1,[(0,-7477),(1,-16242),(2,-7656)]),(0,[(-2,1432),(-1,2116),(1,-2116),(2,-1432)])])
]
def r71:P3:=[
 (-2,[(-2,[(-2,11520),(-1,34240),(0,15520),(1,-60480),(2,-53280)]),(-1,[(-2,8480),(-1,25520),(0,15680),(1,-26440),(2,-33800)]),(0,[(-2,-3040),(-1,-8160),(0,-13400),(1,-5640)]),(1,[(-1,-1520),(0,-6000),(1,-5920),(2,-1440)])]),(-1,[(-2,[(-2,16320),(-1,26360),(0,-21080),(1,-104480),(2,-64640)]),(-1,[(-2,14640),(-1,31960),(0,1360),(1,-53000),(2,-42320)]),(0,[(-2,-4560),(-1,-12040),(0,-16220),(1,-5640)]),(1,[(-1,-2280),(0,-8840),(1,-7240),(2,-1440)])]),(0,[(-2,[(-2,4320),(-1,-13720),(0,-45000),(1,-47040),(2,-11360)]),(-1,[(-2,7120),(-1,5200),(0,-18960),(1,-28840),(2,-8520)]),(0,[(-2,-1520),(-1,-3880),(0,-2820)]),(1,[(-1,-760),(0,-3140),(1,-1320)])]),(1,[(-2,[(-2,-480),(-1,-5840),(0,-8400),(1,-3040)]),(-1,[(-2,960),(-1,-1240),(0,-4640),(1,-2280)]),(1,[(0,-300)])])
]
def r61:P3:=[
 (-2,[(-2,[(-2,-53280),(-1,-60480),(0,15520),(1,34240),(2,11520)]),(-1,[(-2,-64640),(-1,-104480),(0,-21080),(1,26360),(2,16320)]),(0,[(-2,-11360),(-1,-47040),(0,-45000),(1,-13720),(2,4320)]),(1,[(-1,-3040),(0,-8400),(1,-5840),(2,-480)])]),(-1,[(-2,[(-2,-33800),(-1,-26440),(0,15680),(1,25520),(2,8480)]),(-1,[(-2,-42320),(-1,-53000),(0,1360),(1,31960),(2,14640)]),(0,[(-2,-8520),(-1,-28840),(0,-18960),(1,5200),(2,7120)]),(1,[(-1,-2280),(0,-4640),(1,-1240),(2,960)])]),(0,[(-2,[(-1,-5640),(0,-13400),(1,-8160),(2,-3040)]),(-1,[(-1,-5640),(0,-16220),(1,-12040),(2,-4560)]),(0,[(0,-2820),(1,-3880),(2,-1520)])]),(1,[(-2,[(-2,-1440),(-1,-5920),(0,-6000),(1,-1520)]),(-1,[(-2,-1440),(-1,-7240),(0,-8840),(1,-2280)]),(0,[(-1,-1320),(0,-3140),(1,-760)]),(1,[(0,-300)])])
]
def r66:P3:=[
 (-2,[(-2,[(-2,37600),(-1,75200),(1,-75200),(2,-37600)]),(-1,[(-2,5760),(-1,10480),(0,-13000),(1,-43120),(2,-25400)]),(0,[(-2,5280),(0,-5280)])]),(-1,[(-2,[(-2,25400),(-1,43120),(0,13000),(1,-10480),(2,-5760)]),(-1,[(-2,4400),(-1,8800),(1,-8800),(2,-4400)]),(0,[(-2,3960)])]),(0,[(-2,[(0,5280),(2,-5280)]),(-1,[(2,-3960)])])
]
def r74:P3:=[
 (-2,[(-2,[(-2,800),(-1,3200),(0,2400),(1,-6400),(2,-6400)]),(-1,[(-2,400),(-1,1600),(0,800),(1,-3600),(2,-4400)]),(0,[(-2,-400),(-1,-600),(0,-800),(1,-200)]),(1,[(-1,-200),(0,-400),(1,-200)])]),(-1,[(-2,[(-2,1200),(-1,2800),(0,-400),(1,-11200),(2,-8000)]),(-1,[(-2,600),(-1,1600),(0,-1000),(1,-6800),(2,-5600)]),(0,[(-2,-600),(-1,-900),(0,-900),(1,-200)]),(1,[(-1,-300),(0,-500),(1,-200)])]),(0,[(-2,[(-2,400),(-1,-800),(0,-3600),(1,-5200),(2,-1600)]),(-1,[(-2,200),(-1,-200),(0,-2300),(1,-3500),(2,-1200)]),(0,[(-2,-200),(-1,-300),(0,-100)]),(1,[(-1,-100),(0,-100)])]),(1,[(-2,[(-1,-400),(0,-800),(1,-400)]),(-1,[(-1,-200),(0,-500),(1,-300)])])
]
def r73:P3:=[
 (-2,[(-2,[(-2,-6400),(-1,-6400),(0,2400),(1,3200),(2,800)]),(-1,[(-2,-8000),(-1,-11200),(0,-400),(1,2800),(2,1200)]),(0,[(-2,-1600),(-1,-5200),(0,-3600),(1,-800),(2,400)]),(1,[(-1,-400),(0,-800),(1,-400)])]),(-1,[(-2,[(-2,-4400),(-1,-3600),(0,800),(1,1600),(2,400)]),(-1,[(-2,-5600),(-1,-6800),(0,-1000),(1,1600),(2,600)]),(0,[(-2,-1200),(-1,-3500),(0,-2300),(1,-200),(2,200)]),(1,[(-1,-300),(0,-500),(1,-200)])]),(0,[(-2,[(-1,-200),(0,-800),(1,-600),(2,-400)]),(-1,[(-1,-200),(0,-900),(1,-900),(2,-600)]),(0,[(0,-100),(1,-300),(2,-200)])]),(1,[(-2,[(-1,-200),(0,-400),(1,-200)]),(-1,[(-1,-200),(0,-500),(1,-300)]),(0,[(0,-100),(1,-100)])])
]
def r63:P3:=[
 (-2,[(-2,[(-2,4800),(-1,9600),(1,-9600),(2,-4800)]),(-1,[(-2,800),(-1,1600),(0,-1200),(1,-5200),(2,-3200)]),(0,[(-2,800),(0,-800)])]),(-1,[(-2,[(-2,3200),(-1,5200),(0,1200),(1,-1600),(2,-800)]),(-1,[(-2,600),(-1,1200),(1,-1200),(2,-600)]),(0,[(-2,600)])]),(0,[(-2,[(0,800),(2,-800)]),(-1,[(2,-600)])])
]
def r82:r23:=r51 r7
def r83:r23:=r54 r7
def r80:r23:=r52 r7
lemma r76:r8 r78=r36 (C zp):=by
 simp only[r78,r8,r95,r36,zp,T_zero,map_one,one_mul,mul_one,Int.cast_ofNat,Int.cast_one,add_zero,map_mul,map_add,map_ofNat]
 have hT:(T 1:L3)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
 have hL:(1+(T 1:L3))*(1+2*(1+C (C (T 1)))*T (-1)) =
   1+2*(1+C (C (T 1)))*T (-1)+T 1+2*(1+C (C (T 1)))*(T 1*T (-1)):=by ring
 rw[hL,hT];ring
lemma r88:r5 LyP3=C (r36 zm):=by
 simp only[LyP3,r5,r22,r24,add_zero]
 simp only[single_eq_C_mul_T,T_zero,mul_one,map_one,one_mul,map_add,map_mul,map_ofNat,r36,zm]
 have hT:(C (T 1):L3)*C (T (-1))=1:=by
  rw[← map_mul,← T_add];norm_num [T_zero]
 have hL:(1+(C (T 1):L3))*(1+2*(1+C (C (T (-1))))*C (T (-1))) =
   1+2*(1+C (C (T (-1))))*C (T (-1))+C (T 1)+2*(1+C (C (T (-1))))*(C (T 1)*C (T (-1))):=by ring
 rw[hL,hT];ring
lemma r33:r5 r55=lam:=by
 rw[lam,← r76,← r88]
 apply r37;intro a b d
 rw[r14,r26,← sub_eq_zero]
 exact r16 (fun a b d=>r11 r55 a b d - r6 r78 LyP3 a b d) (-1) 1 (-1) 1 (-1) 1
  (by decide)
  (fun a b d hout=>by
   rw[r4 r55 (-1) 1 (-1) 1 (-1) 1 a b d (by decide) hout,r3 r78 LyP3 (-1) 1 0 0 0 1 0 0 (-1) 1 (-1) 0 a b d
     (by decide) (by decide) (by simpa using hout),sub_self])
  a b d
lemma r15:r8 r7=lam:=by
 rw[← r33]
 apply r37;intro a b d
 have h1:r8 r7=r8 r7*r5 [(0,[(0,[(0,1)])])]:=by
  simp[r5,r22,r24]
 rw[h1,r26,r14,← sub_eq_zero]
 exact r16 (fun a b d=>r6 r7 [(0,[(0,[(0,1)])])] a b d - r11 r55 a b d)
  (-1) 1 (-1) 1 (-1) 1 (by decide)
  (fun a b d hout=>by
   rw[r3 r7 [(0,[(0,[(0,1)])])] (-1) 1 (-1) 1 (-1) 1 0 0 0 0 0 0 a b d
     (by decide) (by decide) (by simpa using hout),
    r4 r55 (-1) 1 (-1) 1 (-1) 1 a b d (by decide) hout,sub_self])
  a b d
lemma r87:r5 H0P3 =
  (2*(r5 R0P3+2*r5 R1P3+4*r5 R2P3))*lam -
  (r5 R0P3+r5 R1P3+r5 R2P3) - 734*lam:=by
 apply r37;intro a b d
 have hL:(2*(r5 R0P3+2*r5 R1P3+4*r5 R2P3))*lam =
   ((2:ℤ):L3)*(r5 R0P3*r8 r7+((2:ℤ):L3)*(r5 R1P3*r8 r7)+((4:ℤ):L3)*(r5 R2P3*r8 r7)):=by
  rw[r15]
  generalize r5 R0P3=r0;generalize r5 R1P3=r1
  generalize r5 R2P3=r2;generalize lam=l
  push_cast;ring
 rw[hL,← r33,show (734:L3)=((734:ℤ):L3) by norm_num]
 simp only[r34,r13,r17,r14,r10]
 rw[← sub_eq_zero]
 exact r16 (fun a b d=>r11 H0P3 a b d -
   (2*(r6 r7 R0P3 a b d+2*r6 r7 R1P3 a b d+4*r6 r7 R2P3 a b d) -
    (r11 R0P3 a b d+r11 R1P3 a b d+r11 R2P3 a b d) - 734*r11 r55 a b d))
  (-2) 1 (-2) 1 (-2) 2 (by decide)
  (fun a b d hout=>by
   have hH:=r4 H0P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have h0:=r3 r7 R0P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have h1:=r3 r7 R1P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have h2:=r3 r7 R2P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have hr0:=r4 R0P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hr1:=r4 R1P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hr2:=r4 R2P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hl:=r4 r55 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   rw[hH,h0,h1,h2,hr0,hr1,hr2,hl];ring)
  a b d
lemma r91:r5 H1P3 =
  (r5 R0P3+4*r5 R1P3+12*r5 R2P3)*lam -
  (r5 R0P3+2*r5 R1P3+3*r5 R2P3) - 940*lam:=by
 apply r37;intro a b d
 have hL:(r5 R0P3+4*r5 R1P3+12*r5 R2P3)*lam =
   r5 R0P3*r8 r7+((4:ℤ):L3)*(r5 R1P3*r8 r7)+((12:ℤ):L3)*(r5 R2P3*r8 r7):=by
  rw[r15]
  generalize r5 R0P3=r0;generalize r5 R1P3=r1
  generalize r5 R2P3=r2;generalize lam=l
  push_cast;ring
 rw[hL,← r33,show (2:L3)=((2:ℤ):L3) by norm_num,show (3:L3)=((3:ℤ):L3) by norm_num,show (940:L3)=((940:ℤ):L3) by norm_num]
 simp only[r34,r13,r17,r14,r10]
 rw[← sub_eq_zero]
 exact r16 (fun a b d=>r11 H1P3 a b d -
   (r6 r7 R0P3 a b d+4*r6 r7 R1P3 a b d+12*r6 r7 R2P3 a b d -
    (r11 R0P3 a b d+2*r11 R1P3 a b d+3*r11 R2P3 a b d) - 940*r11 r55 a b d))
  (-2) 1 (-2) 1 (-2) 2 (by decide)
  (fun a b d hout=>by
   have hH:=r4 H1P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have h0:=r3 r7 R0P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have h1:=r3 r7 R1P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have h2:=r3 r7 R2P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have hr0:=r4 R0P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hr1:=r4 R1P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hr2:=r4 R2P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hl:=r4 r55 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   rw[hH,h0,h1,h2,hr0,hr1,hr2,hl];ring)
  a b d
lemma r98:r5 H2P3 =
  (r5 R1P3+6*r5 R2P3)*lam -
  (r5 R1P3+3*r5 R2P3) - 300*lam:=by
 apply r37;intro a b d
 have hL:(r5 R1P3+6*r5 R2P3)*lam =
   r5 R1P3*r8 r7+((6:ℤ):L3)*(r5 R2P3*r8 r7):=by
  rw[r15]
  generalize r5 R1P3=r1;generalize r5 R2P3=r2;generalize lam=l
  push_cast;ring
 rw[hL,← r33,show (3:L3)=((3:ℤ):L3) by norm_num,show (300:L3)=((300:ℤ):L3) by norm_num]
 simp only[r34,r13,r17,r14,r10]
 rw[← sub_eq_zero]
 exact r16 (fun a b d=>r11 H2P3 a b d -
   (r6 r7 R1P3 a b d+6*r6 r7 R2P3 a b d -
    (r11 R1P3 a b d+3*r11 R2P3 a b d) - 300*r11 r55 a b d))
  (-2) 1 (-2) 1 (-2) 2 (by decide)
  (fun a b d hout=>by
   have hH:=r4 H2P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have h1:=r3 r7 R1P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have h2:=r3 r7 R2P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have hr1:=r4 R1P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hr2:=r4 R2P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have hl:=r4 r55 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   rw[hH,h1,h2,hr1,hr2,hl];ring)
  a b d
lemma r89:r5 H3P3=r5 R2P3*lam - r5 R2P3:=by
 rw[← r15]
 apply r37;intro a b d
 simp only[r34,r14,r10]
 rw[← sub_eq_zero]
 exact r16 (fun a b d=>r11 H3P3 a b d - (r6 r7 R2P3 a b d - r11 R2P3 a b d))
  (-2) 1 (-2) 1 (-2) 2 (by decide)
  (fun a b d hout=>by
   have hH:=r4 H3P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   have h2:=r3 r7 R2P3 (-1) 1 (-1) 1 (-1) 1 (-1) 0 (-1) 0 (-1) 1 a b d (by decide) (by decide) (by simpa using hout)
   have hr2:=r4 R2P3 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) hout
   rw[hH,h2,hr2];ring)
  a b d
lemma r97:(2:L3)*r5 H0P3*lam =
  (thX (r5 r62)+thY (r5 r72)+thZ (r5 r65))*lam:=by
 rw[← r15,← r47,← r48,← r46]
 apply r37;intro a b d
 rw[mul_assoc,show (2:L3)=((2:ℤ):L3) by norm_num,r17,add_mul,add_mul,r13,r13,r10,r10,r10,r10,← sub_eq_zero]
 exact r16 (fun a b d=>2*r6 r7 H0P3 a b d -
   (r6 r7 (r58 r62) a b d+r6 r7 (r57 r72) a b d+r6 r7 (r59 r65) a b d))
  (-3) 2 (-3) 2 (-3) 3 (by decide)
  (fun a b d hout=>by
   have h0:=r3 r7 H0P3 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hx:=r3 r7 (r58 r62) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hy:=r3 r7 (r57 r72) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hz:=r3 r7 (r59 r65) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   rw[h0,hx,hy,hz];ring)
  a b d
set_option maxHeartbeats 800000 in
lemma r85:(2:L3)*r5 H1P3*lam =
  (thX (r5 r71)+thY (r5 r61)+thZ (r5 r66))*lam+(r5 r62*thX lam+r5 r72*thY lam+r5 r65*thZ lam):=by
 rw[← r15,← r47,← r48,← r46,← r29,← r27,← r28]
 apply r37;intro a b d
 rw[mul_assoc,show (2:L3)=((2:ℤ):L3) by norm_num,r17,add_mul,add_mul]
 simp only[r13,r10]
 rw[← sub_eq_zero]
 exact r16 (fun a b d=>2*r6 r7 H1P3 a b d -
   (r6 r7 (r58 r71) a b d+r6 r7 (r57 r61) a b d+r6 r7 (r59 r66) a b d+(r6 r82 r62 a b d+r6 r83 r72 a b d+r6 r80 r65 a b d)))
  (-3) 2 (-3) 2 (-3) 3 (by decide)
  (fun a b d hout=>by
   have h0:=r3 r7 H1P3 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hx:=r3 r7 (r58 r71) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hy:=r3 r7 (r57 r61) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hz:=r3 r7 (r59 r66) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have ux:=r3 r82 r62 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have uy:=r3 r83 r72 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have uz:=r3 r80 r65 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   rw[h0,hx,hy,hz,ux,uy,uz];ring)
  a b d
set_option maxHeartbeats 800000 in
lemma r90:(2:L3)*r5 H2P3*lam =
  (thX (r5 r74)+thY (r5 r73)+thZ (r5 r63))*lam+(r5 r71*thX lam+r5 r61*thY lam+r5 r66*thZ lam):=by
 rw[← r15,← r47,← r48,← r46,← r29,← r27,← r28]
 apply r37;intro a b d
 rw[mul_assoc,show (2:L3)=((2:ℤ):L3) by norm_num,r17,add_mul,add_mul]
 simp only[r13,r10]
 rw[← sub_eq_zero]
 exact r16 (fun a b d=>2*r6 r7 H2P3 a b d -
   (r6 r7 (r58 r74) a b d+r6 r7 (r57 r73) a b d+r6 r7 (r59 r63) a b d+(r6 r82 r71 a b d+r6 r83 r61 a b d+r6 r80 r66 a b d)))
  (-3) 2 (-3) 2 (-3) 3 (by decide)
  (fun a b d hout=>by
   have h0:=r3 r7 H2P3 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hx:=r3 r7 (r58 r74) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hy:=r3 r7 (r57 r73) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have hz:=r3 r7 (r59 r63) (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have ux:=r3 r82 r71 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have uy:=r3 r83 r61 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have uz:=r3 r80 r66 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   rw[h0,hx,hy,hz,ux,uy,uz];ring)
  a b d
lemma r92:(2:L3)*r5 H3P3*lam =
  r5 r74*thX lam+r5 r73*thY lam+r5 r63*thZ lam:=by
 rw[← r15,← r29,← r27,← r28]
 apply r37;intro a b d
 rw[mul_assoc,show (2:L3)=((2:ℤ):L3) by norm_num,r17]
 simp only[r13,r10]
 rw[← sub_eq_zero]
 exact r16 (fun a b d=>2*r6 r7 H3P3 a b d -
   (r6 r82 r74 a b d+r6 r83 r73 a b d+r6 r80 r63 a b d))
  (-3) 2 (-3) 2 (-3) 3 (by decide)
  (fun a b d hout=>by
   have h0:=r3 r7 H3P3 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have ux:=r3 r82 r74 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have uy:=r3 r83 r73 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   have uz:=r3 r80 r63 (-1) 1 (-1) 1 (-1) 1 (-2) 1 (-2) 1 (-2) 2 a b d (by decide) (by decide) (by simpa using hout)
   rw[h0,ux,uy,uz];ring)
  a b d
def F_L (N:ℕ):L3:=r5 R0P3+(N:L3)*r5 R1P3+((N:L3)^2)*r5 R2P3
lemma ct_F1:period (F_L 1)=94:=by
 change (((F_L 1).coeff 0).coeff 0).coeff 0=94
 simp only[F_L,Nat.cast_one,one_pow,one_mul,r13,r14]
 decide
lemma ct_H0:period (r5 H0P3)=0:=by
 change (((r5 H0P3).coeff 0).coeff 0).coeff 0=0
 rw[r14]
 decide
lemma r77 (n:ℕ) :
  period ((((n+2:ℕ):L3)*F_L (n+2)*lam - ((n+1:ℕ):L3)*F_L (n+1) -
   (2*(367+470*(n:L3)+150*(n:L3)^2))*lam)*lam^n)=0:=by
 have hH:(((n+2:ℕ):L3)*F_L (n+2)*lam - ((n+1:ℕ):L3)*F_L (n+1) -
   (2*(367+470*(n:L3)+150*(n:L3)^2))*lam) =
   r5 H0P3+(n:L3)*r5 H1P3+(n:L3)^2*r5 H2P3+(n:L3)^3*r5 H3P3:=by
  rw[r87,r91,r98,r89]
  simp only[F_L,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  generalize r5 R0P3=r0;generalize r5 R1P3=r1
  generalize r5 R2P3=r2;generalize lam=l
  ring
 rw[hH]
 cases n with
 | zero =>
  simp only[Nat.cast_zero,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,pow_zero,mul_one,ct_H0]
 | succ m =>
  let k:=m+1
  have hk : 1≤ k:=by omega
  suffices h2:(2:ℤ)*period ((r5 H0P3+(k:L3)*r5 H1P3+(k:L3)^2*r5 H2P3+(k:L3)^3*r5 H3P3)*lam^k)=0 by
   dsimp only[k] at h2;linarith
  have hz:(2:ℤ)*period ((r5 H0P3+(k:L3)*r5 H1P3+(k:L3)^2*r5 H2P3+(k:L3)^3*r5 H3P3)*lam^k) =
    period ((2:L3)*(r5 H0P3+(k:L3)*r5 H1P3+(k:L3)^2*r5 H2P3+(k:L3)^3*r5 H3P3)*lam*lam^(k - 1)):=by
   have hpow:lam^k=lam*lam^(k - 1):=by
    conv_lhs=>rw[← Nat.sub_add_cancel hk,pow_succ']
   have hsm:=period.map_zsmul (2:ℤ) ((r5 H0P3+(k:L3)*r5 H1P3+(k:L3)^2*r5 H2P3+(k:L3)^3*r5 H3P3)*lam^k)
   simp only[zsmul_eq_mul,Int.cast_ofNat] at hsm
   rw[← hsm,hpow]
   exact congrArg period (by
    generalize r5 H0P3=p0;generalize r5 H1P3=p1
    generalize r5 H2P3=p2;generalize r5 H3P3=p3
    generalize lam=l
    ring)
  rw[hz]
  let ux:L3:=r5 r62+(k:L3)*r5 r71+(k:L3)^2*r5 r74
  let uy:L3:=r5 r72+(k:L3)*r5 r61+(k:L3)^2*r5 r73
  let uz:L3:=r5 r65+(k:L3)*r5 r66+(k:L3)^2*r5 r63
  have h0:=r97
  have h1:=r85
  have h2:=r90
  have h3:=r92
  have hDx:thX (ux*lam^k)=(thX ux*lam+(k:L3)*ux*thX lam)*lam^(k - 1) :=
   r39 thX r67 ux lam k hk
  have hDy:thY (uy*lam^k)=(thY uy*lam+(k:L3)*uy*thY lam)*lam^(k - 1) :=
   r39 thY r69 uy lam k hk
  have hDz:thZ (uz*lam^k)=(thZ uz*lam+(k:L3)*uz*thZ lam)*lam^(k - 1) :=
   r39 thZ r64 uz lam k hk
  have hck:=r35 (k:ℤ)
  simp only[Int.cast_natCast] at hck
  have hux:thX ux=thX (r5 r62)+(k:L3)*thX (r5 r71)+(k:L3)^2*thX (r5 r74):=by
   simp only[ux,map_add,r67,hck.1,zero_mul,zero_add]
   have hk2:thX ((k:L3)^2)=0:=by rw[pow_two,r67,hck.1];ring
   rw[hk2,zero_mul,zero_add]
  have huy:thY uy=thY (r5 r72)+(k:L3)*thY (r5 r61)+(k:L3)^2*thY (r5 r73):=by
   simp only[uy,map_add,r69,hck.2.1,zero_mul,zero_add]
   have hk2:thY ((k:L3)^2)=0:=by rw[pow_two,r69,hck.2.1];ring
   rw[hk2,zero_mul,zero_add]
  have huz:thZ uz=thZ (r5 r65)+(k:L3)*thZ (r5 r66)+(k:L3)^2*thZ (r5 r63):=by
   simp only[uz,map_add,r64,hck.2.2,zero_mul,zero_add]
   have hk2:thZ ((k:L3)^2)=0:=by rw[pow_two,r64,hck.2.2];ring
   rw[hk2,zero_mul,zero_add]
  have hid:(2:L3)*(r5 H0P3+(k:L3)*r5 H1P3+(k:L3)^2*r5 H2P3+(k:L3)^3*r5 H3P3)*lam*lam^(k - 1) =
    thX (ux*lam^k)+thY (uy*lam^k)+thZ (uz*lam^k):=by
   rw[hDx,hDy,hDz,hux,huy,huz]
   dsimp only[ux,uy,uz]
   generalize r5 H0P3=p0 at h0 ⊢;generalize r5 H1P3=p1 at h1 ⊢
   generalize r5 H2P3=p2 at h2 ⊢;generalize r5 H3P3=p3 at h3 ⊢
   generalize r5 r62=ux0 at h0 h1 ⊢;generalize r5 r71=ux1 at h1 h2 ⊢
   generalize r5 r74=ux2 at h2 h3 ⊢
   generalize r5 r72=uy0 at h0 h1 ⊢;generalize r5 r61=uy1 at h1 h2 ⊢
   generalize r5 r73=uy2 at h2 h3 ⊢
   generalize r5 r65=uz0 at h0 h1 ⊢;generalize r5 r66=uz1 at h1 h2 ⊢
   generalize r5 r63=uz2 at h2 h3 ⊢
   generalize thX lam=dlx at h1 h2 h3 ⊢
   generalize thY lam=dly at h1 h2 h3 ⊢
   generalize thZ lam=dlz at h1 h2 h3 ⊢
   generalize lam=l at h0 h1 h2 h3 ⊢
   linear_combination (l^(k - 1))*h0+((k:L3)*l^(k - 1))*h1+((k:L3)^2*l^(k - 1))*h2+((k:L3)^3*l^(k - 1))*h3
  rw[hid,map_add,map_add,r81,r79,r84]
  ring
theorem linear_sum_identity (N:ℕ) (hN : 1≤ N)
  (hper:∀ n,period (lam^n)=A0 n) :
  2*∑ n∈range N,(47+170*(n:ℤ)+150*(n:ℤ)^2)*A0 n =
   (N:ℤ)*period (F_L N*lam^(N - 1)):=by
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hN
 clear hN
 induction m with
 | zero =>
  simp only[Nat.zero_add,range_one,sum_singleton,Nat.cast_zero,mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Nat.cast_one,one_mul,Nat.sub_self,pow_zero,mul_one,ct_F1]
  have ha0:A0 0=1:=by decide
  rw[ha0];norm_num
 | succ m ih =>
  rw[sum_range_succ,mul_add,ih]
  have hs:=r77 m
  have hmul (c:ℤ) (v:L3):period ((c:L3)*v)=c*period v:=by
   have h:=period.map_zsmul c v
   simpa only [zsmul_eq_mul,Int.cast_id] using h
  have hstep:((m+2:ℕ):ℤ)*period (F_L (m+2)*lam^(m+1)) -
    ((m+1:ℕ):ℤ)*period (F_L (m+1)*lam^m) -
    2*(367+470*(m:ℤ)+150*(m:ℤ)^2)*A0 (m+1)=0:=by
   rw[← hper (m+1)]
   have heq:((((m+2:ℕ):L3)*F_L (m+2)*lam - ((m+1:ℕ):L3)*F_L (m+1) -
     (2*(367+470*(m:L3)+150*(m:L3)^2))*lam)*lam^m) =
     (((m+2:ℕ):ℤ):L3)*(F_L (m+2)*lam^(m+1)) -
     (((m+1:ℕ):ℤ):L3)*(F_L (m+1)*lam^m) -
     ((2*(367+470*(m:ℤ)+150*(m:ℤ)^2):ℤ):L3)*lam^(m+1):=by
    rw[pow_succ']
    push_cast
    ring
   rw[heq,map_sub,map_sub,hmul,hmul,hmul] at hs
   simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hs
  have halg : 47+170*((m+1:ℕ):ℤ)+150*((m+1:ℕ):ℤ)^2 =
    367+470*(m:ℤ)+150*(m:ℤ)^2:=by push_cast;ring
  rw[halg]
  have hsub:m+1+1 - 1=m+1:=by omega
  have hsub0:m+1 - 1=m:=by omega
  rw[hsub,hsub0] at *
  push_cast at hstep ⊢
  linear_combination -hstep
end MO491655H2_A

namespace MO491655H2_B
open Finset
open scoped BigOperators
def J (n k:ℕ):ℤ :=
 ∑ j∈range (n - k+1),(n.choose (j+k):ℤ)*((n - k).choose j:ℤ)*2^j
lemma J_gt (n k:ℕ) (h:n < k):J n k=0:=by
 have h0:n - k=0:=by omega
 simp[J,h0,Nat.choose_eq_zero_of_lt h]
lemma s80 (n:ℕ):J n n=1:=by
 simp[J]
lemma s25 (n:ℕ) (hn : 1≤ n):n.choose (n - 1)=n:=by
 rw[← Nat.choose_symm (Nat.sub_le n 1),show n - (n - 1)=1 by omega,Nat.choose_one_right]
lemma s128 (n:ℕ) (hn : 1≤ n):J n (n - 1)=(n:ℤ)+2:=by
 have h1:n - (n - 1)=1:=by omega
 simp only[J,h1,show 1+1=2 by rfl,sum_range_succ,range_zero,sum_empty,zero_add,Nat.choose_zero_right,Nat.choose_self,pow_zero,pow_one,mul_one,Nat.cast_one]
 have h2 : 1+(n - 1)=n:=by omega
 rw[h2,Nat.choose_self,s25 n hn]
 push_cast;ring
lemma s33 (n i j:ℕ) (hi:i≤ n) :
  ((i+j).choose i:ℤ)=∑ k∈range (n+1),(i.choose k:ℤ)*(j.choose k:ℤ):=by
 have h1:(i+j).choose i=∑ k∈range (i+1),i.choose k*j.choose (i - k):=by
  rw[Nat.add_choose_eq]
  rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>i.choose a*j.choose b)]
 have h2 : ∑ k∈range (i+1),i.choose k*j.choose (i - k) =
   ∑ k∈range (i+1),i.choose k*j.choose k:=by
  rw[← Finset.sum_range_reflect (fun k=>i.choose k*j.choose k) (i+1)]
  apply sum_congr rfl
  intro k hk
  rw[mem_range] at hk
  have hsub:i+1 - 1 - k=i - k:=by omega
  rw[hsub,Nat.choose_symm (by omega:k≤ i)]
 have h3 : ∑ k∈range (i+1),i.choose k*j.choose k =
   ∑ k∈range (n+1),i.choose k*j.choose k:=by
  apply Finset.sum_subset (range_mono (by omega))
  intro k _ hki
  rw[mem_range] at hki
  rw[Nat.choose_eq_zero_of_lt (by omega:i < k),zero_mul]
 rw[h1,h2,h3]
 push_cast
 rfl
lemma s87 (n k:ℕ) (hk:k≤ n) :
  ∑ i∈range (n+1),(n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i =
   (n.choose k:ℤ)*2^k*J n k:=by
 have hsplit : ∑ i∈range (n+1),(n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i =
   ∑ j∈range (n - k+1),(n.choose (j+k):ℤ)^2*((j+k).choose k:ℤ)*2^(j+k):=by
  have hlen:n+1=k+(n - k+1):=by omega
  rw[hlen,sum_range_add]
  have h0 : ∑ i∈range k,(n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i=0:=by
   apply sum_eq_zero
   intro i hi
   rw[mem_range] at hi
   rw[Nat.choose_eq_zero_of_lt hi];simp
  rw[h0,zero_add]
  apply sum_congr rfl
  intro j _
  rw[add_comm k j]
 rw[hsplit,J,mul_sum]
 apply sum_congr rfl
 intro j hj
 rw[mem_range] at hj
 have hcm:n.choose (j+k)*(j+k).choose k=n.choose k*(n - k).choose j:=by
  have h:=Nat.choose_mul (n:=n) (k:=j+k) (s:=k) (by omega)
  have hs:j+k - k=j:=by omega
  rw[hs] at h
  exact h
 have hcmZ:(n.choose (j+k):ℤ)*((j+k).choose k:ℤ) =
   (n.choose k:ℤ)*((n - k).choose j:ℤ):=by exact_mod_cast hcm
 rw[pow_add]
 calc
  (n.choose (j+k):ℤ)^2*((j+k).choose k:ℤ)*(2^j*2^k)
   = (n.choose (j+k):ℤ)*((n.choose (j+k):ℤ)*((j+k).choose k:ℤ))*(2^j*2^k):=by ring
  _=(n.choose (j+k):ℤ)*((n.choose k:ℤ)*((n - k).choose j:ℤ))*(2^j*2^k):=by rw[hcmZ]
  _=(n.choose k:ℤ)*2^k*((n.choose (j+k):ℤ)*((n - k).choose j:ℤ)*2^j):=by ring
lemma s127 (n:ℕ) :
  A0 n=∑ k∈range (n+1),(n.choose k:ℤ)^2*4^k*(J n k)^2:=by
 unfold A0 OMA.S_mo_491655.a
 have h1 : ∑ i∈range (n+1),∑ j∈range (n+1),((n.choose i^2*n.choose j^2*(i+j).choose i*2^(i+j):ℕ):ℤ) =
   ∑ i∈range (n+1),∑ j∈range (n+1),∑ k∈range (n+1),((n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i)*((n.choose j:ℤ)^2*(j.choose k:ℤ)*2^j):=by
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  rw[mem_range] at hi hj
  push_cast
  rw[s33 n i j (by omega),mul_sum,sum_mul,pow_add]
  apply sum_congr rfl;intro k _;ring
 rw[h1]
 calc
  ∑ i∈range (n+1),∑ j∈range (n+1),∑ k∈range (n+1),((n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i)*((n.choose j:ℤ)^2*(j.choose k:ℤ)*2^j)
   = ∑ i∈range (n+1),∑ k∈range (n+1),∑ j∈range (n+1),((n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i)*((n.choose j:ℤ)^2*(j.choose k:ℤ)*2^j):=by
     apply sum_congr rfl;intro i _;exact sum_comm
  _=∑ k∈range (n+1),∑ i∈range (n+1),∑ j∈range (n+1),((n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i)*((n.choose j:ℤ)^2*(j.choose k:ℤ)*2^j):=sum_comm
  _=∑ k∈range (n+1),(n.choose k:ℤ)^2*4^k*(J n k)^2:=by
    apply sum_congr rfl;intro k hk
    rw[mem_range] at hk
    have hfac : ∑ i∈range (n+1),∑ j∈range (n+1),((n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i)*((n.choose j:ℤ)^2*(j.choose k:ℤ)*2^j) =
      (∑ i∈range (n+1),(n.choose i:ℤ)^2*(i.choose k:ℤ)*2^i)*(∑ j∈range (n+1),(n.choose j:ℤ)^2*(j.choose k:ℤ)*2^j):=by
     rw[sum_mul];apply sum_congr rfl;intro i _;rw[mul_sum]
    rw[hfac,s87 n k (by omega)]
    rw[show (4:ℤ)^k=(2^k)^2 by rw[← pow_mul,mul_comm,pow_mul];norm_num]
    ring
lemma s12 (m k:ℕ) (hm : 1≤ m) :
  (m.choose k:ℤ)*((m:ℤ) - (k:ℤ))=((m - 1).choose k:ℤ)*(m:ℤ):=by
 by_cases h:k < m
 ·have hnat:m.choose k*(m - k)=(m - 1).choose k*m:=by
   have heq:=Nat.choose_mul_succ_eq (m - 1) k
   have ha:m - 1+1=m:=by omega
   rw[ha] at heq
   exact heq.symm
  have hZ:((m.choose k*(m - k):ℕ):ℤ)=(((m - 1).choose k*m:ℕ):ℤ):=by
   exact_mod_cast hnat
  push_cast [Nat.cast_sub (by omega:k≤ m)] at hZ
  exact hZ
 ·by_cases heq:k=m
  ·rw[heq,Nat.choose_eq_zero_of_lt (by omega:m - 1 < m)]
   simp
  ·rw[Nat.choose_eq_zero_of_lt (by omega:m < k),Nat.choose_eq_zero_of_lt (by omega:m - 1 < k)]
   simp
lemma s15 (m k:ℕ) :
  (m.choose (k+1):ℤ)*((k+1:ℕ):ℤ)=(m.choose k:ℤ)*((m:ℤ) - (k:ℤ)):=by
 by_cases h:k≤ m
 ·have hnat:m.choose (k+1)*(k+1)=m.choose k*(m - k):=by
   have h1:=Nat.choose_succ_right_eq m k
   linarith
  have hZ:((m.choose (k+1)*(k+1):ℕ):ℤ)=((m.choose k*(m - k):ℕ):ℤ):=by
   exact_mod_cast hnat
  push_cast [Nat.cast_sub h] at hZ
  exact hZ
 ·rw[Nat.choose_eq_zero_of_lt (by omega:m < k+1),Nat.choose_eq_zero_of_lt (by omega:m < k)]
  simp
lemma s13 (m k:ℕ) (hm : 1≤ m) :
  (m.choose (k+1):ℤ)*((k+1:ℕ):ℤ)=((m - 1).choose k:ℤ)*(m:ℤ):=by
 rw[s15,s12 m k hm]
lemma s103 (n k:ℕ) (hn : 1≤ n) :
  (n:ℤ)*J (n - 1) k =
   ((k:ℤ) - (n:ℤ))*J n k+(4*(n:ℤ) - 2*(k:ℤ))*J n (k+1):=by
 by_cases hkn:n≤ k
 ·by_cases heq:n=k
  ·subst heq
   rw[s80,J_gt (n - 1) n (by omega),J_gt n (n+1) (by omega)];ring
  ·rw[J_gt (n - 1) k (by omega),J_gt n k (by omega),J_gt n (k+1) (by omega)];ring
 ·push Not at hkn
  set s:=n - k with hs_def
  have hs : 1≤ s:=by omega
  have hsub1:n - 1 - k=s - 1:=by omega
  have hsub2:n - (k+1)=s - 1:=by omega
  have hJ1:J (n - 1) k=∑ j∈range (s+1),((n - 1).choose (j+k):ℤ)*((s - 1).choose j:ℤ)*2^j:=by
   rw[J,hsub1]
   conv_rhs=>rw[show s+1=(s - 1+1)+1 by omega,sum_range_succ]
   rw[Nat.choose_eq_zero_of_lt (by omega:s - 1 < s - 1+1)];simp
  have hJ2:J n (k+1)=∑ j∈range (s+1),(n.choose (j+k+1):ℤ)*((s - 1).choose j:ℤ)*2^j:=by
   rw[J,hsub2]
   conv_rhs=>rw[show s+1=(s - 1+1)+1 by omega,sum_range_succ]
   rw[Nat.choose_eq_zero_of_lt (by omega:s - 1 < s - 1+1)]
   simp only[Nat.cast_zero,mul_zero,zero_mul,add_zero]
   apply sum_congr rfl;intro j _
   rw[show j+(k+1)=j+k+1 by omega]
  let gn:ℕ→ ℤ:=fun j =>
   if j=0 then 0 else -(2*(s:ℤ) - (j:ℤ))*(n.choose (j+k):ℤ)*((s - 1).choose (j - 1):ℤ)*2^j
  have htel : ∑ j∈range (s+1),(gn (j+1) - gn j)=0:=by
   rw[sum_range_sub gn (s+1)]
   have h0:gn 0=0:=rfl
   have htop:gn (s+1)=0:=by
    simp only[gn,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
    rw[Nat.choose_eq_zero_of_lt (by omega:s - 1 < s)];simp
   rw[h0,htop,sub_zero]
  have hterm:∀ j∈range (s+1),(n:ℤ)*(((n - 1).choose (j+k):ℤ)*((s - 1).choose j:ℤ)*2^j) -
    ((k:ℤ) - (n:ℤ))*((n.choose (j+k):ℤ)*(s.choose j:ℤ)*2^j) -
    (4*(n:ℤ) - 2*(k:ℤ))*((n.choose (j+k+1):ℤ)*((s - 1).choose j:ℤ)*2^j) =
    gn (j+1) - gn j:=by
   intro j hj
   rw[mem_range] at hj
   have hsZ:(s:ℚ)=(n:ℚ) - (k:ℚ):=by exact_mod_cast (by omega:(s:ℤ)=(n:ℤ) - (k:ℤ))
   by_cases hj0:j=0
   ·subst hj0
    simp only[gn,↓reduceIte,Nat.zero_add,one_ne_zero,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,pow_zero,pow_one,mul_one,sub_zero]
    have h1:(n.choose k:ℚ)*((n:ℚ) - (k:ℚ))=((n - 1).choose k:ℚ)*(n:ℚ):=by
     exact_mod_cast s12 n k hn
    have h2:(n.choose (k+1):ℚ)*((k:ℚ)+1)=((n - 1).choose k:ℚ)*(n:ℚ):=by
     have:=s13 n k hn
     exact_mod_cast this
    have hnk:((n:ℚ) - (k:ℚ))≠0:=by
     have:(k:ℚ) < (n:ℚ):=Nat.cast_lt.mpr hkn;linarith
    have hk1:((k:ℚ)+1)≠0:=by positivity
    have hC1:(n.choose k:ℚ)=((n - 1).choose k:ℚ)*(n:ℚ) / ((n:ℚ) - (k:ℚ)):=by
     field_simp;linarith
    have hC2:(n.choose (k+1):ℚ)=((n - 1).choose k:ℚ)*(n:ℚ) / ((k:ℚ)+1):=by
     field_simp;linarith
    apply Int.cast_injective (α:=ℚ)
    rw[show 1+k=k+1 by omega]
    push_cast
    rw[hC1,hC2,hsZ];field_simp;ring
   ·by_cases hjs:j=s
    ·subst hjs
     have hjk:s+k=n:=by omega
     have h1:(s - 1).choose s=0:=Nat.choose_eq_zero_of_lt (by omega)
     have h2:n.choose (s+k+1)=0:=Nat.choose_eq_zero_of_lt (by omega)
     have h3:(s - 1).choose (s - 1)=1:=Nat.choose_self _
     have h4:s.choose s=1:=Nat.choose_self _
     have h5:n.choose (s+k)=1:=by rw[hjk,Nat.choose_self]
     simp only[gn,hj0,↓reduceIte,Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel,h1,h2,h3,h4,h5,Nat.cast_zero,Nat.cast_one]
     have hsZi:(s:ℤ)=(n:ℤ) - (k:ℤ):=by omega
     rw[hsZi];ring
    ·have h1:(n.choose (j+k):ℚ)*((n:ℚ) - (j:ℚ) - (k:ℚ)) =
       ((n - 1).choose (j+k):ℚ)*(n:ℚ):=by
      have:=s12 n (j+k) hn
      have hq:(n.choose (j+k):ℚ)*((n:ℚ) - ((j+k:ℕ):ℚ)) =
        ((n - 1).choose (j+k):ℚ)*(n:ℚ):=by exact_mod_cast this
      push_cast at hq;linarith
     have h2:(n.choose (j+k+1):ℚ)*((j:ℚ)+(k:ℚ)+1) =
       ((n - 1).choose (j+k):ℚ)*(n:ℚ):=by
      have:=s13 n (j+k) hn
      have hq:(n.choose (j+k+1):ℚ)*((j+k+1:ℕ):ℚ) =
        ((n - 1).choose (j+k):ℚ)*(n:ℚ):=by exact_mod_cast this
      push_cast at hq;linarith
     have h3:(s.choose j:ℚ)*((s:ℚ) - (j:ℚ))=((s - 1).choose j:ℚ)*(s:ℚ):=by
      exact_mod_cast s12 s j hs
     have h4:((s - 1).choose j:ℚ)*(j:ℚ) =
       ((s - 1).choose (j - 1):ℚ)*((s:ℚ) - (j:ℚ)):=by
      have hz:=s15 (s - 1) (j - 1)
      have hj1:j - 1+1=j:=by omega
      rw[hj1] at hz
      have hq:((s - 1).choose j:ℚ)*(j:ℚ) =
        ((s - 1).choose (j - 1):ℚ)*(((s - 1:ℕ):ℚ) - ((j - 1:ℕ):ℚ)):=by
       exact_mod_cast hz
      have hsub:((s - 1:ℕ):ℚ) - ((j - 1:ℕ):ℚ)=(s:ℚ) - (j:ℚ):=by
       rw[Nat.cast_sub hs,Nat.cast_sub (by omega : 1≤ j)];simp
      rw[hsub] at hq;exact hq
     have hnjk:(n:ℚ) - (j:ℚ) - (k:ℚ)≠0:=by
      have:(j:ℚ) < (s:ℚ):=Nat.cast_lt.mpr (by omega)
      linarith
     have hjk1:(j:ℚ)+(k:ℚ)+1≠0:=by positivity
     have hjpos:(j:ℚ)≠0:=Nat.cast_ne_zero.mpr hj0
     have hsj:(s:ℚ) - (j:ℚ)≠0:=by
      intro h0;apply hjs;exact Nat.cast_injective (R:=ℚ) (by linarith:(j:ℚ)=(s:ℚ))
     have hC1:(n.choose (j+k):ℚ) =
       ((n - 1).choose (j+k):ℚ)*(n:ℚ) / ((n:ℚ) - (j:ℚ) - (k:ℚ)):=by
      field_simp;linarith
     have hC2:(n.choose (j+k+1):ℚ) =
       ((n - 1).choose (j+k):ℚ)*(n:ℚ) / ((j:ℚ)+(k:ℚ)+1):=by
      field_simp;linarith
     have hD2:((s - 1).choose j:ℚ) =
       ((s - 1).choose (j - 1):ℚ)*((s:ℚ) - (j:ℚ)) / (j:ℚ):=by
      field_simp;linarith
     have hD1:(s.choose j:ℚ) =
       ((s - 1).choose (j - 1):ℚ)*(s:ℚ) / (j:ℚ):=by
      have:(s.choose j:ℚ)=((s - 1).choose j:ℚ)*(s:ℚ) / ((s:ℚ) - (j:ℚ)):=by
       field_simp;linarith
      rw[this,hD2];field_simp
     apply Int.cast_injective (α:=ℚ)
     simp only[gn,hj0,↓reduceIte,Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel]
     rw[show j+1+k=j+k+1 by omega]
     push_cast
     rw[pow_succ,hC1,hC2,hD1,hD2,hsZ]
     field_simp
     ring
  have hsum:(n:ℤ)*J (n - 1) k - ((k:ℤ) - (n:ℤ))*J n k -
    (4*(n:ℤ) - 2*(k:ℤ))*J n (k+1)=0:=by
   rw[hJ1,hJ2,J,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
   rw[sum_congr rfl hterm,htel]
  linarith
lemma s119 (n k:ℕ) :
  2*((n:ℤ) - (k:ℤ) - 1)*J n (k+2) =
   -((n:ℤ) - (k:ℤ))*J n k+(4*(n:ℤ) - 3*(k:ℤ) - 1)*J n (k+1):=by
 by_cases hkn:n≤ k+1
 ·by_cases h1:n < k
  ·rw[J_gt n k h1,J_gt n (k+1) (by omega),J_gt n (k+2) (by omega)];ring
  ·by_cases h2:n=k
   ·subst h2
    rw[s80,J_gt n (n+1) (by omega),J_gt n (n+2) (by omega)];ring
   ·have h3:n=k+1:=by omega
    subst h3
    have hk:k=k+1 - 1:=by omega
    rw[J_gt (k+1) (k+2) (by omega),s80,show J (k+1) k=(k+1:ℤ)+2 by
     simpa using s128 (k+1) (by omega)]
    push_cast;ring
 ·push Not at hkn
  set s:=n - k with hs_def
  have hs : 2≤ s:=by omega
  have hsub1:n - (k+1)=s - 1:=by omega
  have hsub2:n - (k+2)=s - 2:=by omega
  have hJ1:J n (k+1)=∑ j∈range (s+1),if j=0 then 0 else (n.choose (j+k):ℤ)*((s - 1).choose (j - 1):ℤ)*2^(j - 1):=by
   rw[J,hsub1]
   conv_rhs=>rw[show s+1=(s - 1+1)+1 by omega,sum_range_succ']
   simp only[↓reduceIte,add_zero,Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel]
   apply sum_congr rfl;intro j _
   rw[show j+1+k=j+(k+1) by omega]
  have hJ2:J n (k+2)=∑ j∈range (s+1),if j≤ 1 then 0 else (n.choose (j+k):ℤ)*((s - 2).choose (j - 2):ℤ)*2^(j - 2):=by
   rw[J,hsub2]
   conv_rhs=>rw[show s+1=(s - 2+1)+2 by omega,sum_range_succ',sum_range_succ']
   simp only[show (0:ℕ)≤ 1 by omega,show (1:ℕ)≤ 1 by omega,↓reduceIte,add_zero]
   apply sum_congr rfl;intro j _
   have hgt : ¬ (j+1+1≤ 1):=by omega
   simp only[hgt,↓reduceIte,show j+1+1+k=j+(k+2) by omega,show j+1+1 - 2=j by omega]
  let gk:ℕ→ ℤ:=fun j =>
   if j=0 then 0 else ((j+k:ℕ):ℤ)*(n.choose (j+k):ℤ)*((s - 1).choose (j - 1):ℤ)*2^(j - 1)
  have htel : ∑ j∈range (s+1),(gk (j+1) - gk j)=0:=by
   rw[sum_range_sub gk (s+1)]
   have h0:gk 0=0:=rfl
   have htop:gk (s+1)=0:=by
    simp only[gk,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
    rw[Nat.choose_eq_zero_of_lt (by omega:s - 1 < s)];simp
   rw[h0,htop,sub_zero]
  have hterm:∀ j∈range (s+1),((n:ℤ) - (k:ℤ))*((n.choose (j+k):ℤ)*(s.choose j:ℤ)*2^j) -
    (4*(n:ℤ) - 3*(k:ℤ) - 1)*(if j=0 then 0 else (n.choose (j+k):ℤ)*((s - 1).choose (j - 1):ℤ)*2^(j - 1))+2*((n:ℤ) - (k:ℤ) - 1)*(if j≤ 1 then 0 else (n.choose (j+k):ℤ)*((s - 2).choose (j - 2):ℤ)*2^(j - 2)) =
    gk (j+1) - gk j:=by
   intro j hj
   rw[mem_range] at hj
   have hsZ:(s:ℚ)=(n:ℚ) - (k:ℚ):=by exact_mod_cast (by omega:(s:ℤ)=(n:ℤ) - (k:ℤ))
   have hc_step:((j+1+k:ℕ):ℤ)*(n.choose (j+1+k):ℤ) =
     (n.choose (j+k):ℤ)*((n:ℤ) - ((j+k:ℕ):ℤ)):=by
    rw[show j+1+k=j+k+1 by omega,mul_comm]
    exact s15 n (j+k)
   by_cases hj0:j=0
   ·subst hj0
    simp only[gk,↓reduceIte,Nat.zero_add,zero_le,mul_zero,sub_zero,add_zero,one_ne_zero,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
    simp only[Nat.zero_add] at hc_step
    linarith
   ·by_cases hj1:j=1
    ·subst hj1
     simp only[gk,one_ne_zero,le_refl,↓reduceIte,mul_zero,add_zero,Nat.sub_self,Nat.choose_zero_right,Nat.choose_one_right,pow_zero,pow_one,mul_one,Nat.cast_one,show (1+1:ℕ)=2 by rfl,show 2 - 1=1 by rfl]
     have hc1:((1+1+k:ℕ):ℤ)*(n.choose (1+1+k):ℤ) =
       (n.choose (1+k):ℤ)*((n:ℤ) - ((1+k:ℕ):ℤ)):=hc_step
     have hsZi:(s:ℤ)=(n:ℤ) - (k:ℤ):=by omega
     have hs1i:((s - 1:ℕ):ℤ)=(n:ℤ) - (k:ℤ) - 1:=by omega
     rw[show ((1+1+k:ℕ):ℤ)*(n.choose (1+1+k):ℤ)*((s - 1:ℕ):ℤ)*2 =
       (((1+1+k:ℕ):ℤ)*(n.choose (1+1+k):ℤ))*((s - 1:ℕ):ℤ)*2 by ring,
      hc1,hsZi,hs1i]
     push_cast;ring
    ·have hge2 : 2≤ j:=by omega
     have hnotle : ¬ (j≤ 1):=by omega
     have h2pow0:(2:ℚ)^j=4*2^(j - 2):=by
      conv_lhs=>rw[show j=(j - 2)+2 by omega,pow_add]
      ring
     have h2pow1:(2:ℚ)^(j - 1)=2*2^(j - 2):=by
      conv_lhs=>rw[show j - 1=(j - 2)+1 by omega,pow_succ]
      ring
     have hb1:((s - 1).choose (j - 1):ℚ)*((j:ℚ) - 1) =
       ((s - 2).choose (j - 2):ℚ)*((s:ℚ) - 1):=by
      have hz:=s13 (s - 1) (j - 2) (by omega)
      have h1:j - 2+1=j - 1:=by omega
      have h2:s - 1 - 1=s - 2:=by omega
      rw[h1,h2] at hz
      have hq:((s - 1).choose (j - 1):ℚ)*((j - 1:ℕ):ℚ) =
        ((s - 2).choose (j - 2):ℚ)*((s - 1:ℕ):ℚ):=by exact_mod_cast hz
      rw[Nat.cast_sub (by omega : 1≤ j),Nat.cast_sub (by omega : 1≤ s)] at hq
      simpa using hq
     have hb2:(s.choose j:ℚ)*(j:ℚ)=((s - 1).choose (j - 1):ℚ)*(s:ℚ):=by
      have hz:=s13 s (j - 1) (by omega)
      have h1:j - 1+1=j:=by omega
      rw[h1] at hz
      exact_mod_cast hz
     have hb3:((s - 1).choose j:ℚ)*(j:ℚ) =
       ((s - 1).choose (j - 1):ℚ)*((s:ℚ) - (j:ℚ)):=by
      have hz:=s15 (s - 1) (j - 1)
      have h1:j - 1+1=j:=by omega
      rw[h1] at hz
      have hq:((s - 1).choose j:ℚ)*(j:ℚ) =
        ((s - 1).choose (j - 1):ℚ)*(((s - 1:ℕ):ℚ) - ((j - 1:ℕ):ℚ)):=by
       exact_mod_cast hz
      have hsub:((s - 1:ℕ):ℚ) - ((j - 1:ℕ):ℚ)=(s:ℚ) - (j:ℚ):=by
       rw[Nat.cast_sub (by omega : 1≤ s),Nat.cast_sub (by omega : 1≤ j)];simp
      rw[hsub] at hq;exact hq
     have hjpos:(j:ℚ)≠0:=Nat.cast_ne_zero.mpr hj0
     have hj1pos:(j:ℚ) - 1≠0:=by
      have:(2:ℚ)≤ (j:ℚ):=by exact_mod_cast hge2
      linarith
     have hB1:((s - 1).choose (j - 1):ℚ) =
       ((s - 2).choose (j - 2):ℚ)*((s:ℚ) - 1) / ((j:ℚ) - 1):=by
      field_simp;linarith
     have hB2:(s.choose j:ℚ) =
       ((s - 2).choose (j - 2):ℚ)*((s:ℚ) - 1)*(s:ℚ) / ((j:ℚ)*((j:ℚ) - 1)):=by
      have:(s.choose j:ℚ)=((s - 1).choose (j - 1):ℚ)*(s:ℚ) / (j:ℚ):=by
       field_simp;linarith
      rw[this,hB1];field_simp
     have hB3:((s - 1).choose j:ℚ) =
       ((s - 2).choose (j - 2):ℚ)*((s:ℚ) - 1)*((s:ℚ) - (j:ℚ)) /
        ((j:ℚ)*((j:ℚ) - 1)):=by
      have:((s - 1).choose j:ℚ) =
        ((s - 1).choose (j - 1):ℚ)*((s:ℚ) - (j:ℚ)) / (j:ℚ):=by
       field_simp;linarith
      rw[this,hB1];field_simp
     have hc_q:((j+1+k:ℕ):ℚ)*(n.choose (j+1+k):ℚ) =
       (n.choose (j+k):ℚ)*((n:ℚ) - (j:ℚ) - (k:ℚ)):=by
      have hq:((j+1+k:ℕ):ℚ)*(n.choose (j+1+k):ℚ) =
        (n.choose (j+k):ℚ)*((n:ℚ) - ((j+k:ℕ):ℚ)):=by exact_mod_cast hc_step
      push_cast at hq ⊢;linarith
     apply Int.cast_injective (α:=ℚ)
     simp only[gk,hj0,hnotle,↓reduceIte,Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel]
     push_cast
     have hmul_lhs:((j:ℚ)+1+(k:ℚ))*(n.choose (j+1+k):ℚ)*((s - 1).choose j:ℚ)*2^j =
       (((j+1+k:ℕ):ℚ)*(n.choose (j+1+k):ℚ))*((s - 1).choose j:ℚ)*2^j:=by push_cast;ring
     rw[hmul_lhs,hc_q,h2pow0,h2pow1,hB1,hB2,hB3,hsZ]
     field_simp
     ring
  have hsum:((n:ℤ) - (k:ℤ))*J n k - (4*(n:ℤ) - 3*(k:ℤ) - 1)*J n (k+1)+2*((n:ℤ) - (k:ℤ) - 1)*J n (k+2)=0:=by
   rw[hJ1,hJ2,J,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
   rw[sum_congr rfl hterm,htel]
  linarith
lemma s90 (m k:ℕ) (hm : 1≤ m) :
  (m:ℤ)*((m:ℤ) - (k:ℤ) - 1)*J (m - 1) (k+1) =
   -(2*(m:ℤ) - (k:ℤ) - 1)*((m:ℤ) - (k:ℤ))*J m k+(-((m:ℤ) - (k:ℤ) - 1)^2+(2*(m:ℤ) - (k:ℤ) - 1)*(4*(m:ℤ) - 3*(k:ℤ) - 1))*J m (k+1):=by
 have h1:=s103 m (k+1) hm
 have h2:=s119 m k
 push_cast at h1 ⊢
 linear_combination ((m:ℤ) - (k:ℤ) - 1)*h1+(2*(m:ℤ) - (k:ℤ) - 1)*h2
abbrev s1:=List ℤ
abbrev s6:=List s1
def s2:s1→ ℤ→ ℤ
 | [],_=>0
 | a :: ps,x=>a+x*s2 ps x
def s4:s6→ ℤ→ ℤ→ ℤ
 | [],_,_=>0
 | r :: rs,x,y=>s2 r x+y*s4 rs x y
def add1:s1→ s1→ s1
 | [],q=>q
 | a :: ps,[]=>a :: ps
 | a :: ps,b :: qs=>(a+b) :: add1 ps qs
def sub1:s1→ s1→ s1
 | [],q=>q.map (- ·)
 | a :: ps,[]=>a :: ps
 | a :: ps,b :: qs=>(a - b) :: sub1 ps qs
def s18 (c:ℤ):s1→ s1:=List.map (c*·)
def mul1:s1→ s1→ s1
 | [],_=>[]
 | a :: ps,q=>add1 (s18 a q) (0 :: mul1 ps q)
def s21:s1→ Bool
 | []=>true
 | a :: ps=>a == 0 && s21 ps
def eq1:s1→ s1→ Bool
 | [],q=>s21 q
 | a :: ps,[]=>a == 0 && s21 ps
 | a :: ps,b :: qs=>a == b && eq1 ps qs
def s27 (d:ℤ):s1→ s1
 | []=>[]
 | a :: ps=>add1 [a] (mul1 [d,1] (s27 d ps))
def add2:s6→ s6→ s6
 | [],q=>q
 | r :: rs,[]=>r :: rs
 | r :: rs,s :: ss=>add1 r s :: add2 rs ss
def s26 (w:s1):s6→ s6:=List.map (mul1 w)
def mul2:s6→ s6→ s6
 | [],_=>[]
 | r :: rs,q=>add2 (s26 r q) ([] :: mul2 rs q)
def s56:s6→ Bool
 | []=>true
 | r :: rs=>s21 r && s56 rs
def eq2:s6→ s6→ Bool
 | [],q=>s56 q
 | r :: rs,[]=>s21 r && s56 rs
 | r :: rs,s :: ss=>eq1 r s && eq2 rs ss
def s51:s6→ s6
 | []=>[]
 | r :: rs =>
  let s:=s51 rs
  add2 [r] (add2 s ([] :: s))
lemma s20 (p:s1) (h:s21 p=true) (x:ℤ):s2 p x=0:=by
 induction p with
 | nil=>rfl
 | cons a ps ih =>
  simp only[s21,Bool.and_eq_true,beq_iff_eq] at h
  simp[s2,h.1,ih h.2]
lemma s28 (p q:s1) (x:ℤ):s2 (add1 p q) x=s2 p x+s2 q x:=by
 induction p generalizing q with
 | nil=>simp[add1,s2]
 | cons a ps ih =>
  cases q with
  | nil=>simp[add1,s2]
  | cons b qs=>simp only[add1,s2,ih];ring
lemma s50 (c:ℤ) (p:s1) (x:ℤ):s2 (s18 c p) x=c*s2 p x:=by
 induction p with
 | nil=>simp[s18,s2]
 | cons a ps ih=>simp only[s18,List.map_cons,s2];rw[← s18,ih];ring
lemma s17 (p q:s1) (x:ℤ):s2 (mul1 p q) x=s2 p x*s2 q x:=by
 induction p with
 | nil=>simp[mul1,s2]
 | cons a ps ih=>simp only[mul1,s28,s50,s2,ih];ring
lemma s91 (p q:s1) (h:eq1 p q=true) (x:ℤ):s2 p x=s2 q x:=by
 induction p generalizing q with
 | nil=>simp[s2,s20 q h x]
 | cons a ps ih =>
  cases q with
  | nil =>
   simp only[eq1,Bool.and_eq_true,beq_iff_eq] at h
   simp[s2,h.1,s20 ps h.2 x]
  | cons b qs =>
   simp only[eq1,Bool.and_eq_true,beq_iff_eq] at h
   simp only[s2,h.1,ih qs h.2]
lemma s40 (d:ℤ) (p:s1) (x:ℤ):s2 (s27 d p) x=s2 p (x+d):=by
 induction p with
 | nil=>simp[s27,s2]
 | cons a ps ih=>simp only[s27,s28,s17,s2,ih];ring
lemma s60 (p:s6) (h:s56 p=true) (x y:ℤ):s4 p x y=0:=by
 induction p with
 | nil=>rfl
 | cons r rs ih =>
  simp only[s56,Bool.and_eq_true] at h
  simp[s4,s20 r h.1 x,ih h.2]
lemma s41 (p q:s6) (x y:ℤ):s4 (add2 p q) x y=s4 p x y+s4 q x y:=by
 induction p generalizing q with
 | nil=>simp[add2,s4]
 | cons r rs ih =>
  cases q with
  | nil=>simp[add2,s4]
  | cons s ss=>simp only[add2,s4,s28,ih];ring
lemma s75 (w:s1) (p:s6) (x y:ℤ) :
  s4 (s26 w p) x y=s2 w x*s4 p x y:=by
 induction p with
 | nil=>simp[s26,s4]
 | cons r rs ih =>
  simp only[s26,List.map_cons,s4,s17]
  rw[← s26,ih];ring
lemma s65 (p q:s6) (x y:ℤ):s4 (mul2 p q) x y=s4 p x y*s4 q x y:=by
 induction p with
 | nil=>simp[mul2,s4]
 | cons r rs ih=>simp only[mul2,s41,s75,s4,s2,ih];ring
lemma s22 (p q:s6) (h:eq2 p q=true) (x y:ℤ):s4 p x y=s4 q x y:=by
 induction p generalizing q with
 | nil=>simp[s4,s60 q h x y]
 | cons r rs ih =>
  cases q with
  | nil =>
   simp only[eq2,Bool.and_eq_true] at h
   simp[s4,s20 r h.1 x,s60 rs h.2 x y]
  | cons s ss =>
   simp only[eq2,Bool.and_eq_true] at h
   simp only[s4,s91 r s h.1 x,ih ss h.2]
lemma s84 (p:s6) (x y:ℤ):s4 (s51 p) x y=s4 p x (y+1):=by
 induction p with
 | nil=>simp[s51,s4]
 | cons r rs ih =>
  simp only[s51,s41,s4,s2,ih];ring
def s95:s1:=[0,0,0,-36354,109871,-128506,72969,-20150,2170]
def s86:s1:=[0,-26208,-26061,166680,118091,-458088,-162682,531960,-190960]
def s97:s1:=[64116,341682,358373,-1178864,-2700485,288114,5165636,4626440,1245580]
def s100:s1:=[-1892592,-17468154,-66843483,-138042022,-167951947,-123361108,-53540422,-12589720,-1232560]
def s99:s1:=[24663528,120807774,249632685,283778640,194075190,81873828,20850939,2937870,175770]
def s108:List s1:=[s95,s86,s97,s100,s99]
def s98:s6:=[
 [0,0,0,0,292283976960,-4634586450432,33714707645952,-149612303439360,454174116627600,-1002318720334272,1667914814916744,-2141682832708376,2153110966336296,-1708987907076648,1074479784099448,-534319764770744,208779195173608,-63282950589304,14564132436192,-2457526817616,286511018432,-20608819840,688775360],[0,0,0,-1169135907840,19889951397120,-154477332163008,728840581418592,-2343952335612528,5462617038365016,-9570967017780808,12903907205998376,-13585509604356632,11264370419945528,-7380628566405720,3816329229789176,-1547237671098440,485635113981296,-115515677935104,20110173587936,-2414875083920,178632371360,-6130510400],[0,0,1753703861760,-33212292066720,283340016262368,-1453448630889576,5040880356639672,-12584988813253824,23488554342812754,-33570100136684146,37305420653910842,-32523866526319202,22330045907355574,-12061121856836958,5093462539008646,-1660954132209998,409498944981040,-73730806894384,9138614924576,-696458284680,24583027280],[0,-1169135907840,26644021732224,-262908218807424,1520464086533664,-5840219489730336,15937714230343272,-32187424800044580,49376481542412272,-58502362499197316,54073803431724572,-39169984418194164,22227963348341284,-9825696052129764,3342856142591444,-857324498447384,160148546638012,-20544331501256,1616929889080,-58822068480],[292283976960,-10037710797120,127723604554368,-887553698569776,3936113567750880,-12089134297740636,26994379804883258,-45188021480670820,57833348693023342,-57273539609041396,44153726911869098,-26516053609807172,12344444325817886,-4404610975039504,1180380931360444,-229653380929328,30594839933420,-2494072979480,93751334600],
 [1350663299712,-29988106006464,283697113492224,-1556123644302480,5619796590839112,-14302738404492024,26718168615546256,-37577580879263432,40418496077962400,-33530178357018408,21504657714010636,-10624543519856928,4001611380619984,-1126760364018648,229408475417092,-31868263083904,2700238829160,-105195298320],[2594840612976,-45082543112568,346488473987568,-1576930167551286,4782138618337155,-10283353911911070,16263639647063336,-19340024642940158,17509937460179177,-12131515615435202,6421224307102692,-2573146949113958,766365072949368,-164206413775522,23899634038880,-2113395768860,85623165600],[2697743931840,-39041423749152,253392749934264,-981263296884492,2540151597273408,-4662189574724160,6274920534531024,-6313811275330152,4794260243737672,-2750590587202296,1184033827189560,-375980190021820,85344217611688,-13086655059096,1213287699280,-51315430880],[1673392112928,-20783318279652,116258339811906,-388317233854908,865236139670448,-1360687182869700,1558118538664076,-1320640298962444,833261700604484,-389823130524000,133230731761570,-32286449271520,5248884310252,-512836072720,22737450960],[649077385536,-7034561129376,34298925534072,-99475432360092,191271948313032,-257374149303132,249360658480392,-176209119476956,90876003909160,-33808015651732,8825556486864,-1532100387992,158649409280,-7406574560],[160462849392,-1532556041598,6550258587651,-16521990704766,27348177019239,-31277318032566,25344711899535,-14668416620414,6021744004093,-1711329788816,319827177058,-35320115360,1744532440],[25169792256,-212987966184,799038091476,-1747404345528,2470719663972,-2370746660352,1575861303508,-726170948792,227536218556,-46213142984,5480885560,-287863520],[2418087168,-18157657896,59618816532,-112101428088,133477926300,-105200858736,55644747972,-19530838824,4359684996,-559700040,31430280],
 [129330432,-860365800,2454621732,-3910307400,3831724440,-2400136704,963581580,-239727744,33625080,-2031120],[2939328,-17237934,42205455,-55617840,43264530,-20461356,5778513,-895590,58590]
]
def s101:s6:=[
 [0,0,0,0,-2338271815680,36273633103872,-258864598217088,1129696197713856,-3379855614992352,7365180882650256,-12121750849041392,15416165321748048,-15369099817925712,12109860071133680,-7565019283009008,3740791301563120,-1454426952657872,438920625011904,-100622851026144,16920462340288,-1966626184896,141072915200,-4703310080],[0,0,0,8183951354880,-138166436102400,1065272881447872,-4992416438639616,15958512982424304,-36990587062986048,64499939040432800,-86592985939280480,90827417781349240,-75062920992798328,49041615684081160,-25294413127134248,10232427688859912,-3205481152230136,761183279324600,-132318277450328,15868412379056,-1172472945520,40197913280],[0,0,-10522223170560,202260162882816,-1741824754163136,8990103840660288,-31308466122278928,78386041790234352,-146591570553471528,209813437128929848,-233411813783426824,203666216438834312,-139927637017698568,75622897995419256,-31952198341569016,10424323412951848,-2571182770356528,463138285077936,-57427230703632,4378286924480,-154601146560],[0,5845679539200,-140518203072768,1432862318424960,-8471523088277280,33056151906331152,-91274738239175256,186017367277315820,-287424819756350256,342559064021906240,-318185008759862680,231448503803283912,-131813599818570056,58450487395801200,-19941165448530864,5126948712595804,-959869952101256,123386756098464,-9729247159360,354547394320],[-1169135907840,45553496387328,-617398271518464,4463458617285792,-20347733142770832,63786888361267128,-144710771552667140,245339853178197248,-317286656035539952,316971622741122520,-246186324829878456,148797459610625680,-69662199721310288,24979701151969280,-6723893675352644,1313389737292816,-175599755154272,14361373196720,-541439668560],
 [-5402653198848,130331786477760,-1299649301193312,7396915960041408,-27460586795992344,71411052484823340,-135736643310946840,193664905082189740,-210837913259116952,176721769514695284,-114359221219106728,56944147780234296,-21596184518200960,6118524729933336,-1252618631907864,174873330550396,-14883897311320,582209619880],[-10379362451904,191121148177632,-1531691663751360,7197045676653528,-22385193227204652,49142579688586224,-79075733470982828,95423105170070912,-87491248674215364,61286798721534688,-32753714895606584,13237814188496344,-3972747400294472,857044362749320,-125505888974780,11159714483800,-454395092200],[-10790975727360,162859263448320,-1092377885770224,4344832047279384,-11500568493227712,21510862733195568,-29426430514079784,30030348187292504,-23087337188398688,13391591491890912,-5820940315954360,1864502669453280,-426529476569168,65862482798688,-6144774377920,261369451840],[-6693568451712,85729582660752,-492042911984136,1679993072599248,-3815337115650816,6101079637564440,-7089931820555000,6088250367370192,-3886265361945104,1837055221730056,-633711604188944,154855161222448,-25364304509088,2494922279040,-111288085440],[-2596309542144,28780095915072,-143141114421720,422573258638188,-825563560038336,1126884318221124,-1105941341356008,790605944163004,-412005277579648,154717600137148,-40730300246400,7124368184312,-742752857600,34887107360],[-641851397568,6230903335416,-27034605617580,69148168407288,-115942848635268,134178828992352,-109908527559948,64237029642168,-26605721082780,7621766805288,-1434671311368,159458521680,-7921263840],[-100679169024,861624213408,-3267771868656,7221418169184,-10312398748440,9987073761048,-6695275797856,3109263732992,-981096877528,200519339000,-23915304640,1262332400],[-9672348672,73147953312,-241893214704,458086295808,-549215291160,435685389984,-231833422464,81813990768,-18351422856,2366135760,-133376880],
 [-517321728,3453220512,-9887438664,15810051420,-15549369120,9773604936,-3936171744,982025028,-138082680,8358840],[-11757312,68951736,-168821820,222471360,-173058120,81845424,-23114052,3582360,-234360]
]
def s102:s6:=[
 [0,0,0,0,4676543631360,-70936437730176,496533278962944,-2130972975057888,6283873493989056,-13522500522534816,22013850045843576,-27731666546990904,27418428853906376,-21447633016726376,13313268669289048,-6546464596483096,2532749176448664,-761013268787736,173789892183376,-29123866810096,3374664081728,-241416284480,8029069440],[0,0,0,-14029630894080,236031508300032,-1812266624560896,8456665004032320,-26918778784318848,62149070570508000,-107973433253219376,144476906332275920,-151089584184491648,124532408056662624,-81168804036520032,41776649453541920,-16868566751627648,5275675839437152,-1250961676780144,217179823237968,-26016227284224,1920363462880,-65781761920],[0,0,15198766801920,-299404546598016,2618930689000704,-13658475265697376,47910219987293280,-120570227280462240,226335010942967480,-324873320332088696,362211754379796112,-316607927283223240,217836210367931584,-117870014735280152,49854110224578352,-16279611582459928,4018686642742184,-724411700748080,89885879096288,-6857354975200,242285430240],[0,-7014815447040,179862972415488,-1907147044196352,11574697223046528,-46017883002949632,128856782633018688,-265475657400500224,413764702023791888,-496627428439683264,464009507647218992,-339205333358957280,194011133765816656,-86352224343249984,29557172293343504,-7621521141007520,1430657583443360,-184341633214976,14567088003840,-531895262080],[1169135907840,-50956149586176,734281487271360,-5526093962291040,25925951752908768,-83054544551807256,191652717258423404,-329412374559560424,430864934926825056,-434553992887804568,340264186081252508,-207109366845301176,97559681144942808,-35173612155727752,9513676959507384,-1866387261679912,250511565491704,-20560626818400,777657292720],
 [5402653198848,-140711148929664,1475301124145088,-8704647183478464,33214218834642480,-88271241668268168,170784296547298912,-247294991499392016,272614454095765472,-230973090003972872,150870071649169520,-75743487870598432,28935289783807552,-8251047676618704,1699032871271552,-238438873906256,20390297531680,-801030640480],[10379362451904,-201912123904992,1684123000004160,-8160851182049640,26018331622526484,-58296143444628024,95431606550541368,-116866780273791944,108526168545486660,-76873230326010664,41489195168011440,-16915251213742152,5116055716365480,-1111429100261256,163785225034440,-14646406796160,599438803600],[10790975727360,-169552831900032,1173781081345536,-4790491767976320,12957121487543904,-24686583410707056,34314538259635392,-35511293028339472,27639149634988896,-16207737822961328,7113900120148672,-2298575759106416,529956821214400,-82411233667552,7737684002560,-331015896960],[6693568451712,-88325892202896,519694316118216,-1812477810183336,4192906576690476,-6814527936970248,8033578980016796,-6987294769826632,4511333695412732,-2154436382988312,750046106161868,-184801165779008,30494820268840,-3019691563680,135508688000],[2596309542144,-29421947312640,149187205876176,-448059978505224,888965560863504,-1230395635027656,1222732552390224,-884008517124232,465384404443088,-176369538034008,46814393073856,-8249459698768,865790806080,-40909603840],[641851397568,-6331582504440,27877849233228,-72278982369432,122718162530844,-143659296134136,118913145343116,-70164140420824,29311739265428,-8462322488320,1604021164856,-179395636000,8961370880],[100679169024,-871296562080,3339908693136,-7456613390208,10751461520976,-10506126823008,7101543394000,-3322751985152,1055575825456,-217052560832,26027237920,-1380397760],[9672348672,-73665275040,245322920592,-467835831000,564687698940,-450789816384,241260911160,-85586471664,19287219780,-2497053720,141267000],
 [517321728,-3464977824,9956390400,-15978873240,15771840480,-9946663056,4018017168,-1005139080,141665040,-8593200],[11757312,-68951736,168821820,-222471360,173058120,-81845424,23114052,-3582360,234360]
]
def F0_0:s6:=[
 [1]
]
def F0_1:s6:=[]
def F1_0:s6:=[
 [0,0,-1],[0,2],[-1]
]
def F1_1:s6:=[
 [0,0,4],[0,-6],[2]
]
def F2_0:s6:=[
 [0,0,-3,10,-7],[0,6,-24,20],[-3,18,-20],[-4,8],[-1]
]
def F2_1:s6:=[
 [0,0,12,-36,24],[0,-18,72,-60],[6,-44,52],[8,-18],[2]
]
def F3_0:s6:=[
 [0,0,-52,236,-345,202,-41],[0,104,-572,996,-680,158],[-52,436,-1018,868,-241],[-100,428,-518,184],[-61,142,-73],[-14,14],[-1]
]
def F3_1:s6:=[
 [0,0,208,-872,1224,-700,140],[0,-312,1744,-3060,2100,-490],[104,-1072,2692,-2384,678],[200,-978,1268,-470],[122,-312,170],[28,-30],[2]
]
def F4_0:s6:=[
 [0,0,-2268,11964,-22927,21256,-10278,2492,-239],[0,4536,-29124,66500,-71860,39756,-10864,1160],[-2268,22356,-68534,92600,-61330,19484,-2368],[-5196,29276,-56330,47960,-18520,2640],[-4315,16020,-19892,10004,-1746],[-1686,4112,-3046,696],[-328,480,-162],[-30,20],[-1]
]
def F4_1:s6:=[
 [0,0,9072,-44712,82584,-74880,35688,-8568,816],[0,-13608,89424,-206460,224640,-124908,34272,-3672],[4536,-55104,182428,-256680,174420,-56424,6952],[10392,-67182,138960,-123780,49320,-7196],[8630,-35412,46804,-24576,4428],[3372,-8880,6936,-1648],[656,-1020,360],[60,-42],[2]
]
def H0_0:s6:=[]
def H0_1:s6:=[
 [0,1],[-1]
]
def H1_0:s6:=[
 [0,0,1,-2],[0,-2,5],[1,-4],[1]
]
def H1_1:s6:=[
 [0,0,-4,7],[0,6,-15],[-2,10],[-2]
]
def H2_0:s6:=[
 [0,0,8,-32,36,-12],[0,-16,78,-106,42],[8,-60,111,-56],[14,-48,35],[7,-10],[1]
]
def H2_1:s6:=[
 [0,0,-32,117,-126,41],[0,48,-237,324,-129],[-16,148,-294,154],[-28,110,-86],[-14,22],[-2]
]
def H3_0:s6:=[
 [0,0,228,-1124,1917,-1476,525,-70],[0,-456,2744,-5608,5067,-2078,315],[228,-2116,5842,-6644,3286,-584],[496,-2528,4118,-2636,574],[377,-1192,1120,-320],[127,-236,100],[19,-16],[1]
]
def H3_1:s6:=[
 [0,0,-912,4180,-6860,5163,-1810,239],[0,1368,-8412,17368,-15795,6510,-991],[-456,5224,-15564,18424,-9348,1692],[-992,5810,-10176,6816,-1532],[-754,2638,-2640,788],[-254,510,-228],[-38,34],[-2]
]
def s3 (n:ℤ):ℕ→ ℤ
 | 0=>1
 | j+1=>s3 n j*(n - (j:ℤ))
lemma s85 :
  let step (j:ℤ) (f0 f1 h0 h1 nf0 nf1 nh0 nh1:s6):Bool :=
   let mk:s6:=[[-j,1],[-1]]
   let mk1:s6:=[[-j - 1,1],[-1]]
   let twomk1:s6:=[[-2*j - 1,2],[-1]]
   let fourm2k:s6:=[[-4*j,4],[-2]]
   let fourm3k1:s6:=[[-4*j - 1,4],[-3]]
   let cff:=mul2 [[-1]] (mul2 mk mk)
   let chf:=mul2 [[-1]] (mul2 twomk1 (mul2 mk mk))
   let chh:=add2 (mul2 [[-1]] (mul2 mk1 mk1)) (mul2 twomk1 fourm3k1)
   eq2 nf0 (add2 (mul2 cff f0) (mul2 fourm2k h0)) &&
   eq2 nf1 (add2 (mul2 cff f1) (mul2 fourm2k h1)) &&
   eq2 nh0 (add2 (mul2 chf f0) (mul2 chh h0)) &&
   eq2 nh1 (add2 (mul2 chf f1) (mul2 chh h1))
  let stepF (j:ℤ) (f0 f1 h0 h1 nf0 nf1:s6):Bool :=
   let mk:s6:=[[-j,1],[-1]]
   let fourm2k:s6:=[[-4*j,4],[-2]]
   let cff:=mul2 [[-1]] (mul2 mk mk)
   eq2 nf0 (add2 (mul2 cff f0) (mul2 fourm2k h0)) &&
   eq2 nf1 (add2 (mul2 cff f1) (mul2 fourm2k h1))
  (step 0 F0_0 F0_1 H0_0 H0_1 F1_0 F1_1 H1_0 H1_1 &&
   step 1 F1_0 F1_1 H1_0 H1_1 F2_0 F2_1 H2_0 H2_1 &&
   step 2 F2_0 F2_1 H2_0 H2_1 F3_0 F3_1 H3_0 H3_1 &&
   stepF 3 F3_0 F3_1 H3_0 H3_1 F4_0 F4_1)=true:=by decide
lemma s30 (n k:ℕ) (j:ℕ) (hj:j < n)
  (f0 f1 h0 h1 nf0 nf1 nh0 nh1:s6)
  (hF:s3 n j*s3 ((n:ℤ) - k) j*J (n - j) k =
     s4 f0 n k*J n k+s4 f1 n k*J n (k+1))
  (hH:s3 n j*s3 ((n:ℤ) - k) (j+1)*J (n - j) (k+1) =
     s4 h0 n k*J n k+s4 h1 n k*J n (k+1))
  (hc1:eq2 nf0 (add2 (mul2 (mul2 [[-1]] (mul2 [[-(j:ℤ),1],[-1]] [[-(j:ℤ),1],[-1]])) f0)
       (mul2 [[-(4*(j:ℤ)),4],[-2]] h0))=true)
  (hc2:eq2 nf1 (add2 (mul2 (mul2 [[-1]] (mul2 [[-(j:ℤ),1],[-1]] [[-(j:ℤ),1],[-1]])) f1)
       (mul2 [[-(4*(j:ℤ)),4],[-2]] h1))=true)
  (hc3:eq2 nh0 (add2 (mul2 (mul2 [[-1]] (mul2 [[-(2*(j:ℤ)) - 1,2],[-1]]
       (mul2 [[-(j:ℤ),1],[-1]] [[-(j:ℤ),1],[-1]]))) f0)
       (mul2 (add2 (mul2 [[-1]] (mul2 [[-(j:ℤ) - 1,1],[-1]] [[-(j:ℤ) - 1,1],[-1]]))
        (mul2 [[-(2*(j:ℤ)) - 1,2],[-1]] [[-(4*(j:ℤ)) - 1,4],[-3]])) h0))=true)
  (hc4:eq2 nh1 (add2 (mul2 (mul2 [[-1]] (mul2 [[-(2*(j:ℤ)) - 1,2],[-1]]
       (mul2 [[-(j:ℤ),1],[-1]] [[-(j:ℤ),1],[-1]]))) f1)
       (mul2 (add2 (mul2 [[-1]] (mul2 [[-(j:ℤ) - 1,1],[-1]] [[-(j:ℤ) - 1,1],[-1]]))
        (mul2 [[-(2*(j:ℤ)) - 1,2],[-1]] [[-(4*(j:ℤ)) - 1,4],[-3]])) h1))=true) :
  (s3 n (j+1)*s3 ((n:ℤ) - k) (j+1)*J (n - (j+1)) k =
   s4 nf0 n k*J n k+s4 nf1 n k*J n (k+1)) ∧
  (s3 n (j+1)*s3 ((n:ℤ) - k) (j+2)*J (n - (j+1)) (k+1) =
   s4 nh0 n k*J n k+s4 nh1 n k*J n (k+1)):=by
 have hm : 1≤ n - j:=by omega
 have hmj:((n - j:ℕ):ℤ)=(n:ℤ) - (j:ℤ):=by omega
 have hsub:n - j - 1=n - (j+1):=by omega
 have hr1:=s103 (n - j) k hm
 have hr2:=s90 (n - j) k hm
 rw[hsub,hmj] at hr1 hr2
 have e1:=s22 _ _ hc1 n k
 have e2:=s22 _ _ hc2 n k
 have e3:=s22 _ _ hc3 n k
 have e4:=s22 _ _ hc4 n k
 simp only[s41,s65,s4,s2] at e1 e2 e3 e4
 constructor
 ·rw[e1,e2]
  simp only[s3] at hH ⊢
  linear_combination (s3 n j*s3 ((n:ℤ) - k) j*((n:ℤ) - k - j))*hr1+(-((n:ℤ) - k - j)^2)*hF+(4*((n:ℤ) - j) - 2*k)*hH
 ·rw[e3,e4]
  simp only[s3] at hH ⊢
  push_cast
  linear_combination (s3 n j*s3 ((n:ℤ) - k) j*((n:ℤ) - k - j))*hr2+(-(2*((n:ℤ) - j) - k - 1)*((n:ℤ) - k - j)^2)*hF+(-((n:ℤ) - j - k - 1)^2+(2*((n:ℤ) - j) - k - 1)*(4*((n:ℤ) - j) - 3*k - 1))*hH
lemma s106 (n k:ℕ) (j:ℕ) (hj:j < n)
  (f0 f1 h0 h1 nf0 nf1:s6)
  (hF:s3 n j*s3 ((n:ℤ) - k) j*J (n - j) k =
     s4 f0 n k*J n k+s4 f1 n k*J n (k+1))
  (hH:s3 n j*s3 ((n:ℤ) - k) (j+1)*J (n - j) (k+1) =
     s4 h0 n k*J n k+s4 h1 n k*J n (k+1))
  (hc1:eq2 nf0 (add2 (mul2 (mul2 [[-1]] (mul2 [[-(j:ℤ),1],[-1]] [[-(j:ℤ),1],[-1]])) f0)
       (mul2 [[-(4*(j:ℤ)),4],[-2]] h0))=true)
  (hc2:eq2 nf1 (add2 (mul2 (mul2 [[-1]] (mul2 [[-(j:ℤ),1],[-1]] [[-(j:ℤ),1],[-1]])) f1)
       (mul2 [[-(4*(j:ℤ)),4],[-2]] h1))=true) :
  s3 n (j+1)*s3 ((n:ℤ) - k) (j+1)*J (n - (j+1)) k =
   s4 nf0 n k*J n k+s4 nf1 n k*J n (k+1):=by
 have hm : 1≤ n - j:=by omega
 have hmj:((n - j:ℕ):ℤ)=(n:ℤ) - (j:ℤ):=by omega
 have hsub:n - j - 1=n - (j+1):=by omega
 have hr1:=s103 (n - j) k hm
 rw[hsub,hmj] at hr1
 have e1:=s22 _ _ hc1 n k
 have e2:=s22 _ _ hc2 n k
 simp only[s41,s65,s4,s2] at e1 e2
 rw[e1,e2]
 simp only[s3] at hH ⊢
 linear_combination (s3 n j*s3 ((n:ℤ) - k) j*((n:ℤ) - k - j))*hr1+(-((n:ℤ) - k - j)^2)*hF+(4*((n:ℤ) - j) - 2*k)*hH
lemma s109 (n k:ℕ) (hn : 4≤ n) :
  (s3 n 0*s3 ((n:ℤ) - k) 0*J (n - 0) k=s4 F0_0 n k*J n k+s4 F0_1 n k*J n (k+1)) ∧
  (s3 n 1*s3 ((n:ℤ) - k) 1*J (n - 1) k=s4 F1_0 n k*J n k+s4 F1_1 n k*J n (k+1)) ∧
  (s3 n 2*s3 ((n:ℤ) - k) 2*J (n - 2) k=s4 F2_0 n k*J n k+s4 F2_1 n k*J n (k+1)) ∧
  (s3 n 3*s3 ((n:ℤ) - k) 3*J (n - 3) k=s4 F3_0 n k*J n k+s4 F3_1 n k*J n (k+1)) ∧
  (s3 n 4*s3 ((n:ℤ) - k) 4*J (n - 4) k=s4 F4_0 n k*J n k+s4 F4_1 n k*J n (k+1)):=by
 have hchk:=s85
 simp only[Bool.and_eq_true] at hchk
 have hF0:s3 n 0*s3 ((n:ℤ) - k) 0*J (n - 0) k =
   s4 F0_0 n k*J n k+s4 F0_1 n k*J n (k+1):=by
  simp only[s3,F0_0,F0_1,s4,s2,Nat.sub_zero];ring
 have hH0:s3 n 0*s3 ((n:ℤ) - k) 1*J (n - 0) (k+1) =
   s4 H0_0 n k*J n k+s4 H0_1 n k*J n (k+1):=by
  simp only[s3,H0_0,H0_1,s4,s2,Nat.sub_zero];ring
 have ⟨hF1,hH1⟩:=s30 n k 0 (by omega) F0_0 F0_1 H0_0 H0_1 F1_0 F1_1 H1_0 H1_1
  hF0 hH0 hchk.1.1.1.1.1.1 hchk.1.1.1.1.1.2 hchk.1.1.1.1.2 hchk.1.1.1.2
 have ⟨hF2,hH2⟩:=s30 n k 1 (by omega) F1_0 F1_1 H1_0 H1_1 F2_0 F2_1 H2_0 H2_1
  hF1 hH1 hchk.1.1.2.1.1.1 hchk.1.1.2.1.1.2 hchk.1.1.2.1.2 hchk.1.1.2.2
 have ⟨hF3,hH3⟩:=s30 n k 2 (by omega) F2_0 F2_1 H2_0 H2_1 F3_0 F3_1 H3_0 H3_1
  hF2 hH2 hchk.1.2.1.1.1 hchk.1.2.1.1.2 hchk.1.2.1.2 hchk.1.2.2
 have hF4:=s106 n k 3 (by omega) F3_0 F3_1 H3_0 H3_1 F4_0 F4_1
  hF3 hH3 hchk.2.1 hchk.2.2
 exact ⟨hF0,hF1,hF2,hF3,hF4⟩
lemma s78 (n k:ℕ) (j:ℕ) (hj:j≤ n) :
  ((n - j).choose k:ℤ)*s3 n j=(n.choose k:ℤ)*s3 ((n:ℤ) - k) j:=by
 induction j with
 | zero=>simp[s3]
 | succ r ih =>
  have hstep:=s12 (n - r) k (by omega)
  have hsub:n - r - 1=n - (r+1):=by omega
  have hrZ:((n - r:ℕ):ℤ)=(n:ℤ) - (r:ℤ):=by omega
  rw[hsub,hrZ] at hstep
  simp only[s3]
  calc
   ((n - (r+1)).choose k:ℤ)*(s3 n r*((n:ℤ) - (r:ℤ)))
    = (((n - (r+1)).choose k:ℤ)*((n:ℤ) - (r:ℤ)))*s3 n r:=by ring
   _=(((n - r).choose k:ℤ)*(((n:ℤ) - (r:ℤ)) - (k:ℤ)))*s3 n r:=by rw[← hstep]
   _=(((n - r).choose k:ℤ)*s3 n r)*(((n:ℤ) - (k:ℤ)) - (r:ℤ)):=by ring
   _=((n.choose k:ℤ)*s3 ((n:ℤ) - k) r)*(((n:ℤ) - (k:ℤ)) - (r:ℤ)):=by rw[ih (by omega)]
   _=(n.choose k:ℤ)*(s3 ((n:ℤ) - k) r*(((n:ℤ) - (k:ℤ)) - (r:ℤ))):=by ring
def pow1 (p:s1):ℕ→ s1
 | 0=>[1]
 | n+1=>mul1 p (pow1 p n)
def s114:s1:=mul1 [0,1] (mul1 [-1,1] (mul1 [-2,1] [-3,1]))
def s141:s1:=mul1 [-1,1] (mul1 [-2,1] [-3,1])
def s138:s1:=mul1 [-2,1] [-3,1]
def s135:s1:=[-3,1]
def s136:s1:=[1]
def s113:s1:=mul1 s95 (pow1 s114 4)
def s139:s1:=mul1 (s27 (-1) s86) (pow1 s141 4)
def s131:s1:=mul1 (s27 (-2) s97) (pow1 s138 4)
def s134:s1:=mul1 (s27 (-3) s100) (pow1 s135 4)
def s132:s1:=mul1 (s27 (-4) s99) (pow1 s136 4)
def s118:s6:=[[0,1],[-1]]
def s70:s6:=[[-1,1],[-1]]
def s36:s6:=mul2 [[4]] (mul2 s70 s70)
def s14:s6:=mul2 [[4]] (mul2 s118 s118)
def u_p2:s6:=[[0,-1],[1]]
def v_p2:s6:=[[-1,4],[-3]]
def A1_p2:s6:=s51 s98
def B1_p2:s6:=s51 s101
def s133:s6:=s51 s102
def s126:s6:=mul2 s36
 (add2 (s26 s113 (mul2 F0_0 F0_0))
 (add2 (s26 s139 (mul2 F1_0 F1_0))
 (add2 (s26 s131 (mul2 F2_0 F2_0))
 (add2 (s26 s134 (mul2 F3_0 F3_0))
    (s26 s132 (mul2 F4_0 F4_0))))))
def s121:s6:=mul2 s36 (s26 [2]
 (add2 (s26 s113 (mul2 F0_0 F0_1))
 (add2 (s26 s139 (mul2 F1_0 F1_1))
 (add2 (s26 s131 (mul2 F2_0 F2_1))
 (add2 (s26 s134 (mul2 F3_0 F3_1))
    (s26 s132 (mul2 F4_0 F4_1)))))))
def s122:s6:=mul2 s36
 (add2 (s26 s113 (mul2 F0_1 F0_1))
 (add2 (s26 s139 (mul2 F1_1 F1_1))
 (add2 (s26 s131 (mul2 F2_1 F2_1))
 (add2 (s26 s134 (mul2 F3_1 F3_1))
    (s26 s132 (mul2 F4_1 F4_1))))))
def s124:s6 :=
 add2 (mul2 (mul2 [[-1]] s36) ([] :: [] :: s98))
    (mul2 (mul2 s14 (mul2 u_p2 u_p2)) s133)
def s117:s6 :=
 add2 (mul2 (mul2 [[-1]] s36) ([] :: [] :: s101))
    (add2 (mul2 (mul2 s14 (mul2 [[2]] (mul2 s70 u_p2))) B1_p2)
       (mul2 (mul2 s14 (mul2 [[2]] (mul2 u_p2 v_p2))) s133))
def s120:s6 :=
 add2 (mul2 (mul2 [[-1]] s36) ([] :: [] :: s102))
    (add2 (mul2 (mul2 s14 s36) A1_p2)
    (add2 (mul2 (mul2 s14 (mul2 [[2]] (mul2 s70 v_p2))) B1_p2)
       (mul2 (mul2 s14 (mul2 v_p2 v_p2)) s133)))
set_option maxHeartbeats 1200000 in
lemma ct_id0:eq2 s126 s124=true:=by decide
set_option maxHeartbeats 1200000 in
lemma ct_id1:eq2 s121 s117=true:=by decide
set_option maxHeartbeats 1200000 in
lemma ct_id2:eq2 s122 s120=true:=by decide
def s94 (d:ℤ):s6→ s1
 | []=>[]
 | r :: rs=>add1 r (mul1 [d,1] (s94 d rs))
lemma s104 (d:ℤ) (p:s6) (n:ℤ):s2 (s94 d p) n=s4 p n (n+d):=by
 induction p with
 | nil=>simp[s94,s2,s4]
 | cons r rs ih=>simp only[s94,s28,s17,s2,s4,ih];ring
def s67:s1 :=
 add1 (mul1 (mul1 s113 [0,0,1]) (mul1 [2,1] [2,1]))
    (mul1 (s27 (-1) s86) (pow1 s114 4))
def s68:s1 :=
 let a_nn:=s94 0 ([] :: [] :: s98)
 let a_nm1:=s94 (-1) ([] :: [] :: s98)
 let b_nm1:=s94 (-1) ([] :: [] :: s101)
 let c_nm1:=s94 (-1) ([] :: [] :: s102)
 add1 (s18 4 a_nn)
    (s18 (-1) (mul1 [0,0,1]
     (add1 (mul1 a_nm1 (mul1 [2,1] [2,1]))
     (add1 (mul1 b_nm1 [2,1]) c_nm1))))
lemma s105:eq1 s67 s68=true:=by decide
lemma s82 (p:s1) (k:ℕ) (x:ℤ):s2 (pow1 p k) x=(s2 p x)^k:=by
 induction k with
 | zero=>simp[pow1,s2]
 | succ m ih=>simp only[pow1,s17,ih,pow_succ']
def G_ct (n k:ℕ):ℤ :=
 (n.choose k:ℤ)^2*4^k*(k:ℤ)^2*(s4 s98 n k*J n k^2+s4 s101 n k*J n k*J n (k+1)+s4 s102 n k*J n (k+1)^2)
def s8 (n k:ℕ):ℤ:=(n.choose k:ℤ)^2*4^k*(J n k)^2
lemma s52 (n k:ℕ) (hn : 4≤ n) (hk:k≤ n) :
  (s3 n 4)^4*(s2 s95 (n - 0)*s8 (n - 0) k+s2 s86 (n - 1)*s8 (n - 1) k+s2 s97 (n - 2)*s8 (n - 2) k+s2 s100 (n - 3)*s8 (n - 3) k+s2 s99 (n - 4)*s8 (n - 4) k) =
  G_ct n (k+1) - G_ct n k:=by
 by_cases hkn1:k=n - 1
 ·subst hkn1
  have h1:n - 1+1=n:=by omega
  have h2:n - 2 < n - 1:=by omega
  have h3:n - 3 < n - 1:=by omega
  have h4:n - 4 < n - 1:=by omega
  have hT0:s8 n (n - 1)=(n:ℤ)^2*4^(n - 1)*((n:ℤ)+2)^2:=by
   simp only[s8,s128 n (by omega),s25 n (by omega)]
  have hT1:s8 (n - 1) (n - 1)=4^(n - 1):=by
   simp[s8,s80]
  have hT2:s8 (n - 2) (n - 1)=0:=by simp[s8,J_gt _ _ h2]
  have hT3:s8 (n - 3) (n - 1)=0:=by simp[s8,J_gt _ _ h3]
  have hT4:s8 (n - 4) (n - 1)=0:=by simp[s8,J_gt _ _ h4]
  have hGn:G_ct n n=4^(n - 1)*(4*((n:ℤ)^2*s4 s98 n n)):=by
   simp only[G_ct,Nat.choose_self,Nat.cast_one,one_pow,one_mul,s80,J_gt n (n+1) (by omega)]
   have hpow:(4:ℤ)^n=4^(n - 1)*4:=by
    conv_lhs=>rw[show n=(n - 1)+1 by omega,pow_succ]
   rw[hpow];ring
  have hGnm1:G_ct n (n - 1)=4^(n - 1)*((n:ℤ)^2*(((n:ℤ) - 1)^2*(s4 s98 n ((n:ℤ) - 1)*((n:ℤ)+2)^2+s4 s101 n ((n:ℤ) - 1)*((n:ℤ)+2)+s4 s102 n ((n:ℤ) - 1)))):=by
   simp only[G_ct,h1,s80,s128 n (by omega),s25 n (by omega)]
   have hcast:((n - 1:ℕ):ℤ)=(n:ℤ) - 1:=by omega
   rw[hcast];ring
  rw[Nat.sub_zero,hT0,hT1,hT2,hT3,hT4,h1,hGn,hGnm1]
  have hev:=s91 _ _ s105 n
  simp only[s67,s68,s113,s114,s28,s17,s50,s40,s82,s104,s2,s4] at hev
  have hfall:s3 n 4=(n:ℤ)*((n:ℤ) - 1)*((n:ℤ) - 2)*((n:ℤ) - 3):=by
   simp only[s3];ring
  rw[hfall,sub_zero]
  have hsub1:(n:ℤ)+-1=(n:ℤ) - 1:=by ring
  have hadd0:(n:ℤ)+0=(n:ℤ):=by ring
  rw[hsub1,hadd0] at hev
  linear_combination (4:ℤ)^(n - 1)*hev
 ·have hnz : 4*((n:ℤ) - (k:ℤ) - 1)^2≠0:=by
   have:(n:ℤ) - (k:ℤ) - 1≠0:=by omega
   positivity
  apply mul_left_cancel₀ hnz
  have hF:=s109 n k hn
  have hsq:∀ (j:ℕ) (_:j≤ 4) (S:ℤ),s3 n 4=S*s3 n j →
    (s3 n 4)^4*s8 (n - j) k =
     (n.choose k:ℤ)^2*4^k*S^4*(s3 n j*s3 ((n:ℤ) - k) j*J (n - j) k)^2:=by
   intro j hj S hS
   have hcf:=s78 n k j (by omega)
   rw[s8,hS]
   have hmul:(S*s3 n j)^2*((n - j).choose k:ℤ)*J (n - j) k =
     S^2*(n.choose k:ℤ)*(s3 n j*s3 ((n:ℤ) - k) j*J (n - j) k):=by
    calc
     (S*s3 n j)^2*((n - j).choose k:ℤ)*J (n - j) k
      = S^2*s3 n j*(((n - j).choose k:ℤ)*s3 n j)*J (n - j) k:=by ring
     _=S^2*s3 n j*((n.choose k:ℤ)*s3 ((n:ℤ) - k) j)*J (n - j) k:=by rw[hcf]
     _=S^2*(n.choose k:ℤ)*(s3 n j*s3 ((n:ℤ) - k) j*J (n - j) k):=by ring
   calc
    (S*s3 n j)^4*(((n - j).choose k:ℤ)^2*4^k*J (n - j) k^2)
     = ((S*s3 n j)^2*((n - j).choose k:ℤ)*J (n - j) k)^2*4^k:=by ring
    _=(S^2*(n.choose k:ℤ)*(s3 n j*s3 ((n:ℤ) - k) j*J (n - j) k))^2*4^k:=by rw[hmul]
    _=(n.choose k:ℤ)^2*4^k*S^4*(s3 n j*s3 ((n:ℤ) - k) j*J (n - j) k)^2:=by ring
  have hT0:(s3 n 4)^4*s8 (n - 0) k =
    (n.choose k:ℤ)^2*4^k*(s2 s114 n)^4*(s4 F0_0 n k*J n k+s4 F0_1 n k*J n (k+1))^2:=by
   rw[hsq 0 (by omega) (s2 s114 n) (by simp only[s3,s114,s17,s2];ring),hF.1]
  have hT1:(s3 n 4)^4*s8 (n - 1) k =
    (n.choose k:ℤ)^2*4^k*(s2 s141 n)^4*(s4 F1_0 n k*J n k+s4 F1_1 n k*J n (k+1))^2:=by
   rw[hsq 1 (by omega) (s2 s141 n) (by simp only[s3,s141,s17,s2];ring),hF.2.1]
  have hT2:(s3 n 4)^4*s8 (n - 2) k =
    (n.choose k:ℤ)^2*4^k*(s2 s138 n)^4*(s4 F2_0 n k*J n k+s4 F2_1 n k*J n (k+1))^2:=by
   rw[hsq 2 (by omega) (s2 s138 n) (by simp only[s3,s138,s17,s2];ring),hF.2.2.1]
  have hT3:(s3 n 4)^4*s8 (n - 3) k =
    (n.choose k:ℤ)^2*4^k*(s2 s135 n)^4*(s4 F3_0 n k*J n k+s4 F3_1 n k*J n (k+1))^2:=by
   rw[hsq 3 (by omega) (s2 s135 n) (by simp only[s3,s135,s2];ring),hF.2.2.2.1]
  have hT4:(s3 n 4)^4*s8 (n - 4) k =
    (n.choose k:ℤ)^2*4^k*(s2 s136 n)^4*(s4 F4_0 n k*J n k+s4 F4_1 n k*J n (k+1))^2:=by
   rw[hsq 4 (by omega) (s2 s136 n) (by simp only[s3,s136,s2];ring),hF.2.2.2.2]
  have hch:=s15 n k
  have hrk:=s119 n k
  have e0:=s22 _ _ ct_id0 n k
  have e1:=s22 _ _ ct_id1 n k
  have e2:=s22 _ _ ct_id2 n k
  simp only[s126,s121,s122,s124,s117,s120,s113,s139,s131,s134,s132,A1_p2,B1_p2,s133,s36,s14,s118,s70,u_p2,v_p2,s41,s65,s75,s84,s17,s40,s82,s4,s2] at e0 e1 e2
  have hG1 : 4*((n:ℤ) - k - 1)^2*G_ct n (k+1) =
    (n.choose k:ℤ)^2*4^k*(4*((n:ℤ) - k)^2*(4*((n:ℤ) - k - 1)^2*s4 s98 n ((k:ℤ)+1)*J n (k+1)^2+2*((n:ℤ) - k - 1)*s4 s101 n ((k:ℤ)+1)*J n (k+1)*(-((n:ℤ) - k)*J n k+(4*(n:ℤ) - 3*k - 1)*J n (k+1))+s4 s102 n ((k:ℤ)+1)*(-((n:ℤ) - k)*J n k+(4*(n:ℤ) - 3*k - 1)*J n (k+1))^2)):=by
   simp only[G_ct]
   have hpow:(4:ℤ)^(k+1)=4^k*4:=by rw[pow_succ]
   have hch2:(n.choose (k+1):ℤ)^2*((k+1:ℕ):ℤ)^2 =
     (n.choose k:ℤ)^2*((n:ℤ) - k)^2:=by
    calc
     (n.choose (k+1):ℤ)^2*((k+1:ℕ):ℤ)^2
      = ((n.choose (k+1):ℤ)*((k+1:ℕ):ℤ))^2:=by ring
     _=((n.choose k:ℤ)*((n:ℤ) - k))^2:=by rw[hch]
     _=(n.choose k:ℤ)^2*((n:ℤ) - k)^2:=by ring
   rw[hpow,show (n.choose (k+1):ℤ)^2*(4^k*4)*((k+1:ℕ):ℤ)^2 =
     ((n.choose (k+1):ℤ)^2*((k+1:ℕ):ℤ)^2)*(4^k*4) by ring,hch2]
   push_cast at hrk ⊢
   linear_combination
    (n.choose k:ℤ)^2*4^k*4*((n:ℤ) - k)^2*(2*((n:ℤ) - k - 1)*s4 s101 n ((k:ℤ)+1)*J n (k+1)+s4 s102 n ((k:ℤ)+1)*(2*((n:ℤ) - k - 1)*J n (k+2)+(-((n:ℤ) - k)*J n k+(4*(n:ℤ) - 3*k - 1)*J n (k+1))))*hrk
  rw[mul_sub,hG1]
  simp only[G_ct]
  have hs1:(n:ℤ)+-1=(n:ℤ) - 1:=by ring
  have hs2:(n:ℤ)+-2=(n:ℤ) - 2:=by ring
  have hs3:(n:ℤ)+-3=(n:ℤ) - 3:=by ring
  have hs4:(n:ℤ)+-4=(n:ℤ) - 4:=by ring
  rw[hs1,hs2,hs3,hs4] at e0 e1 e2
  calc
   4*((n:ℤ) - k - 1)^2*((s3 n 4)^4*(s2 s95 (n - 0)*s8 (n - 0) k+s2 s86 (n - 1)*s8 (n - 1) k+s2 s97 (n - 2)*s8 (n - 2) k+s2 s100 (n - 3)*s8 (n - 3) k+s2 s99 (n - 4)*s8 (n - 4) k))
    = 4*((n:ℤ) - k - 1)^2*(s2 s95 (n - 0)*((s3 n 4)^4*s8 (n - 0) k)+s2 s86 (n - 1)*((s3 n 4)^4*s8 (n - 1) k)+s2 s97 (n - 2)*((s3 n 4)^4*s8 (n - 2) k)+s2 s100 (n - 3)*((s3 n 4)^4*s8 (n - 3) k)+s2 s99 (n - 4)*((s3 n 4)^4*s8 (n - 4) k)):=by ring
   _=_:=by
     rw[hT0,hT1,hT2,hT3,hT4]
     have hsub0:(n:ℤ) - 0=(n:ℤ):=by ring
     rw[hsub0]
     linear_combination (n.choose k:ℤ)^2*4^k*(J n k^2*e0+J n k*J n (k+1)*e1+J n (k+1)^2*e2)
def s11 (ops:List s1) (f:ℕ→ ℤ) (n:ℕ):ℤ :=
 ∑ j∈range ops.length,if j≤ n then s2 (ops.getD j []) ((n - j:ℕ):ℤ)*f (n - j) else 0
lemma s38 :
  A0 0=1∧A0 1=13 ∧
  A0 2=441∧A0 3=20629:=by decide
lemma s130 (n:ℕ):s11 s108 A0 n=0:=by
 by_cases hn : 4≤ n
 ·have hpos:(s3 n 4)^4≠0:=by
   have h1:(n:ℤ) > 0:=by omega
   have h2:(n:ℤ) - 1 > 0:=by omega
   have h3:(n:ℤ) - 2 > 0:=by omega
   have h4:(n:ℤ) - 3 > 0:=by omega
   simp only[s3];positivity
  apply mul_left_cancel₀ hpos
  rw[mul_zero]
  have hsum_op:s11 s108 A0 n =
    s2 s95 (n - 0)*A0 (n - 0)+s2 s86 (n - 1)*A0 (n - 1)+s2 s97 (n - 2)*A0 (n - 2)+s2 s100 (n - 3)*A0 (n - 3)+s2 s99 (n - 4)*A0 (n - 4):=by
   simp only[s11,s108,List.length_cons,List.length_nil,show 0+1+1+1+1+1=5 by rfl,sum_range_succ,range_zero,sum_empty,zero_add,show (0:ℕ)≤ n by omega,show (1:ℕ)≤ n by omega,show (2:ℕ)≤ n by omega,show (3:ℕ)≤ n by omega,show (4:ℕ)≤ n by omega,↓reduceIte,List.getD_cons_zero,List.getD_cons_succ]
   push_cast [Nat.cast_sub (by omega : 0≤ n),Nat.cast_sub (by omega : 1≤ n),Nat.cast_sub (by omega : 2≤ n),Nat.cast_sub (by omega : 3≤ n),Nat.cast_sub (by omega : 4≤ n)]
   ring
  have ha_ext:∀ j≤ 4,A0 (n - j)=∑ k∈range (n+1),s8 (n - j) k:=by
   intro j hj
   rw[s127]
   apply Finset.sum_subset (range_mono (by omega))
   intro k _ hk
   rw[mem_range] at hk
   simp[J_gt (n - j) k (by omega)]
  rw[hsum_op,ha_ext 0 (by omega),ha_ext 1 (by omega),ha_ext 2 (by omega),ha_ext 3 (by omega),ha_ext 4 (by omega)]
  simp only[mul_sum,← sum_add_distrib]
  have hcongr : ∑ k∈range (n+1),(s3 n 4)^4*(s2 s95 (n - 0)*s8 (n - 0) k+s2 s86 (n - 1)*s8 (n - 1) k+s2 s97 (n - 2)*s8 (n - 2) k+s2 s100 (n - 3)*s8 (n - 3) k+s2 s99 (n - 4)*s8 (n - 4) k) =
    ∑ k∈range (n+1),(G_ct n (k+1) - G_ct n k):=by
   apply sum_congr rfl;intro k hk
   rw[mem_range] at hk
   exact s52 n k hn (by omega)
  rw[hcongr,sum_range_sub (G_ct n) (n+1)]
  have hG0:G_ct n 0=0:=by simp[G_ct]
  have hGn1:G_ct n (n+1)=0:=by
   simp[G_ct]
  rw[hG0,hGn1,sub_zero]
 ·have ha:=s38
  interval_cases n <;>
   (simp only[s11,s108,s95,s86,s97,s100,s99,List.length_cons,List.length_nil,show 0+1+1+1+1+1=5 by rfl,sum_range_succ,range_zero,sum_empty,zero_add,List.getD_cons_zero,List.getD_cons_succ,s2];
    simp only[ha.1,ha.2.1,ha.2.2.1,ha.2.2.2];
    norm_num)
def A4_p1:s1:=[1296,1728,-172800,-111264,8800936,-349872,-203980752,142358904,1865089233,-2443819896,-1492283412,2539771848,628583166,-1014225624,-223205220,153055008,43046721]
def s96:List s1:=[
 [0,0,0,-6,6],[0,-78,-418,-796,-526],[2466,11358,19266,14291,3067],[-13728,-53219,-73689,-27840,15500],[46056,111173,-19363,-223523,-122279],[51768,325170,673476,574200,148530],[-79920,-306738,-444240,-257103,-10683],[12636,20007,-32481,-80028,-40176],[13122,45927,59049,32805,6561]
]
def s93:List s1:=[
 [7852464,-15879672,11877624,-3883680,468720],[9598176,-19179072,14087304,-4352400,468720],[-1044440712,2124268524,-1605385044,482915520,-46950120],[-487365456,1237498856,-739982192,163789120,-14512960],[39783212316,-122691452058,81512837802,-19694755080,1603061460],[36758867112,21756486168,-29973842550,7838588700,-590001300],[-2739501484650,3262805050743,-1429330527333,272369007000,-19065830490],[3498737514300,-3946993786998,1627557662880,-290977191000,19035891000],[2661241779180,-3211959273471,1373598464697,-243124109820,14928673410],[-3821080857912,4076054063748,-1544999237622,248345382780,-14367088260],[-1471444406082,1807279865829,-692010970839,106999937280,-5851559070],[1519933778388,-1322674807086,423421247124,-59308815600,3075271920],[750945264876,-596952263511,177495448149,-23394032820,1153226970]
]
def s83 (c:s1) (g:ℕ→ ℤ) (n:ℕ):ℤ :=
 ∑ i∈range c.length,if i≤ n then c.getD i 0*g (n - i) else 0
def s19:List s1→ s1
 | []=>[]
 | p :: ps=>add1 p (s19 ps)
lemma s44 (ps:List s1) (x:ℤ) :
  s2 (s19 ps) x=(ps.map (fun p=>s2 p x)).sum:=by
 induction ps with
 | nil=>rfl
 | cons p ps ih=>simp[s19,s28,ih]
lemma s46 (k:ℕ) (f:ℕ→ ℤ) :
  ((List.range k).map f).sum=∑ i∈range k,f i:=by
 induction k with
 | zero=>simp
 | succ m ih=>rw[List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp
def s72 (c:s1) (ops:List s1):List s1 :=
 (List.range (c.length+ops.length - 1)).map fun m =>
  s19 ((List.range c.length).map fun i =>
   if i≤ m∧m - i < ops.length then s18 (c.getD i 0) (ops.getD (m - i) []) else [])
def s123 (R L:List s1):List s1 :=
 (List.range (R.length+L.length - 1)).map fun m =>
  s19 ((List.range R.length).map fun r =>
   if r≤ m∧m - r < L.length then
    mul1 (s27 ((m - r:ℕ):ℤ) (R.getD r [])) (L.getD (m - r) [])
   else [])
def s24:List s1→ List s1→ Bool
 | [],[]=>true
 | p :: ps,q :: qs=>eq1 p q && s24 ps qs
 | _,_=>false
lemma s73:s24 (s72 A4_p1 s108) (s123 s93 s96)=true:=by decide
lemma s32 (op1 op2:List s1) (h:s24 op1 op2=true)
  (f:ℕ→ ℤ) (n:ℕ):s11 op1 f n=s11 op2 f n:=by
 have hget:∀ j < op1.length,eq1 (op1.getD j []) (op2.getD j [])=true:=by
  induction op1 generalizing op2 with
  | nil=>intro j hj;simp at hj
  | cons p ps ih =>
   cases op2 with
   | nil=>simp[s24] at h
   | cons q qs =>
    simp only[s24,Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero=>simpa using h.1
    | succ k=>simpa using ih qs h.2 k (by simpa using hj)
 have hlen:op1.length=op2.length:=by
  clear hget
  induction op1 generalizing op2 with
  | nil=>cases op2<;>simp[s24] at h ⊢
  | cons p ps ih =>
   cases op2 with
   | nil=>simp[s24] at h
   | cons q qs=>simp only[s24,Bool.and_eq_true] at h;simp[ih qs h.2]
 simp only[s11,hlen]
 apply sum_congr rfl;intro j hj
 rw[mem_range] at hj
 split_ifs with hjn
 ·rw[s91 _ _ (hget j (by omega))]
 ·rfl
lemma s42 (A B:ℕ) (hA : 1≤ A) (hB : 1≤ B) (i:ℕ) (hi:i < A) (g:ℕ→ ℤ) :
  ∑ m∈range (A+B - 1),(if i≤ m∧m - i < B then g m else 0) =
   ∑ j∈range B,g (i+j):=by
 have hsub : ∑ m∈range (A+B - 1),(if i≤ m∧m - i < B then g m else 0) =
   ∑ m∈(range B).image (fun j=>i+j),g m:=by
  rw[← sum_filter]
  have hfilt:(range (A+B - 1)).filter (fun m=>i≤ m∧m - i < B) =
    (range B).image (fun j=>i+j):=by
   ext m
   simp only[mem_filter,mem_range,mem_image]
   constructor
   ·intro ⟨_,h1,h2⟩;exact ⟨m - i,h2,by omega⟩
   ·rintro ⟨j,hj,rfl⟩;exact ⟨by omega,by omega,by omega⟩
  rw[hfilt]
 rw[hsub,sum_image]
 intro a _ b _ hab;dsimp only at hab;omega
lemma s62 (c:s1) (ops:List s1) (hc : 1≤ c.length) (ho : 1≤ ops.length)
  (f:ℕ→ ℤ) (n:ℕ) :
  s83 c (s11 ops f) n=s11 (s72 c ops) f n:=by
 simp only[s83,s11,s72,List.length_map,List.length_range]
 have hL : ∑ i∈range c.length,(if i≤ n then c.getD i 0*∑ j∈range ops.length,if j≤ n - i then s2 (ops.getD j []) ((n - i - j:ℕ):ℤ)*f (n - i - j) else 0
   else 0) =
   ∑ i∈range c.length,∑ j∈range ops.length,if i+j≤ n then c.getD i 0*s2 (ops.getD j []) ((n - (i+j):ℕ):ℤ)*f (n - (i+j)) else 0:=by
  apply sum_congr rfl;intro i _
  by_cases hi:i≤ n
  ·simp only[hi,↓reduceIte,mul_sum]
   apply sum_congr rfl;intro j _
   by_cases hj:j≤ n - i
   ·have hij:i+j≤ n:=by omega
    have hsub:n - i - j=n - (i+j):=by omega
    simp only[hj,hij,hsub,↓reduceIte];ring
   ·have hij : ¬ (i+j≤ n):=by omega
    simp only[hj,hij,↓reduceIte,mul_zero]
  ·simp only[hi,↓reduceIte]
   symm;apply sum_eq_zero;intro j _
   have hij : ¬ (i+j≤ n):=by omega
   simp[hij]
 rw[hL]
 have hR:∀ m∈range (c.length+ops.length - 1),(if m≤ n then s2 (((List.range (c.length+ops.length - 1)).map fun m =>
     s19 ((List.range c.length).map fun i =>
      if i≤ m∧m - i < ops.length then s18 (c.getD i 0) (ops.getD (m - i) []) else [])).getD m [])
     ((n - m:ℕ):ℤ)*f (n - m) else 0) =
   ∑ i∈range c.length,if i≤ m∧m - i < ops.length then
     (if m≤ n then c.getD i 0*s2 (ops.getD (m - i) []) ((n - m:ℕ):ℤ)*f (n - m) else 0)
    else 0:=by
  intro m hm
  rw[mem_range] at hm
  have hget:((List.range (c.length+ops.length - 1)).map fun m =>
    s19 ((List.range c.length).map fun i =>
     if i≤ m∧m - i < ops.length then s18 (c.getD i 0) (ops.getD (m - i) []) else [])).getD m [] =
    s19 ((List.range c.length).map fun i =>
     if i≤ m∧m - i < ops.length then s18 (c.getD i 0) (ops.getD (m - i) []) else []):=by
   simp[List.getD_eq_getElem?_getD,hm]
  rw[hget,s44,List.map_map,s46]
  by_cases hmn:m≤ n
  ·simp only[hmn,↓reduceIte,sum_mul,Function.comp_apply]
   apply sum_congr rfl;intro i _
   split_ifs with h1
   ·simp only[s50]
   ·simp[s2]
  ·simp only[hmn,↓reduceIte,ite_self,Finset.sum_const_zero]
 rw[sum_congr rfl hR]
 conv_rhs=>rw[sum_comm]
 apply sum_congr rfl;intro i hi
 rw[mem_range] at hi
 rw[s42 c.length ops.length hc ho i hi]
 apply sum_congr rfl;intro j _
 have hsub:i+j - i=j:=by omega
 rw[hsub]
lemma s76 (R L:List s1) (hR : 1≤ R.length) (hL : 1≤ L.length)
  (f:ℕ→ ℤ) (n:ℕ) :
  s11 R (s11 L f) n=s11 (s123 R L) f n:=by
 simp only[s11,s123,List.length_map,List.length_range]
 have hLHS : ∑ r∈range R.length,(if r≤ n then s2 (R.getD r []) ((n - r:ℕ):ℤ)*∑ j∈range L.length,if j≤ n - r then s2 (L.getD j []) ((n - r - j:ℕ):ℤ)*f (n - r - j) else 0
   else 0) =
   ∑ r∈range R.length,∑ j∈range L.length,if r+j≤ n then
     s2 (R.getD r []) (((n - (r+j):ℕ):ℤ)+(j:ℤ))*s2 (L.getD j []) ((n - (r+j):ℕ):ℤ)*f (n - (r+j))
    else 0:=by
  apply sum_congr rfl;intro r _
  by_cases hr:r≤ n
  ·simp only[hr,↓reduceIte,mul_sum]
   apply sum_congr rfl;intro j _
   by_cases hj:j≤ n - r
   ·have hrj:r+j≤ n:=by omega
    have hsub:n - r - j=n - (r+j):=by omega
    have harg:((n - r:ℕ):ℤ)=((n - (r+j):ℕ):ℤ)+(j:ℤ):=by omega
    simp only[hj,hrj,hsub,harg,↓reduceIte];ring
   ·have hrj : ¬ (r+j≤ n):=by omega
    simp only[hj,hrj,↓reduceIte,mul_zero]
  ·simp only[hr,↓reduceIte]
   symm;apply sum_eq_zero;intro j _
   have hrj : ¬ (r+j≤ n):=by omega
   simp[hrj]
 rw[hLHS]
 have hRHS:∀ m∈range (R.length+L.length - 1),(if m≤ n then s2 (((List.range (R.length+L.length - 1)).map fun m =>
     s19 ((List.range R.length).map fun r =>
      if r≤ m∧m - r < L.length then
       mul1 (s27 ((m - r:ℕ):ℤ) (R.getD r [])) (L.getD (m - r) [])
      else [])).getD m [])
     ((n - m:ℕ):ℤ)*f (n - m) else 0) =
   ∑ r∈range R.length,if r≤ m∧m - r < L.length then
     (if m≤ n then
      s2 (R.getD r []) (((n - m:ℕ):ℤ)+((m - r:ℕ):ℤ))*s2 (L.getD (m - r) []) ((n - m:ℕ):ℤ)*f (n - m)
     else 0)
    else 0:=by
  intro m hm
  rw[mem_range] at hm
  have hget:((List.range (R.length+L.length - 1)).map fun m =>
    s19 ((List.range R.length).map fun r =>
     if r≤ m∧m - r < L.length then
      mul1 (s27 ((m - r:ℕ):ℤ) (R.getD r [])) (L.getD (m - r) [])
     else [])).getD m [] =
    s19 ((List.range R.length).map fun r =>
     if r≤ m∧m - r < L.length then
      mul1 (s27 ((m - r:ℕ):ℤ) (R.getD r [])) (L.getD (m - r) [])
     else []):=by
   simp[List.getD_eq_getElem?_getD,hm]
  rw[hget,s44,List.map_map,s46]
  by_cases hmn:m≤ n
  ·simp only[hmn,↓reduceIte,sum_mul,Function.comp_apply]
   apply sum_congr rfl;intro r _
   split_ifs with h1
   ·simp only[s17,s40]
   ·simp[s2]
  ·simp only[hmn,↓reduceIte,ite_self,Finset.sum_const_zero]
 rw[sum_congr rfl hRHS]
 conv_rhs=>rw[sum_comm]
 apply sum_congr rfl;intro r hr
 rw[mem_range] at hr
 rw[s42 R.length L.length hR hL r hr]
 apply sum_congr rfl;intro j _
 have hsub:r+j - r=j:=by omega
 rw[hsub]
lemma s129 (n:ℕ) : 0 < s2 (s93.getD 0 []) (n:ℤ):=by
 have hval:s2 (s93.getD 0 []) (n:ℤ) =
   216*(2170*(n:ℤ)^4 - 17980*(n:ℤ)^3+54989*(n:ℤ)^2 -
    73517*(n:ℤ)+36354):=by
  simp[s93,s2];ring
 rw[hval]
 by_cases h:n < 3
 ·interval_cases n<;>norm_num
 ·obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' (show 3≤ n by omega)
  push_cast
  have hk:(0:ℤ)≤ (k:ℤ):=Nat.cast_nonneg k
  have hexp : 2170*((k:ℤ)+3)^4 - 17980*((k:ℤ)+3)^3+54989*((k:ℤ)+3)^2 - 73517*((k:ℤ)+3)+36354 =
    2170*(k:ℤ)^4+8060*(k:ℤ)^3+10349*(k:ℤ)^2+5317*(k:ℤ)+1014:=by
   ring
  rw[hexp]
  have hk2:(0:ℤ)≤ (k:ℤ)^2:=sq_nonneg _
  have hk3:(0:ℤ)≤ (k:ℤ)^3:=by nlinarith
  have hk4:(0:ℤ)≤ (k:ℤ)^4:=by nlinarith
  linarith
lemma s125 (n:ℕ):s11 s96 A0 n=0:=by
 induction n using Nat.strongRecOn with
 | ind n ih =>
  have hRL:s11 s93 (s11 s96 A0) n=0:=by
   rw[s76 s93 s96 (by decide) (by decide),← s32 _ _ s73,← s62 A4_p1 s108 (by decide) (by decide)]
   simp only[s83]
   apply sum_eq_zero;intro i _
   split_ifs<;>simp[s130]
  rw[s11] at hRL
  have hlen:s93.length=13:=rfl
  rw[hlen,show (13:ℕ)=1+12 by rfl,sum_range_add,range_one,sum_singleton] at hRL
  have htail : ∑ x∈range 12,(if 1+x≤ n then
     s2 (s93.getD (1+x) []) ((n - (1+x):ℕ):ℤ)*s11 s96 A0 (n - (1+x))
    else 0)=0:=by
   apply sum_eq_zero;intro x _
   split_ifs with hx
   ·rw[ih (n - (1+x)) (by omega),mul_zero]
   ·rfl
  rw[htail,add_zero] at hRL
  simp only[Nat.zero_le,↓reduceIte,Nat.sub_zero] at hRL
  have hpos:=s129 n
  rcases mul_eq_zero.mp hRL with h0 | h0
  ·linarith
  ·exact h0
def s0 {R:Type} [CommRing R]:s1→ PS R
 | []=>0
 | a :: ps=>PowerSeries.C (a:R)+PowerSeries.X*s0 ps
def s5 {R:Type} [CommRing R]:s1→ Pl R
 | []=>0
 | a :: ps=>Polynomial.C (a:R)+Polynomial.X*s5 ps
lemma s69 {R:Type} [CommRing R] (p:s1) :
  (s5 (R:=R) p:PS R)=s0 p:=by
 induction p with
 | nil=>simp[s5,s0]
 | cons a ps ih =>
  simp only[s5,s0,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,ih]
lemma s43 {R:Type} [CommRing R] (p:s1) :
  (s5 p).eval 1=(p.sum:R):=by
 induction p with
 | nil=>simp[s5]
 | cons a ps ih=>simp[s5,ih]
lemma s10 {R:Type} [CommRing R] (p:s1) (n:ℕ) :
  PowerSeries.coeff n (s0 p:PS R)=(p.getD n 0:R):=by
 induction p generalizing n with
 | nil=>simp[s0]
 | cons a ps ih =>
  cases n with
  | zero=>simp[s0]
  | succ m =>
   simp only[s0,map_add,PowerSeries.coeff_C,PowerSeries.coeff_succ_X_mul,Nat.succ_ne_zero,↓reduceIte,zero_add,ih,List.getD_cons_succ]
lemma s59 {R:Type} [CommRing R] (p q:s1) :
  (s0 (add1 p q):PS R)=s0 p+s0 q:=by
 induction p generalizing q with
 | nil=>simp[add1,s0]
 | cons a ps ih =>
  cases q with
  | nil=>simp[add1,s0]
  | cons b qs =>
   simp only[add1,s0,Int.cast_add,map_add,ih];ring
lemma s35 {R:Type} [CommRing R] (c:ℤ) (p:s1) :
  (s0 (s18 c p):PS R)=PowerSeries.C (c:R)*s0 p:=by
 induction p with
 | nil=>simp[s18,s0]
 | cons a ps ih =>
  simp only[s18,List.map_cons,s0,Int.cast_mul,map_mul]
  rw[← s18,ih];ring
lemma s92 {R:Type} [CommRing R] (p q:s1) :
  (s0 (mul1 p q):PS R)=s0 p*s0 q:=by
 induction p with
 | nil=>simp[mul1,s0]
 | cons a ps ih =>
  simp only[mul1,s59,s35,s0,Int.cast_zero,map_zero,zero_add,ih];ring
lemma s29 {R:Type} [CommRing R] (p:s1) (h:s21 p=true) :
  (s0 p:PS R)=0:=by
 induction p with
 | nil=>rfl
 | cons a ps ih =>
  simp only[s21,Bool.and_eq_true,beq_iff_eq] at h
  simp[s0,h.1,ih h.2]
lemma s7 {R:Type} [CommRing R] (p q:s1) (h:eq1 p q=true) :
  (s0 p:PS R)=s0 q:=by
 induction p generalizing q with
 | nil=>simp[s0,s29 q h]
 | cons a ps ih =>
  cases q with
  | nil =>
   simp only[eq1,Bool.and_eq_true,beq_iff_eq] at h
   simp[s0,h.1,s29 ps h.2]
  | cons b qs =>
   simp only[eq1,Bool.and_eq_true,beq_iff_eq] at h
   simp[s0,h.1,ih qs h.2]
def thPS {R:Type} [CommRing R]:PS R →+ PS R where
 toFun f:=PowerSeries.mk fun n=>(n:R)*PowerSeries.coeff n f
 map_zero':=by ext n;simp
 map_add' f g:=by ext n;simp[mul_add]
lemma s16 {R:Type} [CommRing R] (f:PS R) (n:ℕ) :
  PowerSeries.coeff n (thPS f)=(n:R)*PowerSeries.coeff n f:=by
 simp[thPS]
lemma s9 {R:Type} [CommRing R] (f g:PS R) (n:ℕ) :
  PowerSeries.coeff n (f*g) =
   ∑ x∈range (n+1),PowerSeries.coeff x f*PowerSeries.coeff (n - x) g:=by
 rw[PowerSeries.coeff_mul]
 exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
  (fun a b=>PowerSeries.coeff a f*PowerSeries.coeff b g) n
lemma s107 {R:Type} [CommRing R] (f g:PS R) :
  thPS (f*g)=thPS f*g+f*thPS g:=by
 ext n
 simp only[s16,map_add,s9,mul_sum,← sum_add_distrib]
 apply sum_congr rfl
 intro x hx
 rw[mem_range] at hx
 have hadd:(n:R)=(x:R)+((n - x:ℕ):R):=by
  rw[← Nat.cast_add,Nat.add_sub_of_le (by omega)]
 rw[hadd];ring
def th1 (p:s1):s1:=p.zipIdx.map fun (c,i)=>(i:ℤ)*c
lemma s89 {R:Type} [CommRing R] (p:s1) :
  (s0 (th1 p):PS R)=thPS (s0 p):=by
 ext n
 rw[s10,s16,s10]
 simp only[th1]
 by_cases hn:n < p.length
 ·have h1:(p.zipIdx.map fun x=>(x.2:ℤ)*x.1).getD n 0=(n:ℤ)*p.getD n 0:=by
   simp[List.getD_eq_getElem?_getD,hn]
  rw[h1];push_cast;ring
 ·have hnone:p[n]?=none:=List.getElem?_eq_none (by omega)
  simp[List.getD_eq_getElem?_getD,hnone]
def s71:s1:=[0,0,2466,-13728,46056,51768,-79920,12636,13122]
def s74:s1:=[0,-78,11358,-53219,111173,325170,-306738,20007,45927]
def s66:s1:=[0,-418,19266,-73689,-19363,673476,-444240,-32481,59049]
def s64:s1:=[-6,-796,14291,-27840,-223523,574200,-257103,-80028,32805]
def s31:s1:=[6,-526,3067,15500,-122279,148530,-10683,-40176,6561]
def s137:s1:=[12,-1048,4978,104480,-745694,945000,40086,-413424,65610]
def s58:s1:=[0,0,4563,-285480,4850364,-18730932,16298703,-11378552,90205860,8152200,-70813035,-8339760,25929072,-13463172,4782969]
def s45:s1:=[0,0,48906,-2552928,37326456,-133334428,115951826,-60529704,342718960,57277392,-84537810,-177605784,165249720,-105107220,28697814]
def s48:s1:=[0,0,93210,-4054612,46004452,-160734004,277254586,-450315456,328501248,279536544,90646614,-404073036,286558236,-153763596,28697814]
def s34:s1:=[0,-702,83190,-2362388,19462916,-70650862,164977750,-216333656,-57070600,157665126,161205282,-290199348,207388836,-83731482,9565938]
def s55:s1:=[0,0,130419,-5602296,71658028,-234823456,183566067,-68169576,519555408,-532434824,592988121,-379289952,299464452,-194153112,43046721]
def s47:s1:=[0,0,492822,-17244732,176196492,-569648904,904768614,-1457675496,2013340584,-1952061504,2257613154,-1478098044,1092738924,-534275352,86093442]
def s37:s1:=[0,-3762,416010,-9889996,73800640,-238874854,520027890,-928104776,1144669040,-1372157534,1390125294,-1121774508,788591376,-275522634,28697814]
def s54:s1:=[0,0,463347,-12426660,108036828,-366439968,843611283,-1544430312,2002361760,-2231193024,2165673753,-1352128788,913947300,-340122240,43046721]
def s39:s1:=[0,-7074,724446,-13347228,91294284,-321809310,857441658,-1689520104,2531391048,-3099073278,2796340050,-2056787964,1198834668,-324179010,28697814]
def s49:s1:=[27,-4806,249867,-3287924,19656139,-72791946,208508867,-443417688,758032249,-1004982938,1017261369,-766930356,353192481,-70268310,4782969]
def s111:s1:=s34
def s116:s1:=s37
def s112:s1:=s39
def s110:s1:=s18 2 s49
def s81:Bool :=
 let diff (p:s1):=sub1 (mul1 s31 (th1 p)) (mul1 s137 p)
 let lm (p:s1):=mul1 s31 p
 eq1 (diff s58) (mul1 s111 s71) &&
 eq1 (add1 (diff s45) (s18 2 (lm s58))) (add1 (mul1 s111 s74) (mul1 s116 s71)) &&
 eq1 (add1 (diff s48) (lm s45)) (add1 (mul1 s111 s66) (mul1 s112 s71)) &&
 eq1 (add1 (diff s34) (lm s48)) (add1 (mul1 s111 s64) (mul1 s110 s71)) &&
 eq1 (lm s34) (mul1 s111 s31) &&
 eq1 (add1 (diff s55) (lm s45)) (mul1 s116 s74) &&
 eq1 (add1 (diff s47) (add1 (lm s48) (s18 2 (lm s55))))
   (add1 (mul1 s116 s66) (mul1 s112 s74)) &&
 eq1 (add1 (diff s37) (add1 (lm s34) (lm s47)))
   (add1 (mul1 s116 s64) (mul1 s110 s74)) &&
 eq1 (lm s37) (mul1 s116 s31) &&
 eq1 (add1 (diff s54) (lm s47)) (mul1 s112 s66) &&
 eq1 (add1 (diff s39) (add1 (lm s37) (s18 2 (lm s54))))
   (add1 (mul1 s112 s64) (mul1 s110 s66)) &&
 eq1 (lm s39) (mul1 s112 s31) &&
 eq1 (add1 (diff s49) (lm s39)) (mul1 s110 s64) &&
 eq1 (s18 2 (lm s49)) (mul1 s110 s31)
lemma s61:s81=true:=by decide
lemma s88 {R:Type} [CommRing R] (p q:s1) :
  (s0 (sub1 p q):PS R)=s0 p - s0 q:=by
 induction p generalizing q with
 | nil =>
  induction q with
  | nil=>simp[sub1,s0]
  | cons b qs ih=>simp[sub1,s0] at ih ⊢;rw[ih];ring
 | cons a ps ih =>
  cases q with
  | nil=>simp[sub1,s0]
  | cons b qs=>simp only[sub1,s0,Int.cast_sub,map_sub,ih];ring
def Q_ps {R:Type} [CommRing R] (y:PS R):PS R :=
 let y1:=thPS y
 let y2:=thPS y1
 let y3:=thPS y2
 s0 s58*y*y+s0 s45*y*y1+s0 s48*y*y2+s0 s34*y*y3+s0 s55*y1*y1+s0 s47*y1*y2+s0 s37*y1*y3+s0 s54*y2*y2+s0 s39*y2*y3+s0 s49*y3*y3
def L_ps {R:Type} [CommRing R] (y:PS R):PS R :=
 let y1:=thPS y
 let y2:=thPS y1
 let y3:=thPS y2
 let y4:=thPS y3
 s0 s71*y+s0 s74*y1+s0 s66*y2+s0 s64*y3+s0 s31*y4
lemma s140 {R:Type} [CommRing R] (y:PS R) :
  s0 s31*thPS (Q_ps y) - s0 s137*Q_ps y =
   (s0 s111*y+s0 s116*thPS y+s0 s112*thPS (thPS y)+s0 s110*thPS (thPS (thPS y)))*L_ps y:=by
 have h:=s61
 dsimp only[s81] at h
 simp only[Bool.and_eq_true] at h
 have h00:=s7 (R:=R) _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.1
 have h01:=s7 (R:=R) _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.2
 have h02:=s7 (R:=R) _ _ h.1.1.1.1.1.1.1.1.1.1.1.2
 have h03:=s7 (R:=R) _ _ h.1.1.1.1.1.1.1.1.1.1.2
 have h04:=s7 (R:=R) _ _ h.1.1.1.1.1.1.1.1.1.2
 have h11:=s7 (R:=R) _ _ h.1.1.1.1.1.1.1.1.2
 have h12:=s7 (R:=R) _ _ h.1.1.1.1.1.1.1.2
 have h13:=s7 (R:=R) _ _ h.1.1.1.1.1.1.2
 have h14:=s7 (R:=R) _ _ h.1.1.1.1.1.2
 have h22:=s7 (R:=R) _ _ h.1.1.1.1.2
 have h23:=s7 (R:=R) _ _ h.1.1.1.2
 have h24:=s7 (R:=R) _ _ h.1.1.2
 have h33:=s7 (R:=R) _ _ h.1.2
 have h34:=s7 (R:=R) _ _ h.2
 simp only[s59,s88,s92,s35,s89,Int.cast_ofNat,map_ofNat] at h00 h01 h02 h03 h04 h11 h12 h13 h14 h22 h23 h24 h33 h34
 simp only[Q_ps,L_ps,map_add,s107]
 generalize thPS (thPS (thPS (thPS y)))=y4
 generalize thPS (thPS (thPS y))=y3
 generalize thPS (thPS y)=y2
 generalize thPS y=y1
 linear_combination
  y*y*h00+y*y1*h01+y*y2*h02+y*y3*h03+y*y4*h04+y1*y1*h11+y1*y2*h12+y1*y3*h13+y1*y4*h14+y2*y2*h22+y2*y3*h23+y2*y4*h24+y3*y3*h33+y3*y4*h34
def y_ps:PS ℤ:=PowerSeries.mk A0
lemma s77:L_ps y_ps=0:=by
 ext n
 have hL:=s125 n
 rw[map_zero]
 have hcoeff:PowerSeries.coeff n (L_ps y_ps)=s11 s96 A0 n:=by
  simp only[L_ps,map_add,s9]
  have hterm:∀ (p:s1) (k:ℕ),p.length=9 →
    ∑ j∈range (n+1),PowerSeries.coeff j (s0 p:PS ℤ)*PowerSeries.coeff (n - j) (thPS^[k] y_ps) =
    ∑ j∈range 9,if j≤ n then p.getD j 0*((n - j:ℕ):ℤ)^k*A0 (n - j) else 0:=by
   intro p k hlen
   have hth:∀ m,PowerSeries.coeff m (thPS^[k] y_ps)=(m:ℤ)^k*A0 m:=by
    intro m
    induction k with
    | zero=>simp[y_ps]
    | succ r ih =>
     rw[Function.iterate_succ_apply',s16,ih,pow_succ'];ring
   have h1 : ∑ j∈range (n+1),PowerSeries.coeff j (s0 p:PS ℤ)*PowerSeries.coeff (n - j) (thPS^[k] y_ps) =
     ∑ j∈range (max (n+1) 9),if j≤ n then p.getD j 0*((n - j:ℕ):ℤ)^k*A0 (n - j) else 0:=by
    rw[← Finset.sum_subset (range_mono (le_max_left (n+1) 9))]
    ·apply sum_congr rfl;intro j hj
     rw[mem_range] at hj
     simp only[show j≤ n by omega,↓reduceIte,s10,hth,Int.cast_id];ring
    ·intro j _ hjn;rw[mem_range] at hjn
     simp[show ¬ (j≤ n) by omega]
   have h2 : ∑ j∈range 9,(if j≤ n then p.getD j 0*((n - j:ℕ):ℤ)^k*A0 (n - j) else 0) =
     ∑ j∈range (max (n+1) 9),if j≤ n then p.getD j 0*((n - j:ℕ):ℤ)^k*A0 (n - j) else 0:=by
    apply Finset.sum_subset (range_mono (le_max_right (n+1) 9))
    intro j _ hj9;rw[mem_range] at hj9
    have h0:p.getD j 0=0:=by
     simp[List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega:p.length≤ j)]
    rw[h0];simp
   rw[h1,h2]
  have ht0:=hterm s71 0 rfl
  have ht1:=hterm s74 1 rfl
  have ht2:=hterm s66 2 rfl
  have ht3:=hterm s64 3 rfl
  have ht4:=hterm s31 4 rfl
  simp only[Function.iterate_zero,Function.iterate_succ,Function.comp_apply,id_eq] at ht0 ht1 ht2 ht3 ht4
  rw[ht0,ht1,ht2,ht3,ht4]
  simp only[← sum_add_distrib,s11,show s96.length=9 by rfl]
  apply sum_congr rfl;intro j hj
  rw[mem_range] at hj
  split_ifs with hjn
  ·interval_cases j <;>
    simp[s71,s74,s66,s64,s31,s96,s2]<;>ring
  ·ring
 rw[hcoeff,hL]
lemma s53 :
  PowerSeries.coeff 0 (Q_ps y_ps)=0 ∧
  PowerSeries.coeff 1 (Q_ps y_ps)=0 ∧
  PowerSeries.coeff 2 (Q_ps y_ps)=0:=by
 have ha:=s38
 have hc:∀ (p:s1) (i j m:ℕ),PowerSeries.coeff m ((s0 p:PS ℤ)*thPS^[i] y_ps*thPS^[j] y_ps) =
   ∑ x∈range (m+1),∑ y∈range (m - x+1),p.getD x 0*((y:ℤ)^i*A0 y)*(((m - x - y:ℕ):ℤ)^j*A0 (m - x - y)):=by
  intro p i j m
  have hth:∀ (r k:ℕ),PowerSeries.coeff k (thPS^[r] y_ps)=(k:ℤ)^r*A0 k:=by
   intro r k
   induction r with
   | zero=>simp[y_ps]
   | succ d ih=>rw[Function.iterate_succ_apply',s16,ih,pow_succ'];ring
  rw[mul_assoc,s9]
  apply sum_congr rfl;intro x _
  rw[s10,Int.cast_id,s9,mul_sum]
  apply sum_congr rfl;intro y _
  rw[hth,hth];ring
 have hQ:∀ m,PowerSeries.coeff m (Q_ps y_ps) =
   PowerSeries.coeff m ((s0 s58:PS ℤ)*thPS^[0] y_ps*thPS^[0] y_ps)+PowerSeries.coeff m ((s0 s45:PS ℤ)*thPS^[0] y_ps*thPS^[1] y_ps)+PowerSeries.coeff m ((s0 s48:PS ℤ)*thPS^[0] y_ps*thPS^[2] y_ps)+PowerSeries.coeff m ((s0 s34:PS ℤ)*thPS^[0] y_ps*thPS^[3] y_ps)+PowerSeries.coeff m ((s0 s55:PS ℤ)*thPS^[1] y_ps*thPS^[1] y_ps)+PowerSeries.coeff m ((s0 s47:PS ℤ)*thPS^[1] y_ps*thPS^[2] y_ps)+PowerSeries.coeff m ((s0 s37:PS ℤ)*thPS^[1] y_ps*thPS^[3] y_ps)+PowerSeries.coeff m ((s0 s54:PS ℤ)*thPS^[2] y_ps*thPS^[2] y_ps)+PowerSeries.coeff m ((s0 s39:PS ℤ)*thPS^[2] y_ps*thPS^[3] y_ps)+PowerSeries.coeff m ((s0 s49:PS ℤ)*thPS^[3] y_ps*thPS^[3] y_ps):=by
  intro m;simp[Q_ps]
 refine ⟨?_,?_,?_⟩
 ·rw[hQ 0];simp only[hc,sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,s58,s45,s48,s34,s55,s47,s37,s54,s39,s49,ha.1,List.getD_cons_zero];norm_num
 ·rw[hQ 1];simp only[hc,sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.sub_self,s58,s45,s48,s34,s55,s47,s37,s54,s39,s49,ha.1,ha.2.1,List.getD_cons_zero,List.getD_cons_succ];norm_num
 ·rw[hQ 2];simp only[hc,sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.sub_self,show 2 - 1=1 by rfl,s58,s45,s48,s34,s55,s47,s37,s54,s39,s49,ha.1,ha.2.1,ha.2.2.1,List.getD_cons_zero,List.getD_cons_succ];norm_num
lemma s79:Q_ps y_ps=0:=by
 have hode:=s140 y_ps
 rw[s77,mul_zero] at hode
 ext n
 rw[map_zero]
 induction n using Nat.strongRecOn with
 | ind n ih =>
  by_cases h3:n < 3
  ·have hs:=s53
   interval_cases n
   ·exact hs.1
   ·exact hs.2.1
   ·exact hs.2.2
  ·have h0:=congrArg (PowerSeries.coeff n) hode
   simp only[map_sub,map_zero,s9,s10,s16,Int.cast_id] at h0
   rw[sum_range_succ',sum_range_succ'] at h0
   have htail1 : ∑ k∈range n,s31.getD (k+1) 0*(((n - (k+1):ℕ):ℤ)*PowerSeries.coeff (n - (k+1)) (Q_ps y_ps))=0:=by
    apply sum_eq_zero;intro k _
    rw[ih (n - (k+1)) (by omega),mul_zero,mul_zero]
   have htail2 : ∑ k∈range n,s137.getD (k+1) 0*PowerSeries.coeff (n - (k+1)) (Q_ps y_ps)=0:=by
    apply sum_eq_zero;intro k _
    rw[ih (n - (k+1)) (by omega),mul_zero]
   rw[htail1,htail2] at h0
   simp only[zero_add,Nat.sub_zero,s31,s137,List.getD_cons_zero] at h0
   have hfac:(6*(n:ℤ) - 12)*PowerSeries.coeff n (Q_ps y_ps)=0:=by linarith
   rcases mul_eq_zero.mp hfac with hc | hq
   ·omega
   ·exact hq
lemma s63 (p:ℕ) [Fact p.Prime] (i1 j1 i0 j0:ℕ) (hi0:i0 < p) (hj0:j0 < p) :
  (((p*i1+i0)+(p*j1+j0)).choose (p*i1+i0):ZMod p) =
   ((i1+j1).choose i1:ZMod p)*((i0+j0).choose i0:ZMod p):=by
 have hp : 0 < p:=(Fact.out:p.Prime).pos
 have h1:(((p*i1+i0)+(p*j1+j0)).choose (p*i1+i0):ZMod p) =
   ((((p*i1+i0)+(p*j1+j0)) % p).choose ((p*i1+i0) % p):ZMod p)*((((p*i1+i0)+(p*j1+j0)) / p).choose ((p*i1+i0) / p):ZMod p):=by
  have hl:=Choose.choose_modEq_choose_mod_mul_choose_div (p:=p)
   (n:=(p*i1+i0)+(p*j1+j0)) (k:=p*i1+i0)
  have hZ:=(ZMod.intCast_eq_intCast_iff _ _ p).mpr hl
  simpa [Nat.cast_mul] using hZ
 have h2:((i0+j0).choose i0:ZMod p) =
   (((i0+j0) % p).choose (i0 % p):ZMod p)*(((i0+j0) / p).choose (i0 / p):ZMod p):=by
  have hl:=Choose.choose_modEq_choose_mod_mul_choose_div (p:=p) (n:=i0+j0) (k:=i0)
  have hZ:=(ZMod.intCast_eq_intCast_iff _ _ p).mpr hl
  simpa [Nat.cast_mul] using hZ
 have hmod_k:(p*i1+i0) % p=i0:=by rw[Nat.mul_add_mod,Nat.mod_eq_of_lt hi0]
 have hdiv_k:(p*i1+i0) / p=i1:=by
  rw[Nat.mul_add_div hp,Nat.div_eq_of_lt hi0,add_zero]
 have hsum_eq:(p*i1+i0)+(p*j1+j0)=p*(i1+j1)+(i0+j0):=by ring
 rw[h1,hsum_eq,hmod_k,hdiv_k]
 by_cases hlt:i0+j0 < p
 ·rw[Nat.mul_add_mod,Nat.mod_eq_of_lt hlt,Nat.mul_add_div hp,Nat.div_eq_of_lt hlt,add_zero]
  ring
 ·have hmod_lt:(p*(i1+j1)+(i0+j0)) % p < i0:=by
   rw[Nat.mul_add_mod]
   have hge:p≤ i0+j0:=by omega
   have hlt2:i0+j0 - p < p:=by omega
   have:(i0+j0) % p=i0+j0 - p:=by
    rw[Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt2]
   omega
  have hmod_lt2:(i0+j0) % p < i0:=by
   have hge:p≤ i0+j0:=by omega
   have hlt2:i0+j0 - p < p:=by omega
   have:(i0+j0) % p=i0+j0 - p:=by
    rw[Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt2]
   omega
  rw[Nat.choose_eq_zero_of_lt hmod_lt]
  rw[h2,Nat.mod_eq_of_lt hi0,Nat.choose_eq_zero_of_lt hmod_lt2]
  simp
lemma a_lucas (p:ℕ) [Fact p.Prime] (q r:ℕ) (hr:r < p) :
  (A0 (p*q+r):ZMod p) =
   (A0 q:ZMod p)*(A0 r:ZMod p):=by
 have hp : 0 < p:=(Fact.out:p.Prime).pos
 have h2p:(2:ZMod p)^p=2:=ZMod.pow_card (2:ZMod p)
 have hchoose:∀ (m1 m0:ℕ),m0 < p →
   ((p*q+r).choose (p*m1+m0):ZMod p) =
    (r.choose m0:ZMod p)*(q.choose m1:ZMod p):=by
  intro m1 m0 hm0
  have hl:=Choose.choose_modEq_choose_mod_mul_choose_div (p:=p) (n:=p*q+r) (k:=p*m1+m0)
  have hZ:=(ZMod.intCast_eq_intCast_iff _ _ p).mpr hl
  have h1:(p*q+r) % p=r:=by rw[Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  have h2:(p*q+r) / p=q:=by rw[Nat.mul_add_div hp,Nat.div_eq_of_lt hr,add_zero]
  have h3:(p*m1+m0) % p=m0:=by rw[Nat.mul_add_mod,Nat.mod_eq_of_lt hm0]
  have h4:(p*m1+m0) / p=m1:=by rw[Nat.mul_add_div hp,Nat.div_eq_of_lt hm0,add_zero]
  rw[h1,h2,h3,h4] at hZ
  simpa [Nat.cast_mul] using hZ
 have hpad:∀ (n M:ℕ),n≤ M →
   (A0 n:ZMod p) =
    ∑ i∈range (M+1),∑ j∈range (M+1),((n.choose i:ZMod p)^2*(n.choose j:ZMod p)^2*((i+j).choose i:ZMod p)*(2:ZMod p)^(i+j)):=by
  intro n M hM
  unfold A0 OMA.S_mo_491655.a
  push_cast
  rw[← Finset.sum_subset (range_mono (Nat.succ_le_succ hM))]
  ·apply sum_congr rfl;intro i _
   apply Finset.sum_subset (range_mono (Nat.succ_le_succ hM))
   intro j _ hjn;rw[mem_range] at hjn
   rw[Nat.choose_eq_zero_of_lt (by omega:n < j)];simp
  ·intro i _ hin;rw[mem_range] at hin
   apply sum_eq_zero;intro j _
   rw[Nat.choose_eq_zero_of_lt (by omega:n < i)];simp
 have hrect:∀ (f:ℕ→ ZMod p),∑ m∈range (p*(q+1)),f m =
    ∑ m1∈range (q+1),∑ m0∈range p,f (p*m1+m0):=by
  intro f
  have hmul:p*(q+1)=(q+1)*p:=mul_comm _ _
  rw[hmul]
  induction (q+1) with
  | zero=>simp
  | succ k ih =>
   rw[Nat.succ_mul,sum_range_add,sum_range_succ,ih]
   congr 1
   apply sum_congr rfl;intro m0 _;rw[mul_comm k p]
 have hM:p*q+r≤ p*(q+1) - 1:=by
  have:p*q+p=p*(q+1):=by ring
  omega
 rw[hpad (p*q+r) (p*(q+1) - 1) hM]
 have hlen:p*(q+1) - 1+1=p*(q+1):=by
  have : 1≤ p*(q+1):=by nlinarith
  omega
 rw[hlen,hrect]
 simp_rw[hrect]
 have hterm:∀ i1∈range (q+1),∀ i0∈range p,∀ j1∈range (q+1),∀ j0∈range p,(((p*q+r).choose (p*i1+i0):ZMod p)^2*((p*q+r).choose (p*j1+j0):ZMod p)^2*(((p*i1+i0)+(p*j1+j0)).choose (p*i1+i0):ZMod p)*(2:ZMod p)^((p*i1+i0)+(p*j1+j0))) =
   ((q.choose i1:ZMod p)^2*(q.choose j1:ZMod p)^2*((i1+j1).choose i1:ZMod p)*(2:ZMod p)^(i1+j1))*((r.choose i0:ZMod p)^2*(r.choose j0:ZMod p)^2*((i0+j0).choose i0:ZMod p)*(2:ZMod p)^(i0+j0)):=by
  intro i1 _ i0 hi0 j1 _ j0 hj0
  rw[mem_range] at hi0 hj0
  rw[hchoose i1 i0 hi0,hchoose j1 j0 hj0,s63 p i1 j1 i0 j0 hi0 hj0]
  have hpow:(2:ZMod p)^((p*i1+i0)+(p*j1+j0)) =
    (2:ZMod p)^(i1+j1)*(2:ZMod p)^(i0+j0):=by
   rw[show (p*i1+i0)+(p*j1+j0)=p*(i1+j1)+(i0+j0) by ring,pow_add,pow_mul,h2p]
  rw[hpow];ring
 have hrewrite :
   ∑ i1∈range (q+1),∑ i0∈range p,∑ j1∈range (q+1),∑ j0∈range p,(((p*q+r).choose (p*i1+i0):ZMod p)^2*((p*q+r).choose (p*j1+j0):ZMod p)^2*(((p*i1+i0)+(p*j1+j0)).choose (p*i1+i0):ZMod p)*(2:ZMod p)^((p*i1+i0)+(p*j1+j0))) =
   (∑ i1∈range (q+1),∑ j1∈range (q+1),((q.choose i1:ZMod p)^2*(q.choose j1:ZMod p)^2*((i1+j1).choose i1:ZMod p)*(2:ZMod p)^(i1+j1)))*(∑ i0∈range p,∑ j0∈range p,((r.choose i0:ZMod p)^2*(r.choose j0:ZMod p)^2*((i0+j0).choose i0:ZMod p)*(2:ZMod p)^(i0+j0))):=by
  calc
   _=∑ i1∈range (q+1),∑ i0∈range p,∑ j1∈range (q+1),∑ j0∈range p,((q.choose i1:ZMod p)^2*(q.choose j1:ZMod p)^2*((i1+j1).choose i1:ZMod p)*(2:ZMod p)^(i1+j1))*((r.choose i0:ZMod p)^2*(r.choose j0:ZMod p)^2*((i0+j0).choose i0:ZMod p)*(2:ZMod p)^(i0+j0)):=by
      apply sum_congr rfl;intro i1 hi1
      apply sum_congr rfl;intro i0 hi0
      apply sum_congr rfl;intro j1 hj1
      apply sum_congr rfl;intro j0 hj0
      exact hterm i1 hi1 i0 hi0 j1 hj1 j0 hj0
   _=∑ i1∈range (q+1),∑ j1∈range (q+1),∑ i0∈range p,∑ j0∈range p,((q.choose i1:ZMod p)^2*(q.choose j1:ZMod p)^2*((i1+j1).choose i1:ZMod p)*(2:ZMod p)^(i1+j1))*((r.choose i0:ZMod p)^2*(r.choose j0:ZMod p)^2*((i0+j0).choose i0:ZMod p)*(2:ZMod p)^(i0+j0)):=by
      apply sum_congr rfl;intro i1 _;exact sum_comm
   _=_:=by
      rw[sum_mul];apply sum_congr rfl;intro i1 _
      rw[sum_mul];apply sum_congr rfl;intro j1 _
      rw[mul_sum];apply sum_congr rfl;intro i0 _
      rw[mul_sum]
 rw[hrewrite]
 have h1:(A0 q:ZMod p) =
   ∑ i1∈range (q+1),∑ j1∈range (q+1),((q.choose i1:ZMod p)^2*(q.choose j1:ZMod p)^2*((i1+j1).choose i1:ZMod p)*(2:ZMod p)^(i1+j1)):=by
  unfold A0 OMA.S_mo_491655.a;push_cast;rfl
 have h2:=hpad r (p - 1) (by omega)
 have hp1:p - 1+1=p:=by omega
 rw[hp1] at h2
 rw[← h1,← h2]
def s57 {R:Type} [CommRing R] (P:Pl R):Pl R :=
 Polynomial.X*P.derivative
lemma s115 {R:Type} [CommRing R] (P:Pl R) :
  (s57 P:PS R)=thPS (P:PS R):=by
 ext n
 rw[Polynomial.coeff_coe,s16,Polynomial.coeff_coe,s57]
 cases n with
 | zero=>simp
 | succ m=>simp[Polynomial.coeff_X_mul,Polynomial.coeff_derivative];ring
lemma s23 {R:Type} [CommRing R] (k:ℕ) (f:ℕ→ R) (N:ℕ) :
  (s57^[k] (∑ n∈range N,Polynomial.C (f n)*Polynomial.X^n)).eval 1 =
   ∑ n∈range N,(n:R)^k*f n:=by
 have hiter:s57^[k] (∑ n∈range N,Polynomial.C (f n)*Polynomial.X^n) =
   ∑ n∈range N,Polynomial.C ((n:R)^k*f n)*Polynomial.X^n:=by
  induction k with
  | zero=>simp
  | succ r ih =>
   rw[Function.iterate_succ_apply',ih,s57,Polynomial.derivative_sum,mul_sum]
   apply sum_congr rfl;intro n _
   rw[Polynomial.derivative_C_mul_X_pow]
   cases n with
   | zero=>simp[pow_succ']
   | succ m =>
    rw[show (m+1:ℕ) - 1=m by rfl]
    simp only[map_mul,map_pow,Polynomial.C_eq_natCast,pow_succ']
    ring
 rw[hiter,Polynomial.eval_finsetSum]
 apply sum_congr rfl;intro n _
 simp
theorem pieceB_Q_dvd (p:ℕ) (hp:p.Prime) (hp13 : 13 < p) :
  let X:=∑ n∈range p,A0 n
  let Y:=∑ n∈range p,(n:ℤ)*A0 n
  let Z:=∑ n∈range p,(n:ℤ)^2*A0 n
  (p:ℤ)∣40*(17*Y+15*Z)^2+X*(1063*X+7172*Y+6420*Z):=by
 have:Fact p.Prime:=⟨hp⟩
 dsimp only
 rw[← ZMod.intCast_zmod_eq_zero_iff_dvd]
 let f:=Int.castRingHom (ZMod p)
 let yp:PS (ZMod p):=PowerSeries.map f y_ps
 have hQ0:Q_ps yp=0:=by
  have hmap:=congrArg (PowerSeries.map f) s79
  rw[map_zero] at hmap
  have hmap_poly:∀ q:s1,PowerSeries.map f (s0 q:PS ℤ)=s0 q:=by
   intro q;ext n
   rw[PowerSeries.coeff_map,s10,s10]
   simp[f]
  have hmap_th:∀ g:PS ℤ,PowerSeries.map f (thPS g)=thPS (PowerSeries.map f g):=by
   intro g;ext n
   rw[PowerSeries.coeff_map,s16,s16,PowerSeries.coeff_map]
   simp[f]
  simp only[Q_ps,map_add,map_mul,hmap_poly,hmap_th] at hmap ⊢
  exact hmap
 let Yp:Pl (ZMod p):=∑ n∈range p,Polynomial.C (A0 n:ZMod p)*Polynomial.X^n
 let yf:PS (ZMod p):=PowerSeries.mk fun n=>if p∣n then (A0 (n / p):ZMod p) else 0
 have hyp_fac:yp=(Yp:PS (ZMod p))*yf:=by
  ext n
  rw[PowerSeries.coeff_map,show PowerSeries.coeff n y_ps=A0 n from PowerSeries.coeff_mk n _]
  rw[s9]
  have hYp_c:∀ k,PowerSeries.coeff k (Yp:PS (ZMod p)) =
    if k < p then (A0 k:ZMod p) else 0:=by
   intro k
   rw[Polynomial.coeff_coe,Polynomial.finsetSum_coeff]
   simp only[Polynomial.coeff_C_mul_X_pow]
   by_cases hk:k < p
   ·rw[sum_eq_single k]
    ·simp[hk]
    ·intro b _ hbk;simp[hbk.symm]
    ·intro hmem;exact absurd (mem_range.mpr hk) hmem
   ·simp only[hk,↓reduceIte]
    apply sum_eq_zero;intro b hb
    rw[mem_range] at hb
    simp[show k≠b by omega]
  have huniq:∀ k∈range (n+1),k≠n % p →
    PowerSeries.coeff k (Yp:PS (ZMod p))*PowerSeries.coeff (n - k) yf=0:=by
   intro k hk hne
   rw[hYp_c,PowerSeries.coeff_mk]
   split_ifs with h1 h2
   ·exfalso
    rw[mem_range] at hk
    obtain ⟨d,hd⟩:=h2
    have:n=p*d+k:=by omega
    have:n % p=k:=by rw[this,Nat.mul_add_mod,Nat.mod_eq_of_lt h1]
    exact hne this.symm
   ·simp
   ·simp
   ·simp
  rw[sum_eq_single (n % p) huniq]
  ·have hmod_lt:n % p < p:=Nat.mod_lt n hp.pos
   have hdvd:p∣n - n % p:=⟨n / p,by have:=Nat.div_add_mod n p;omega⟩
   have hdiv:(n - n % p) / p=n / p:=by
    have h1:n - n % p=p*(n / p):=by have:=Nat.div_add_mod n p;omega
    rw[h1,Nat.mul_div_cancel_left _ hp.pos]
   rw[hYp_c,PowerSeries.coeff_mk,if_pos hmod_lt,if_pos hdvd,hdiv]
   have hluc:=a_lucas p (n / p) (n % p) hmod_lt
   have hdm:p*(n / p)+n % p=n:=Nat.div_add_mod n p
   rw[hdm] at hluc
   simpa [f,mul_comm] using hluc
  ·intro hmem
   exfalso;apply hmem;rw[mem_range]
   exact Nat.lt_succ_of_le (Nat.mod_le n p)
 have hyf_th:thPS yf=0:=by
  ext n
  rw[s16,PowerSeries.coeff_mk,map_zero]
  split_ifs with h
  ·obtain ⟨k,rfl⟩:=h
   simp
  ·simp
 have hth_fac:∀ k,thPS^[k] yp=((s57^[k] Yp:Pl (ZMod p)):PS (ZMod p))*yf:=by
  intro k
  induction k with
  | zero=>simpa using hyp_fac
  | succ r ih =>
   rw[Function.iterate_succ_apply',ih,s107,hyf_th,mul_zero,add_zero,← s115,Function.iterate_succ_apply']
 let QP:Pl (ZMod p) :=
  let Y1:=s57 Yp
  let Y2:=s57 Y1
  let Y3:=s57 Y2
  s5 s58*Yp*Yp+s5 s45*Yp*Y1+s5 s48*Yp*Y2+s5 s34*Yp*Y3+s5 s55*Y1*Y1+s5 s47*Y1*Y2+s5 s37*Y1*Y3+s5 s54*Y2*Y2+s5 s39*Y2*Y3+s5 s49*Y3*Y3
 have hQP_mul:(QP:PS (ZMod p))*yf^2=0:=by
  have ht1:=hth_fac 1
  have ht2:=hth_fac 2
  have ht3:=hth_fac 3
  simp only[Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id_eq] at ht1 ht2 ht3
  rw[← hQ0]
  dsimp only[QP,Q_ps]
  rw[ht3,ht2,ht1,hyp_fac]
  simp only[Polynomial.coe_add,Polynomial.coe_mul,s69]
  ring
 have hyf_unit:IsUnit (yf^2):=by
  apply IsUnit.pow
  rw[PowerSeries.isUnit_iff_constantCoeff]
  have h0:PowerSeries.constantCoeff yf=1:=by
   rw[← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_mk,if_pos (dvd_zero p),Nat.zero_div,s38.1]
   simp
  rw[h0]
  exact isUnit_one
 have hQP_ps:(QP:PS (ZMod p))=0:=by
  obtain ⟨u,hu⟩:=hyf_unit
  calc
   (QP:PS (ZMod p))=(QP:PS (ZMod p))*(yf^2*↑u⁻¹):=by
     rw[← hu,Units.mul_inv,mul_one]
   _=((QP:PS (ZMod p))*yf^2)*↑u⁻¹:=by ring
   _=0:=by rw[hQP_mul,zero_mul]
 have hQP_zero:QP=0:=by
  ext n
  have:=congrArg (PowerSeries.coeff n) hQP_ps
  simpa [Polynomial.coeff_coe] using this
 have hev:=congrArg (Polynomial.eval (1:ZMod p)) hQP_zero
 simp only[QP,Polynomial.eval_zero,Polynomial.eval_add,Polynomial.eval_mul,s43] at hev
 have he0:=s23 0 (fun n=>(A0 n:ZMod p)) p
 have he1:=s23 1 (fun n=>(A0 n:ZMod p)) p
 have he2:=s23 2 (fun n=>(A0 n:ZMod p)) p
 simp only[Function.iterate_zero,Function.iterate_succ,Function.comp_apply,id_eq,pow_zero,one_mul,pow_one] at he0 he1 he2
 have hs00:s58.sum=25600*1063:=by decide
 have hs01:s45.sum=25600*7172:=by decide
 have hs02:s48.sum=25600*6420:=by decide
 have hs03:s34.sum=0:=by decide
 have hs11:s55.sum=25600*11560:=by decide
 have hs12:s47.sum=25600*20400:=by decide
 have hs13:s37.sum=0:=by decide
 have hs22:s54.sum=25600*9000:=by decide
 have hs23:s39.sum=0:=by decide
 have hs33:s49.sum=0:=by decide
 rw[hs00,hs01,hs02,hs03,hs11,hs12,hs13,hs22,hs23,hs33,he0,he1,he2] at hev
 have h25600:(25600:ZMod p)≠0:=by
  intro h0
  have hdvd:p∣25600:=by
   have:=(ZMod.natCast_eq_zero_iff 25600 p).mp (by simpa using h0)
   exact this
  have hfac : 25600=2^10*5^2:=by norm_num
  rw[hfac] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h5
  ·have:=hp.dvd_of_dvd_pow h2
   have:=Nat.le_of_dvd (by norm_num) this;omega
  ·have:=hp.dvd_of_dvd_pow h5
   have:=Nat.le_of_dvd (by norm_num) this;omega
 have hQ_eq:(25600:ZMod p)*((40*(17*∑ n∈range p,(n:ℤ)*A0 n+15*∑ n∈range p,(n:ℤ)^2*A0 n)^2+(∑ n∈range p,A0 n)*(1063*∑ n∈range p,A0 n+7172*∑ n∈range p,(n:ℤ)*A0 n+6420*∑ n∈range p,(n:ℤ)^2*A0 n):ℤ):ZMod p)=0:=by
  push_cast at hev ⊢
  linear_combination hev
 exact (mul_eq_zero.mp hQ_eq).resolve_left h25600
end MO491655H2_B

namespace MO491655H2_C1
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators
section QuadChar
variable {p m:ℕ}
def chi (p m:ℕ) (x:ZMod p):ℤ :=
 if x=0 then 0 else if x^m=1 then 1 else -1
lemma u8:chi p m 0=0:=by simp[chi]
lemma u10 [Fact p.Prime] (hm : 2*m+1=p) {x:ZMod p} (hx:x≠0) :
  x^m=1∨x^m=-1:=by
 have hsq:(x^m)^2=1:=by
  rw[← pow_mul,mul_comm,show 2*m=p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hx
 have h0:(x^m - 1)*(x^m+1)=0:=by linear_combination hsq
 rcases mul_eq_zero.mp h0 with h | h
 ·left;exact sub_eq_zero.mp h
 ·right;exact eq_neg_of_add_eq_zero_left h
lemma u3 [Fact p.Prime] (hm : 2*m+1=p):(2:ZMod p)≠0:=by
 intro h0
 have hdvd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
 have hle:=Nat.le_of_dvd (by norm_num) hdvd
 have h2le:=(Fact.out:p.Prime).two_le
 omega
lemma u60 [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m) (x:ZMod p) :
  (chi p m x:ZMod p)=x^m:=by
 by_cases hx:x=0
 ·subst hx;simp[chi,zero_pow (by omega:m≠0)]
 ·simp only[chi,hx,↓reduceIte]
  rcases u10 hm hx with h | h
  ·simp[h]
  ·have hne:(-1:ZMod p)≠1:=by
    intro heq
    exact u3 hm (by linear_combination -heq)
   rw[h,if_neg hne];simp
lemma u6 [Fact p.Prime] (hm : 2*m+1=p) (a b:ZMod p) :
  chi p m (a*b)=chi p m a*chi p m b:=by
 have hne:(-1:ZMod p)≠1:=by
  intro heq
  exact u3 hm (by linear_combination -heq)
 by_cases ha:a=0
 ·subst ha;simp[chi]
 by_cases hb:b=0
 ·subst hb;simp[chi]
 have hab:a*b≠0:=mul_ne_zero ha hb
 simp only[chi,ha,hb,hab,↓reduceIte,mul_pow]
 rcases u10 hm ha with h1 | h1 <;>
 rcases u10 hm hb with h2 | h2 <;>
 simp[h1,h2,hne]
lemma u30 [Fact p.Prime] (hm : 2*m+1=p) {a:ZMod p} (ha:a≠0) :
  chi p m (a^2)=1:=by
 rw[sq,u6 hm]
 simp only[chi,ha,↓reduceIte]
 split_ifs<;>ring
lemma u33 [Fact p.Prime]:chi p m 1=1:=by
 simp[chi,one_ne_zero]
lemma chi_inv [Fact p.Prime] (hm : 2*m+1=p) (a:ZMod p) :
  chi p m a⁻¹=chi p m a:=by
 by_cases ha:a=0
 ·subst ha;simp[chi]
 have h:=u6 hm a a⁻¹
 rw[mul_inv_cancel₀ ha,u33] at h
 have hpm:chi p m a=1∨chi p m a=-1:=by
  simp only[chi,ha,↓reduceIte];split_ifs<;>simp
 rcases hpm with h2 | h2<;>rw[h2] at h ⊢<;>linarith
lemma chi_div [Fact p.Prime] (hm : 2*m+1=p) (a b:ZMod p) :
  chi p m (a / b)=chi p m a*chi p m b:=by
 rw[div_eq_mul_inv,u6 hm,chi_inv hm]
lemma u5 [Fact p.Prime] (hm : 2*m+1=p) (a b:ZMod p) (hb:b≠0) :
  chi p m (a*b^2)=chi p m a:=by
 rw[u6 hm,u30 hm hb,mul_one]
lemma u23 [Fact p.Prime] (hm : 2*m+1=p):chi p m 4=1:=by
 rw[show (4:ZMod p)=2^2 by norm_num]
 exact u30 hm (u3 hm)
lemma u58 [Fact p.Prime] (hm : 2*m+1=p):chi p m (-1)^2=1:=by
 rw[sq,← u6 hm];norm_num [u33]
lemma u61 [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m) :
  ∑ x:ZMod p,chi p m x=0:=by
 obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod p)ˣ)
 have hord:orderOf g=p - 1:=by
  rw[orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
 have hgm_ne:(g:ZMod p)^m≠1:=by
  intro h1
  have hgu:g^m=1:=Units.ext (by simpa using h1)
  have hdvd:orderOf g∣m:=orderOf_dvd_of_pow_eq_one hgu
  rw[hord] at hdvd
  have:=Nat.le_of_dvd (by omega) hdvd
  omega
 have hchig:chi p m (g:ZMod p)=-1:=by
  simp[chi,Units.ne_zero g,hgm_ne]
 have hshift : ∑ x:ZMod p,chi p m ((g:ZMod p)*x)=∑ x:ZMod p,chi p m x :=
  Fintype.sum_equiv (Equiv.mulLeft₀ (g:ZMod p) (Units.ne_zero g)) _ _ (fun _=>rfl)
 have hmul : ∑ x:ZMod p,chi p m ((g:ZMod p)*x)=- ∑ x:ZMod p,chi p m x:=by
  simp_rw[u6 hm,hchig,neg_one_mul,sum_neg_distrib]
 linarith
lemma u16 [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m)
  (a b:ZMod p) (ha:a≠0) :
  ∑ x:ZMod p,chi p m (a*x+b)=0:=by
 have heq : ∑ x:ZMod p,chi p m (a*x+b)=∑ y:ZMod p,chi p m y :=
  Fintype.sum_equiv ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)) _ _ (fun _=>rfl)
 rw[heq,u61 hm hm1]
lemma u32 [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m) (d:ZMod p) :
  ((univ.filter fun y:ZMod p=>y^2=d).card:ℤ)=1+chi p m d:=by
 have h2:(2:ZMod p)≠0:=u3 hm
 by_cases hd:d=0
 ·subst hd
  have hfilt:(univ.filter fun y:ZMod p=>y^2=0)={0}:=by
   ext y;simp[sq_eq_zero_iff]
  rw[hfilt,card_singleton,u8];norm_num
 ·by_cases hsq:∃ r:ZMod p,r^2=d
  ·obtain ⟨r,rfl⟩:=hsq
   have hr:r≠0:=by intro h0;subst h0;exact hd (by ring)
   have hne:r≠-r:=by
    intro heq;apply hr
    have : 2*r=0:=by linear_combination heq
    exact (mul_eq_zero.mp this).resolve_left h2
   have hfilt:(univ.filter fun y:ZMod p=>y^2=r^2)={r,-r}:=by
    ext y
    simp only[mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    ·intro h
     have:(y - r)*(y+r)=0:=by linear_combination h
     rcases mul_eq_zero.mp this with h1 | h1
     ·left;exact sub_eq_zero.mp h1
     ·right;exact eq_neg_of_add_eq_zero_left h1
    ·rintro (rfl | rfl)<;>ring
   rw[hfilt,card_pair hne,u30 hm hr];norm_num
  ·have hfilt:(univ.filter fun y:ZMod p=>y^2=d)=∅:=by
    ext y;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    intro h;exact hsq ⟨y,h⟩
   have hchi:chi p m d=-1:=by
    simp only[chi,hd,↓reduceIte]
    split_ifs with h1
    ·exfalso
     obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod p)ˣ)
     have hord:orderOf g=p - 1:=by
      rw[orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
     let du:(ZMod p)ˣ:=Units.mk0 d hd
     obtain ⟨k,hk⟩:=Subgroup.mem_zpowers_iff.mp (hg du)
     have hgm:g^(k*(m:ℤ))=1:=by
      rw[zpow_mul,hk]
      exact Units.ext (by simpa [du] using h1)
     have hdvd:(orderOf g:ℤ)∣k*(m:ℤ):=orderOf_dvd_iff_zpow_eq_one.mpr hgm
     rw[hord,show ((p - 1:ℕ):ℤ)=2*(m:ℤ) by omega] at hdvd
     obtain ⟨q,hq⟩:=hdvd
     have hk2:k=2*q:=by
      have hm0:(m:ℤ)≠0:=by omega
      have:(k - 2*q)*(m:ℤ)=0:=by linear_combination hq
      linarith [(mul_eq_zero.mp this).resolve_right hm0]
     apply hsq
     refine ⟨((g^q:(ZMod p)ˣ):ZMod p),?_⟩
     have hsq_u:(g^q)^2=du:=by
      rw[← hk,hk2,show (2*q:ℤ)=q*(2:ℕ) by ring,zpow_mul,zpow_natCast]
     have:=congrArg (fun u:(ZMod p)ˣ=>(u:ZMod p)) hsq_u
     simpa [du] using this
    ·rfl
   rw[hfilt,card_empty,hchi];norm_num
lemma u13 [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m)
  (a b c:ZMod p) (ha:a≠0) :
  ((univ.filter fun x:ZMod p=>a*x^2+b*x+c=0).card:ℤ) =
   1+chi p m (b^2 - 4*a*c):=by
 have h2a : 2*a≠0:=mul_ne_zero (u3 hm) ha
 have h4a : 4*a≠0:=by
  rw[show (4:ZMod p)*a=2*(2*a) by ring]
  exact mul_ne_zero (u3 hm) h2a
 let e:ZMod p ≃ ZMod p:=(Equiv.mulLeft₀ (2*a) h2a).trans (Equiv.addRight b)
 have hcard:(univ.filter fun x:ZMod p=>a*x^2+b*x+c=0).card =
   (univ.filter fun y:ZMod p=>y^2=b^2 - 4*a*c).card:=by
  refine Finset.card_bij (fun x _=>e x) ?_ ?_ ?_
  ·intro x hx
   simp only[mem_filter,mem_univ,true_and] at hx ⊢
   change (2*a*x+b)^2=b^2 - 4*a*c
   linear_combination 4*a*hx
  ·intro x1 _ x2 _ h;exact e.injective h
  ·intro y hy
   simp only[mem_filter,mem_univ,true_and] at hy
   refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
   simp only[mem_filter,mem_univ,true_and]
   have hye : 2*a*e.symm y+b=y:=e.apply_symm_apply y
   have h0 : 4*a*(a*(e.symm y)^2+b*e.symm y+c)=0:=by
    linear_combination (2*a*e.symm y+b+y)*hye+hy
   exact (mul_eq_zero.mp h0).resolve_left h4a
 rw[hcard,u32 hm hm1]
lemma u44 [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m)
  (d:ZMod p) (hd:d≠0) :
  ∑ y:ZMod p,chi p m (y^2 - d)=-1:=by
 have h2ne:(2:ZMod p)≠0:=u3 hm
 let S:=univ.filter fun q:ZMod p × ZMod p=>q.2^2=q.1^2 - d
 have hA:(S.card:ℤ)=(p:ℤ)+∑ y:ZMod p,chi p m (y^2 - d):=by
  have hfib:S.card=∑ y:ZMod p,(univ.filter fun w:ZMod p=>w^2=y^2 - d).card:=by
   have h1:S=univ.biUnion fun y:ZMod p =>
     (univ.filter fun w:ZMod p=>w^2=y^2 - d).image fun w=>(y,w):=by
    ext ⟨y,w⟩;simp[S]
   rw[h1,Finset.card_biUnion]
   ·apply sum_congr rfl;intro y _
    rw[Finset.card_image_of_injective]
    intro w1 w2 h;simpa using h
   ·intro y1 _ y2 _ hne
    dsimp only[Function.onFun]
    rw[Finset.disjoint_left]
    intro ⟨a,b⟩ h1 h2
    simp only[mem_image,mem_filter,mem_univ,true_and] at h1 h2
    obtain ⟨_,_,h1'⟩:=h1;obtain ⟨_,_,h2'⟩:=h2
    exact hne (by cases h1';cases h2';rfl)
  rw[hfib,Nat.cast_sum]
  simp_rw[u32 hm hm1,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
 have hB:S.card=p - 1:=by
  have hbij:S.card=(univ.filter fun u:ZMod p=>u≠0).card:=by
   refine Finset.card_bij (fun q _=>q.2 - q.1) ?_ ?_ ?_
   ·intro ⟨y,w⟩ hq
    simp only[S,mem_filter,mem_univ,true_and] at hq ⊢
    intro h0
    have:(w - y)*(w+y)=-d:=by linear_combination hq
    rw[h0,zero_mul] at this
    exact hd (by linear_combination this)
   ·intro ⟨y1,w1⟩ h1 ⟨y2,w2⟩ h2 heq
    simp only[S,mem_filter,mem_univ,true_and] at h1 h2
    dsimp only at heq
    have hu1:w1 - y1≠0:=by
     intro h0;have:(w1 - y1)*(w1+y1)=-d:=by linear_combination h1
     rw[h0,zero_mul] at this;exact hd (by linear_combination this)
    have hp1:(w1 - y1)*(w1+y1)=-d:=by linear_combination h1
    have hp2:(w2 - y2)*(w2+y2)=-d:=by linear_combination h2
    have hadd:w1+y1=w2+y2:=by
     apply mul_left_cancel₀ hu1
     rw[hp1,heq,hp2]
    have hw:w1=w2:=by
     have : 2*(w1 - w2)=0:=by linear_combination heq+hadd
     exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
    have hy:y1=y2:=by
     have : 2*(y1 - y2)=0:=by linear_combination hadd - heq
     exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
    exact Prod.ext hy hw
   ·intro u hu
    simp only[mem_filter,mem_univ,true_and] at hu
    let y:ZMod p:=(-d*u⁻¹ - u)*(2:ZMod p)⁻¹
    let w:ZMod p:=(-d*u⁻¹+u)*(2:ZMod p)⁻¹
    refine ⟨(y,w),?_,?_⟩
    ·simp only[S,mem_filter,mem_univ,true_and,y,w]
     have h2i:(2:ZMod p)*2⁻¹=1:=mul_inv_cancel₀ h2ne
     have hui:u*u⁻¹=1:=mul_inv_cancel₀ hu
     have h4i:(2⁻¹:ZMod p)^2*4=1:=by
      calc
       (2⁻¹:ZMod p)^2*4=(2*2⁻¹)^2:=by ring
       _=1:=by rw[h2i,one_pow]
     exact sub_eq_zero.mp (by
      calc
       ((-d*u⁻¹+u)*2⁻¹)^2 - (((-d*u⁻¹ - u)*2⁻¹)^2 - d)
        = (2⁻¹)^2*4*(-d*(u*u⁻¹))+d:=by ring
       _=1*(-d*1)+d:=by rw[h4i,hui]
       _=0:=by ring)
    ·dsimp only[y,w]
     have h2i:(2:ZMod p)*2⁻¹=1:=mul_inv_cancel₀ h2ne
     calc
      (-d*u⁻¹+u)*2⁻¹ - (-d*u⁻¹ - u)*2⁻¹
       = u*(2*2⁻¹):=by ring
      _=u:=by rw[h2i,mul_one]
  rw[hbij]
  have hcompl:(univ.filter fun u:ZMod p=>u≠0)=univ.erase 0:=by
   ext u;simp
  rw[hcompl,Finset.card_erase_of_mem (mem_univ 0),Finset.card_univ,ZMod.card]
 have hp1 : 1≤ p:=(Fact.out:p.Prime).one_le
 have hBZ:(S.card:ℤ)=(p:ℤ) - 1:=by rw[hB,Nat.cast_sub hp1,Nat.cast_one]
 linarith
lemma u17 [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m)
  (a b c:ZMod p) (ha:a≠0) :
  ∑ x:ZMod p,chi p m (a*x^2+b*x+c) =
   if b^2 - 4*a*c=0 then ((p:ℤ) - 1)*chi p m a else -chi p m a:=by
 have h2a : 2*a≠0:=mul_ne_zero (u3 hm) ha
 have h4a:chi p m (4*a)=chi p m a:=by
  rw[u6 hm,u23 hm,one_mul]
 have hstep:∀ x:ZMod p,chi p m (a*x^2+b*x+c) =
   chi p m a*chi p m ((2*a*x+b)^2 - (b^2 - 4*a*c)):=by
  intro x
  have hid:(2*a*x+b)^2 - (b^2 - 4*a*c)=4*a*(a*x^2+b*x+c):=by ring
  rw[hid,u6 hm,h4a]
  have hsq:chi p m a*chi p m a=1:=by
   rw[← u6 hm,← sq,u30 hm ha]
  linear_combination (chi p m (a*x^2+b*x+c))*(1 - hsq)
 simp_rw[hstep,← mul_sum]
 let e:ZMod p ≃ ZMod p:=(Equiv.mulLeft₀ (2*a) h2a).trans (Equiv.addRight b)
 have hre : ∑ x:ZMod p,chi p m ((2*a*x+b)^2 - (b^2 - 4*a*c)) =
   ∑ y:ZMod p,chi p m (y^2 - (b^2 - 4*a*c)) :=
  Fintype.sum_equiv e _ _ (fun _=>rfl)
 rw[hre]
 split_ifs with hdisc
 ·rw[hdisc]
  have h0 : ∑ y:ZMod p,chi p m (y^2 - 0)=(p:ℤ) - 1:=by
   have hterm:∀ y:ZMod p,chi p m (y^2 - 0)=if y=0 then 0 else 1:=by
    intro y;rw[sub_zero]
    by_cases hy:y=0
    ·subst hy;simp[chi]
    ·simp[hy,u30 hm hy]
   simp_rw[hterm]
   rw[sum_ite,Finset.sum_const_zero,zero_add,sum_const,nsmul_eq_mul,mul_one]
   have hcompl:(univ.filter fun y:ZMod p=>¬ y=0)=univ.erase 0:=by
    ext y;simp
   rw[hcompl,Finset.card_erase_of_mem (mem_univ 0),Finset.card_univ,ZMod.card,Nat.cast_sub (Fact.out:p.Prime).one_le,Nat.cast_one]
  rw[h0];ring
 ·rw[u44 hm hm1 _ hdisc];ring
lemma u37 [Fact p.Prime] (k:ℕ) :
  ∑ x:ZMod p,(if x=0 then (0:ZMod p) else x^k) =
   if (p - 1)∣k then -1 else 0:=by
 have hp : 1≤ p:=(Fact.out:p.Prime).one_le
 by_cases hdvd:(p - 1)∣k
 ·rw[if_pos hdvd]
  obtain ⟨q,rfl⟩:=hdvd
  have hterm:∀ x:ZMod p,(if x=0 then (0:ZMod p) else x^((p - 1)*q)) =
    if x=0 then 0 else 1:=by
   intro x
   split_ifs with hx
   ·rfl
   ·rw[pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  simp_rw[hterm]
  rw[sum_ite,Finset.sum_const_zero,zero_add,sum_const,nsmul_eq_mul,mul_one]
  have hcompl:(univ.filter fun x:ZMod p=>¬ x=0)=univ.erase 0:=by
   ext x;simp
  rw[hcompl,Finset.card_erase_of_mem (mem_univ 0),Finset.card_univ,ZMod.card,Nat.cast_sub hp,ZMod.natCast_self,Nat.cast_one,zero_sub]
 ·rw[if_neg hdvd]
  obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod p)ˣ)
  have hord:orderOf g=p - 1:=by
   rw[orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
  have hgk:(g:ZMod p)^k≠1:=by
   intro h1
   have hgu:g^k=1:=Units.ext (by simpa using h1)
   exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one hgu)
  have hshift : ∑ x:ZMod p,(if (g:ZMod p)*x=0 then (0:ZMod p) else ((g:ZMod p)*x)^k) =
    ∑ x:ZMod p,(if x=0 then (0:ZMod p) else x^k) :=
   Fintype.sum_equiv (Equiv.mulLeft₀ (g:ZMod p) (Units.ne_zero g)) _ _ (fun _=>rfl)
  have hmul : ∑ x:ZMod p,(if (g:ZMod p)*x=0 then (0:ZMod p) else ((g:ZMod p)*x)^k) =
    (g:ZMod p)^k*∑ x:ZMod p,(if x=0 then (0:ZMod p) else x^k):=by
   rw[mul_sum]
   apply sum_congr rfl;intro x _
   by_cases hx:x=0
   ·subst hx;simp
   ·have hgx:(g:ZMod p)*x≠0:=mul_ne_zero (Units.ne_zero g) hx
    simp[hx,hgx,mul_pow]
  have h0:((g:ZMod p)^k - 1)*∑ x:ZMod p,(if x=0 then (0:ZMod p) else x^k)=0:=by
   linear_combination hmul.symm.trans hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hgk)
lemma u45 [Fact p.Prime] (k:ℤ) :
  ∑ x:ZMod p,(if x=0 then (0:ZMod p) else x^k) =
   if ((p - 1:ℕ):ℤ)∣k then -1 else 0:=by
 have hp1 : 1≤ p - 1:=by have:=(Fact.out:p.Prime).two_le;omega
 obtain ⟨r,q,rfl⟩:∃ r:ℕ,∃ q:ℤ,k=r+q*((p - 1:ℕ):ℤ):=by
  refine ⟨(k % ((p - 1:ℕ):ℤ)).toNat,k / ((p - 1:ℕ):ℤ),?_⟩
  have hmod_nn : 0≤ k % ((p - 1:ℕ):ℤ):=Int.emod_nonneg k (by omega)
  have hdm:=Int.emod_add_mul_ediv k ((p - 1:ℕ):ℤ)
  rw[Int.toNat_of_nonneg hmod_nn]
  linarith
 have hterm:∀ x:ZMod p,(if x=0 then (0:ZMod p) else x^((r:ℤ)+q*((p - 1:ℕ):ℤ))) =
   if x=0 then 0 else x^r:=by
  intro x
  split_ifs with hx
  ·rfl
  ·rw[zpow_add₀ hx,zpow_natCast,mul_comm q,zpow_mul,zpow_natCast,ZMod.pow_card_sub_one_eq_one hx,one_zpow,mul_one]
 simp_rw[hterm,u37]
 have hdvd_iff:((p - 1:ℕ):ℤ)∣((r:ℤ)+q*((p - 1:ℕ):ℤ))↔(p - 1)∣r:=by
  rw[← Int.natCast_dvd_natCast]
  constructor
  ·intro ⟨t,ht⟩;exact ⟨t - q,by linarith⟩
  ·intro ⟨t,ht⟩;exact ⟨t+q,by linarith⟩
 rw[if_congr hdvd_iff.symm rfl rfl]
lemma u36 {α β:Type} [Fintype α] [Fintype β] [DecidableEq β]
  (S:Finset α) (h : α→ β) (g : β→ ℤ) :
  ∑ x∈S,g (h x)=∑ y : β,((S.filter fun x=>h x=y).card:ℤ)*g y:=by
 have hpart : ∑ x∈S,g (h x)=∑ y : β,∑ x∈S.filter (fun x=>h x=y),g (h x):=by
  rw[Finset.sum_fiberwise]
 rw[hpart]
 apply sum_congr rfl;intro y _
 have hc : ∑ x∈S.filter (fun x=>h x=y),g (h x) =
   ∑ _x∈S.filter (fun x=>h x=y),g y:=by
  apply sum_congr rfl;intro x hx
  rw[mem_filter] at hx;rw[hx.2]
 rw[hc,sum_const,nsmul_eq_mul]
end QuadChar
abbrev L1:=LP ℤ
abbrev L2:=LP (LP ℤ)
def xu_L:L2:=(1+T 1)*(1+2*T (-1))
def xv_L:L2:=(1+T 1)*2*T (-1)
def yu_L:L2:=C ((1+T 1)*(1+2*T (-1)))
def yv_L:L2:=C ((1+T 1)*2*T (-1))
def AL:L2:=xu_L*yu_L+xv_L*yv_L - 1
def BL:L2:=xv_L*yu_L
def EL:L2:=xu_L*yv_L
def DL:L2:=AL^2 - 4*BL*EL
def u57 (p:ℕ) (u v:ZMod p):ZMod p :=
 let xu:=(1+u)*(1+2*u⁻¹)
 let xv:=(1+u)*2*u⁻¹
 let yu:=(1+v)*(1+2*v⁻¹)
 let yv:=(1+v)*2*v⁻¹
 let A:=xu*yu+xv*yv - 1
 A^2 - 4*(xv*yu)*(xu*yv)
def sumD (p m:ℕ) [NeZero p]:ℤ :=
 ∑ u:ZMod p,∑ v:ZMod p,if u=0∨v=0 then 0 else chi p m (u57 p u v)
def u18 {R:Type} [Field R] (f:L1) (x:R):R :=
 (AddMonoidAlgebra.coeffAddEquiv f).sum fun i c=>(c:R)*x^i
def u7 {R:Type} [Field R] (f:L2) (u v:R):R :=
 (AddMonoidAlgebra.coeffAddEquiv f).sum fun i g=>u18 g v*u^i
lemma u27 {R:Type} [Field R] (f g:L1) (x:R) :
  u18 (f+g) x=u18 f x+u18 g x:=by
 simp only[u18,map_add]
 exact Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by push_cast;ring)
lemma u11 {R:Type} [Field R] (i c:ℤ) (x:R) :
  u18 (single i c) x=(c:R)*x^i:=by
 simp only[u18]
 have h:AddMonoidAlgebra.coeffAddEquiv (single i c)=Finsupp.single i c :=
  AddMonoidAlgebra.coeff_single i c
 rw[h,Finsupp.sum_single_index (by simp)]
lemma u50 {R:Type} [Field R] (f g:L1) {x:R} (hx:x≠0) :
  u18 (f*g) x=u18 f x*u18 g x:=by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=>simp[u18]
 | add a b ha hb=>simp only[add_mul,u27,ha,hb]
 | single i c =>
  induction g using AddMonoidAlgebra.induction_linear with
  | zero=>simp[u18]
  | add a b ha hb=>simp only[mul_add,u27,ha,hb]
  | single j d =>
   rw[single_mul_single,u11,u11,u11,zpow_add₀ hx]
   push_cast;ring
lemma u24 {R:Type} [Field R] (f g:L2) (u v:R) :
  u7 (f+g) u v=u7 f u v+u7 g u v:=by
 simp only[u7,map_add]
 exact Finsupp.sum_add_index' (fun _=>by simp[u18]) (fun _ _ _=>by rw[u27];ring)
lemma u14 {R:Type} [Field R] (i:ℤ) (g:L1) (u v:R) :
  u7 (single i g) u v=u18 g v*u^i:=by
 simp only[u7]
 have h:AddMonoidAlgebra.coeffAddEquiv (single i g)=Finsupp.single i g :=
  AddMonoidAlgebra.coeff_single i g
 rw[h,Finsupp.sum_single_index (by simp[u18])]
lemma u21 (k:ℤ):(T k:L2)=single k (single 0 1):=by
 have h1:(1:L1)=single 0 (1:ℤ):=by rw[single_eq_C,map_one]
 change single k (1:L1)=single k (single 0 (1:ℤ))
 rw[h1]
lemma u34 {R:Type} [Field R] (f g:L2) {u v:R} (hu:u≠0) (hv:v≠0) :
  u7 (f*g) u v=u7 f u v*u7 g u v:=by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=>simp[u7]
 | add a b ha hb=>simp only[add_mul,u24,ha,hb]
 | single i r =>
  induction g using AddMonoidAlgebra.induction_linear with
  | zero=>simp[u7]
  | add a b ha hb=>simp only[mul_add,u24,ha,hb]
  | single j s =>
   rw[single_mul_single,u14,u14,u14,u50 r s hv,zpow_add₀ hu]
   ring
lemma u59 {R:Type} [Field R] (f:L2) (n:ℕ) {u v:R} (hu:u≠0) (hv:v≠0) :
  u7 (f^n) u v=(u7 f u v)^n:=by
 induction n with
 | zero =>
  rw[pow_zero,pow_zero]
  have h1:(1:L2)=single 0 (single 0 1):=by rw[single_eq_C,single_eq_C];simp
  rw[h1,u14,u11];simp
 | succ k ih=>rw[pow_succ,pow_succ,u34 _ _ hu hv,ih]
lemma u75 (p:ℕ) [Fact p.Prime] {u v:ZMod p} (hu:u≠0) (hv:v≠0) :
  u7 DL u v=u57 p u v:=by
 have hT1:∀ k:ℤ,u18 (T k:L1) v=v^k:=by
  intro k;rw[show (T k:L1)=single k 1 from rfl,u11];simp
 have h1:u7 (1:L2) u v=1:=by simpa using u59 (1:L2) 0 hu hv
 have h2:u7 (2:L2) u v=2:=by
  rw[show (2:L2)=1+1 by ring,u24,h1];ring
 have h4:u7 (4:L2) u v=4:=by
  rw[show (4:L2)=2*2 by norm_num,u34 _ _ hu hv,h2];ring
 have hTu:∀ k:ℤ,u7 (T k:L2) u v=u^k:=by
  intro k
  rw[u21 k,u14,u11];simp
 have hC:∀ g:L1,u7 (C g) u v=u18 g v:=by
  intro g;rw[← single_eq_C,u14];simp
 have hsub:∀ f g:L2,u7 (f - g) u v=u7 f u v - u7 g u v:=by
  intro f g;have h:=u24 (f - g) g u v;rw[sub_add_cancel] at h;linear_combination -h
 have h1v:u18 (1:L1) v=1:=by
  rw[show (1:L1)=single 0 1 by rw[single_eq_C];simp,u11];simp
 have h2v:u18 (2:L1) v=2:=by
  rw[show (2:L1)=1+1 by ring,u27,h1v];ring
 have hxu:u7 xu_L u v=(1+u)*(1+2*u⁻¹):=by
  simp only[xu_L,u34 _ _ hu hv,u24,h1,h2,hTu,zpow_one,zpow_neg_one]
 have hxv:u7 xv_L u v=(1+u)*2*u⁻¹:=by
  simp only[xv_L,u34 _ _ hu hv,u24,h1,h2,hTu,zpow_one,zpow_neg_one]
 have hyu:u7 yu_L u v=(1+v)*(1+2*v⁻¹):=by
  simp only[yu_L,hC,u50 _ _ hv,u27,hT1,h1v,h2v,zpow_one,zpow_neg_one]
 have hyv:u7 yv_L u v=(1+v)*2*v⁻¹:=by
  simp only[yv_L,hC,u50 _ _ hv,u27,hT1,h1v,h2v,zpow_one,zpow_neg_one]
 simp only[DL,AL,BL,EL,u57,hsub,sq,u34 _ _ hu hv,u24,h1,h4,hxu,hxv,hyu,hyv]
def u4 (f:L2):L2 :=
 (AddMonoidAlgebra.coeffAddEquiv f).sum fun i g =>
  (AddMonoidAlgebra.coeffAddEquiv g).sum fun j c=>single j (single i c)
lemma u20 (f:L2) (a b:ℤ):((u4 f).coeff a).coeff b=(f.coeff b).coeff a:=by
 have hc:∀ h:L2,((h.coeff a).coeff b) =
   ((Finsupp.applyAddHom b).comp (AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp
    ((Finsupp.applyAddHom a).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom))) h:=fun _=>rfl
 have hss:∀ (i j c:ℤ),((single j (single i c):L2).coeff a).coeff b =
   if j=a∧i=b then c else 0:=by
  intro i j c
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases hja:j=a
  ·rw[if_pos hja,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
   by_cases hib:i=b
   ·rw[if_pos hib,if_pos ⟨hja,hib⟩]
   ·rw[if_neg hib,if_neg (fun h=>hib h.2)]
  ·rw[if_neg hja,if_neg (fun h=>hja h.1)];rfl
 rw[hc,u4,map_finsuppSum]
 simp_rw[map_finsuppSum]
 change (AddMonoidAlgebra.coeffAddEquiv f).sum (fun i g =>
  (AddMonoidAlgebra.coeffAddEquiv g).sum fun j c =>
   ((single j (single i c)).coeff a).coeff b)=_
 simp_rw[hss]
 rw[Finsupp.sum_eq_single b]
 ·rw[Finsupp.sum_eq_single a]
  ·simp
  ·intro j _ hja;rw[if_neg (fun h=>hja h.1)]
  ·intro _;simp
 ·intro i _ hib
  rw[Finsupp.sum];apply sum_eq_zero;intro j _
  rw[if_neg (fun h=>hib h.2)]
 ·intro _;simp
lemma u38:u4 0=0:=by
 ext a b;simp[u20]
lemma u12 (f g:L2):u4 (f+g)=u4 f+u4 g:=by
 ext a b;simp[u20,AddMonoidAlgebra.coeff_add]
lemma u73 (f g:L2):u4 (f - g)=u4 f - u4 g:=by
 ext a b;simp[u20,AddMonoidAlgebra.coeff_sub]
lemma u15 (i j c:ℤ):u4 (single i (single j c))=single j (single i c):=by
 have hss:∀ (p q r a b:ℤ),((single p (single q r):L2).coeff a).coeff b =
   if p=a∧q=b then r else 0:=by
  intro p q r a b
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases hpa:p=a
  ·rw[if_pos hpa,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
   by_cases hqb:q=b
   ·rw[if_pos hqb,if_pos ⟨hpa,hqb⟩]
   ·rw[if_neg hqb,if_neg (fun h=>hqb h.2)]
  ·rw[if_neg hpa,if_neg (fun h=>hpa h.1)];rfl
 ext a b
 rw[u20,hss,hss]
 simp only[and_comm]
lemma u22 (f g:L2):u4 (f*g)=u4 f*u4 g:=by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=>simp[u38]
 | add f1 f2 h1 h2=>simp only[add_mul,u12,h1,h2]
 | single i r =>
  induction r using AddMonoidAlgebra.induction_linear with
  | zero=>simp[u38]
  | add r1 r2 h1 h2=>simp only[AddMonoidAlgebra.single_add,add_mul,u12,h1,h2]
  | single j c =>
   induction g using AddMonoidAlgebra.induction_linear with
   | zero=>simp[u38]
   | add g1 g2 h1 h2=>simp only[mul_add,u12,h1,h2]
   | single k s =>
    induction s using AddMonoidAlgebra.induction_linear with
    | zero=>simp[u38]
    | add s1 s2 h1 h2=>simp only[AddMonoidAlgebra.single_add,mul_add,u12,h1,h2]
    | single l d =>
     rw[single_mul_single,single_mul_single,u15,u15,u15,single_mul_single,single_mul_single]
lemma u42 (f:L2):∀ n:ℕ,u4 (f^n)=(u4 f)^n
 | 0=>by
  rw[pow_zero,pow_zero]
  rw[show (1:L2)=single 0 (single 0 1) by rw[single_eq_C,single_eq_C];simp,u15]
 | n+1=>by rw[pow_succ,pow_succ,u22,u42 f n]
lemma u65:u4 DL=DL:=by
 have h1:u4 (1:L2)=1:=u42 DL 0
 have h2:u4 (2:L2)=2:=by rw[show (2:L2)=1+1 by ring,u12,h1]
 have h4:u4 (4:L2)=4:=by rw[show (4:L2)=2*2 by norm_num,u22,h2]
 have hTu:∀ k:ℤ,u4 (T k:L2)=C (T k):=by
  intro k
  rw[u21 k,u15,single_eq_C];rfl
 have hTv:∀ k:ℤ,u4 (C (T k):L2)=T k:=by
  intro k
  have hCTk:(C (T k):L2)=single 0 (single k 1):=by rw[single_eq_C];rfl
  rw[hCTk,u15,← u21 k]
 have hxu:u4 xu_L=yu_L:=by
  simp only[xu_L,yu_L,map_mul,map_add,map_one,map_ofNat,u22,u12,h1,h2,hTu]
 have hxv:u4 xv_L=yv_L:=by
  simp only[xv_L,yv_L,map_mul,map_add,map_one,map_ofNat,u22,u12,h1,h2,hTu]
 have hyu:u4 yu_L=xu_L:=by
  simp only[yu_L,xu_L,map_mul,map_add,map_one,map_ofNat,u22,u12,h1,h2,hTv]
 have hyv:u4 yv_L=xv_L:=by
  simp only[yv_L,xv_L,map_mul,map_add,map_one,map_ofNat,u22,u12,h1,h2,hTv]
 simp only[DL,AL,BL,EL,u73,u22,u12,u42,h1,h4,hxu,hxv,hyu,hyv]
 ring
def u54 (N:ℤ) (f:L1):Prop:=∀ i:ℤ,(i < -N∨N < i)→ f.coeff i=0
def u28 (N:ℤ) (f:L2):Prop :=
 ∀ i:ℤ,((i < -N∨N < i)→ f.coeff i=0)∧u54 N (f.coeff i)
lemma u63 {N1 N2:ℤ} {f g:L1} (hf:u54 N1 f) (hg:u54 N2 g) :
  u54 (N1+N2) (f*g):=by
 intro k hk
 rw[AddMonoidAlgebra.coeff_mul,Finsupp.sum]
 apply sum_eq_zero;intro a ha
 rw[Finsupp.sum];apply sum_eq_zero;intro b hb
 split_ifs with hab
 ·exfalso
  have ha':f.coeff a≠0:=Finsupp.mem_support_iff.mp ha
  have hb':g.coeff b≠0:=Finsupp.mem_support_iff.mp hb
  have h1 : -N1≤ a∧a≤ N1:=by by_contra h;exact ha' (hf a (by omega))
  have h2 : -N2≤ b∧b≤ N2:=by by_contra h;exact hb' (hg b (by omega))
  omega
 ·rfl
lemma u62 {N1 N2:ℤ} {f g:L2} (hf:u28 N1 f) (hg:u28 N2 g) :
  u28 (N1+N2) (f*g):=by
 intro k;constructor
 ·intro hk
  rw[AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  apply sum_eq_zero;intro a ha
  rw[Finsupp.sum];apply sum_eq_zero;intro b hb
  split_ifs with hab
  ·exfalso
   have ha':f.coeff a≠0:=Finsupp.mem_support_iff.mp ha
   have hb':g.coeff b≠0:=Finsupp.mem_support_iff.mp hb
   have h1 : -N1≤ a∧a≤ N1:=by by_contra h;exact ha' ((hf a).1 (by omega))
   have h2 : -N2≤ b∧b≤ N2:=by by_contra h;exact hb' ((hg b).1 (by omega))
   omega
  ·rfl
 ·intro j hj
  rw[AddMonoidAlgebra.coeff_mul]
  have hc:∀ h:L1,h.coeff j=((Finsupp.applyAddHom j).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom) h:=fun _=>rfl
  rw[hc,map_finsuppSum,Finsupp.sum]
  apply sum_eq_zero;intro a _
  rw[map_finsuppSum,Finsupp.sum]
  apply sum_eq_zero;intro b _
  split_ifs
  ·exact u63 (hf a).2 (hg b).2 j hj
  ·simp
lemma u51 {N:ℤ} {f:L2} (hN : 0≤ N) (hf:u28 N f) :
  ∀ n:ℕ,u28 ((n:ℤ)*N) (f^n)
 | 0=>by
  have h1:(1:L2)=single 0 (1:L1):=by rw[single_eq_C,map_one]
  have h1':(1:L1)=single 0 (1:ℤ):=by rw[single_eq_C,map_one]
  intro i;constructor
  ·intro hi
   rw[pow_zero,h1,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg (by omega)]
  ·intro j hj
   rw[pow_zero,h1,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
   split_ifs
   ·rw[h1',AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg (by omega)]
   ·simp
 | n+1=>by
  rw[pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact u62 (u51 hN hf n) hf
lemma u35 {R:Type} [CommRing R] {N:ℤ} (hN : 0≤ N)
  (f:LP R) (hf:∀ i,N < i→ f.coeff i=0) :
  ∀ n:ℕ,((f^n).coeff ((n:ℤ)*N)=(f.coeff N)^n) ∧
   (∀ i,(n:ℤ)*N < i→ (f^n).coeff i=0)
 | 0=>by
  have h1:(1:LP R)=single 0 1:=by rw[single_eq_C,map_one]
  constructor
  ·rw[pow_zero,pow_zero,Nat.cast_zero,zero_mul,h1,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_pos rfl]
  ·intro i hi
   rw[pow_zero,h1,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg (by omega)]
 | n+1=>by
  have ⟨ih1,ih2⟩:=u35 hN f hf n
  have hmul:∀ k,((n:ℤ)+1)*N≤ k →
    ((f^(n+1)).coeff k)=if k=((n:ℤ)+1)*N then (f.coeff N)^(n+1) else 0:=by
   intro k hk
   rw[pow_succ,AddMonoidAlgebra.coeff_mul,Finsupp.sum_eq_single ((n:ℤ)*N)]
   ·rw[Finsupp.sum_eq_single N]
    ·have hiff:(n:ℤ)*N+N=k↔k=((n:ℤ)+1)*N:=by
      have hadd:(n:ℤ)*N+N=((n:ℤ)+1)*N:=by ring
      constructor<;>intro h<;>linarith
     by_cases hkn:k=((n:ℤ)+1)*N
     ·rw[if_pos (hiff.mpr hkn),if_pos hkn,ih1,pow_succ]
     ·rw[if_neg (fun h=>hkn (hiff.mp h)),if_neg hkn]
    ·intro b hb _
     split_ifs with hab
     ·exfalso
      have hadd:(n:ℤ)*N+N=((n:ℤ)+1)*N:=by ring
      exact hb (hf b (by omega))
     ·rfl
    ·intro _;split_ifs<;>simp
   ·intro a ha hane
    rw[Finsupp.sum];apply sum_eq_zero;intro b hb
    split_ifs with hab
    ·exfalso
     have h1:a≤ (n:ℤ)*N:=by
      by_contra h;exact ha (ih2 a (by omega))
     have h2:b≤ N:=by
      by_contra h;exact (Finsupp.mem_support_iff.mp hb) (hf b (by omega))
     have hadd:(n:ℤ)*N+N=((n:ℤ)+1)*N:=by ring
     omega
    ·rfl
   ·intro _;rw[Finsupp.sum];apply sum_eq_zero;intro b _;split_ifs<;>simp
  constructor
  ·have:=hmul (((n:ℤ)+1)*N) (le_refl _)
   push_cast at this ⊢;simpa using this
  ·intro i hi
   have:=hmul i (by push_cast at hi;linarith)
   push_cast at hi;rw[if_neg (by linarith)] at this;exact this
lemma u48 {R:Type} [CommRing R] {N:ℤ} (hN : 0≤ N)
  (f:LP R) (hf:∀ i,i < -N→ f.coeff i=0) :
  ∀ n:ℕ,((f^n).coeff (-((n:ℤ)*N))=(f.coeff (-N))^n) ∧
   (∀ i,i < -((n:ℤ)*N)→ (f^n).coeff i=0)
 | 0=>by
  have h1:(1:LP R)=single 0 1:=by rw[single_eq_C,map_one]
  constructor
  ·rw[pow_zero,pow_zero,Nat.cast_zero,zero_mul,neg_zero,h1,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_pos rfl]
  ·intro i hi
   rw[pow_zero,h1,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg (by omega)]
 | n+1=>by
  have ⟨ih1,ih2⟩:=u48 hN f hf n
  have hmul:∀ k,k≤ -(((n:ℤ)+1)*N) →
    ((f^(n+1)).coeff k)=if k=-(((n:ℤ)+1)*N) then (f.coeff (-N))^(n+1) else 0:=by
   intro k hk
   rw[pow_succ,AddMonoidAlgebra.coeff_mul,Finsupp.sum_eq_single (-((n:ℤ)*N))]
   ·rw[Finsupp.sum_eq_single (-N)]
    ·have hiff : -((n:ℤ)*N)+-N=k↔k=-(((n:ℤ)+1)*N):=by
      have hadd : -((n:ℤ)*N)+-N=-(((n:ℤ)+1)*N):=by ring
      constructor<;>intro h<;>linarith
     by_cases hkn:k=-(((n:ℤ)+1)*N)
     ·rw[if_pos (hiff.mpr hkn),if_pos hkn,ih1,pow_succ]
     ·rw[if_neg (fun h=>hkn (hiff.mp h)),if_neg hkn]
    ·intro b hb _
     split_ifs with hab
     ·exfalso
      have hadd : -((n:ℤ)*N)+-N=-(((n:ℤ)+1)*N):=by ring
      exact hb (hf b (by omega))
     ·rfl
    ·intro _;split_ifs<;>simp
   ·intro a ha hane
    rw[Finsupp.sum];apply sum_eq_zero;intro b hb
    split_ifs with hab
    ·exfalso
     have h1 : -((n:ℤ)*N)≤ a:=by
      by_contra h;exact ha (ih2 a (by omega))
     have h2 : -N≤ b:=by
      by_contra h;exact (Finsupp.mem_support_iff.mp hb) (hf b (by omega))
     have hadd : -((n:ℤ)*N)+-N=-(((n:ℤ)+1)*N):=by ring
     omega
    ·rfl
   ·intro _;rw[Finsupp.sum];apply sum_eq_zero;intro b _;split_ifs<;>simp
  constructor
  ·have:=hmul (-(((n:ℤ)+1)*N)) (le_refl _)
   push_cast at this ⊢;simpa using this
  ·intro i hi
   have:=hmul i (by push_cast at hi;linarith)
   push_cast at hi;rw[if_neg (by linarith)] at this;exact this
lemma u43 :
  u28 2 DL ∧
  DL.coeff 2=((1+T 1)*(1+2*T (-1)))^2 ∧
  DL.coeff (-2)=4*(1+T 1)^2:=by
 have hxu:xu_L=T 1+3+2*T (-1):=by
  simp only[xu_L]
  have hT:(T 1:L2)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
  linear_combination 2*hT
 have hxv:xv_L=2+2*T (-1):=by
  simp only[xv_L]
  have hT:(T 1:L2)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
  linear_combination 2*hT
 let y1:L1:=(1+T 1)*(1+2*T (-1))
 let y2:L1:=(1+T 1)*2*T (-1)
 have hy1:y1=T 1+3+2*T (-1):=by
  simp only[y1]
  have hT:(T 1:L1)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
  linear_combination 2*hT
 have hy2:y2=2+2*T (-1):=by
  simp only[y2]
  have hT:(T 1:L1)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
  linear_combination 2*hT
 have hDL:DL=C (y1^2)*T 2+C (6*y1^2 - 2*y1 - 4*y1*y2)*T 1+C (13*y1^2 - 6*y1+4*y2^2 - 4*y2+1 - 16*y1*y2)+C (12*y1^2 - 4*y1+8*y2^2 - 4*y2 - 20*y1*y2)*T (-1)+C (4*(y1 - y2)^2)*T (-2):=by
  have hyu':yu_L=C y1:=rfl
  have hyv':yv_L=C y2:=rfl
  rw[DL,AL,BL,EL,hxu,hxv,hyu',hyv']
  have hT1:(T 1:L2)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
  have hT2:(T 1:L2)^2=T 2:=by rw[sq,← T_add];norm_num
  have hTm2:(T (-1):L2)^2=T (-2):=by rw[sq,← T_add];norm_num
  simp only[map_add,map_sub,map_mul,map_pow,map_ofNat,map_one]
  generalize (C y1:L2)=Y1
  generalize (C y2:L2)=Y2
  generalize (T 1:L2)=U1 at hT1 hT2 ⊢
  generalize (T (-1):L2)=Um1 at hT1 hTm2 ⊢
  generalize (T 2:L2)=U2 at hT2 ⊢
  generalize (T (-2):L2)=Um2 at hTm2 ⊢
  linear_combination (Y1^2)*hT2+(4*(Y1 - Y2)^2)*hTm2+(4*Y1^2 - 4*Y1*Y2)*hT1
 have hy1my2:y1 - y2=1+T 1:=by rw[hy1,hy2];ring
 have hcoeff:∀ i:ℤ,DL.coeff i =
   (if i=2 then y1^2 else 0)+(if i=1 then 6*y1^2 - 2*y1 - 4*y1*y2 else 0)+(if i=0 then 13*y1^2 - 6*y1+4*y2^2 - 4*y2+1 - 16*y1*y2 else 0)+(if i=-1 then 12*y1^2 - 4*y1+8*y2^2 - 4*y2 - 20*y1*y2 else 0)+(if i=-2 then 4*(1+T 1)^2 else 0):=by
  intro i;rw[hDL,hy1my2]
  have hsc:∀ (a:L1) (k:ℤ),(C a*T k:L2).coeff i=if i=k then a else 0:=by
   intro a k;rw[← single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
   by_cases h:i=k<;>simp[h,eq_comm]
  have hc0:∀ (a:L1),(C a:L2).coeff i=if i=0 then a else 0:=by
   intro a;rw[← single_eq_C,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
   by_cases h:i=0<;>simp[h,eq_comm]
  simp only[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hsc,hc0]
 have houter:∀ i:ℤ,(i < -2∨2 < i)→ DL.coeff i=0:=by
  intro i hi;rw[hcoeff i]
  simp[show i≠2 by omega,show i≠1 by omega,show i≠0 by omega,show i≠-1 by omega,show i≠-2 by omega]
 have hrng2:u28 2 DL:=by
  intro i;refine ⟨houter i,fun j hj=>?_⟩
  rw[← u20,u65,houter j hj];simp
 refine ⟨hrng2,?_,?_⟩
 ·rw[hcoeff 2];simp[y1]
 ·rw[hcoeff (-2)];simp
lemma u39 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m) :
  ((((DL^m).coeff 0).coeff 0:ℤ):ZMod p)=(sumD p m:ZMod p) - 7:=by
 have hp2:(2:ZMod p)≠0:=u3 hm
 have h2pm1:(2:ZMod p)^(p - 1)=1:=ZMod.pow_card_sub_one_eq_one hp2
 have h4m:(4:ZMod p)^m=1:=by
  rw[show (4:ZMod p)=2^2 by norm_num,← pow_mul,show 2*m=p - 1 by omega,h2pm1]
 have ⟨hrng,hedge2,hedgem2⟩:=u43
 have hrng_m:u28 (2*(m:ℤ)) (DL^m):=by
  have:=u51 (by omega:(0:ℤ)≤ 2) hrng m
  rwa [mul_comm] at this
 have hsumD_cast:(sumD p m:ZMod p) =
   ∑ u:ZMod p,∑ v:ZMod p,if u=0∨v=0 then 0 else u7 (DL^m) u v:=by
  simp only[sumD,Int.cast_sum]
  apply sum_congr rfl;intro u _
  apply sum_congr rfl;intro v _
  split_ifs with h
  ·simp
  ·push Not at h
   rw[u60 hm hm1,u59 _ _ h.1 h.2,u75 p h.1 h.2]
 have hsum_eval : ∑ u:ZMod p,∑ v:ZMod p,(if u=0∨v=0 then (0:ZMod p) else u7 (DL^m) u v) =
   (AddMonoidAlgebra.coeffAddEquiv (DL^m)).sum fun i g =>
    (AddMonoidAlgebra.coeffAddEquiv g).sum fun j c =>
     (c:ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(if ((p - 1:ℕ):ℤ)∣j then (-1:ZMod p) else 0):=by
  have hsplit:∀ u v:ZMod p,(if u=0∨v=0 then (0:ZMod p) else u7 (DL^m) u v) =
    (AddMonoidAlgebra.coeffAddEquiv (DL^m)).sum fun i g =>
     (AddMonoidAlgebra.coeffAddEquiv g).sum fun j c =>
      (c:ZMod p)*(if u=0 then 0 else u^i)*(if v=0 then 0 else v^j):=by
   intro u v
   by_cases h:u=0∨v=0
   ·rw[if_pos h];symm
    rw[Finsupp.sum];apply sum_eq_zero;intro i _
    rw[Finsupp.sum];apply sum_eq_zero;intro j _
    rcases h with rfl | rfl<;>simp
   ·rw[if_neg h];push Not at h
    simp only[u7,u18,h.1,h.2,↓reduceIte]
    apply Finsupp.sum_congr;intro i _
    rw[Finsupp.sum_mul]
    apply Finsupp.sum_congr;intro j _;ring
  simp_rw[hsplit]
  simp only[Finsupp.sum]
  conv_lhs=>enter [2,u];rw[sum_comm]
  rw[sum_comm]
  apply sum_congr rfl;intro i _
  conv_lhs=>enter [2,u];rw[sum_comm]
  rw[sum_comm]
  apply sum_congr rfl;intro j _
  calc
   ∑ u:ZMod p,∑ v:ZMod p,((DL^m).coeff i).coeff j*(if u=0 then (0:ZMod p) else u^i)*(if v=0 then (0:ZMod p) else v^j)
    = (((DL^m).coeff i).coeff j:ZMod p)*(∑ u:ZMod p,if u=0 then (0:ZMod p) else u^i)*(∑ v:ZMod p,if v=0 then (0:ZMod p) else v^j):=by
     rw[mul_sum (a:=(((DL^m).coeff i).coeff j:ZMod p)),sum_mul]
     apply sum_congr rfl;intro u _
     rw[mul_sum]
   _=_:=by rw[u45,u45];rfl
 have hS_9:(AddMonoidAlgebra.coeffAddEquiv (DL^m)).sum (fun i g =>
    (AddMonoidAlgebra.coeffAddEquiv g).sum fun j c =>
     (c:ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(if ((p - 1:ℕ):ℤ)∣j then (-1:ZMod p) else 0)) =
   ∑ i∈({-(2*(m:ℤ)),0,2*(m:ℤ)}:Finset ℤ),∑ j∈({-(2*(m:ℤ)),0,2*(m:ℤ)}:Finset ℤ),((((DL^m).coeff i).coeff j:ℤ):ZMod p):=by
  have hpm:((p - 1:ℕ):ℤ)=2*(m:ℤ):=by omega
  have hmult:∀ k:ℤ,-(2*(m:ℤ))≤ k→ k≤ 2*(m:ℤ) →
    (((p - 1:ℕ):ℤ)∣k↔k∈({-(2*(m:ℤ)),0,2*(m:ℤ)}:Finset ℤ)):=by
   intro k hlo hhi
   rw[hpm];simp only[mem_insert,mem_singleton]
   constructor
   ·rintro ⟨q,rfl⟩
    have hm0:(0:ℤ) < m:=by omega
    have hq:q=-1∨q=0∨q=1:=by
     by_contra h
     have:q≤ -2∨2≤ q:=by omega
     rcases this with hle | hge<;>nlinarith
    rcases hq with rfl | rfl | rfl<;>simp
   ·rintro (rfl | rfl | rfl)
    ·exact ⟨-1,by ring⟩
    ·exact ⟨0,by ring⟩
    ·exact ⟨1,by ring⟩
  simp only[Finsupp.sum]
  have hinner:∀ i:ℤ,∑ j∈(AddMonoidAlgebra.coeffAddEquiv ((DL^m).coeff i)).support,((((DL^m).coeff i).coeff j:ℤ):ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(if ((p - 1:ℕ):ℤ)∣j then (-1:ZMod p) else 0) =
    ∑ j∈({-(2*(m:ℤ)),0,2*(m:ℤ)}:Finset ℤ),((((DL^m).coeff i).coeff j:ℤ):ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(-1):=by
   intro i
   have hite:∀ j:ℤ,((((DL^m).coeff i).coeff j:ℤ):ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(if ((p - 1:ℕ):ℤ)∣j then (-1:ZMod p) else 0) =
     if ((p - 1:ℕ):ℤ)∣j then
      ((((DL^m).coeff i).coeff j:ℤ):ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(-1)
     else 0:=by
    intro j;split_ifs<;>ring
   simp_rw[hite]
   rw[← sum_filter]
   symm
   rw[← Finset.sum_subset (s₁:=(AddMonoidAlgebra.coeffAddEquiv ((DL^m).coeff i)).support.filter
      (fun j=>((p - 1:ℕ):ℤ)∣j))]
   ·intro j hj
    rw[mem_filter] at hj
    have hne:((DL^m).coeff i).coeff j≠0:=Finsupp.mem_support_iff.mp hj.1
    have hbd : -(2*(m:ℤ))≤ j∧j≤ 2*(m:ℤ):=by
     by_contra h;exact hne ((hrng_m i).2 j (by omega))
    exact (hmult j hbd.1 hbd.2).mp hj.2
   ·intro j hj hnot
    have h0:((DL^m).coeff i).coeff j=0:=by
     by_contra hne
     apply hnot
     rw[mem_filter]
     refine ⟨Finsupp.mem_support_iff.mpr hne,?_⟩
     have hbd : -(2*(m:ℤ))≤ j∧j≤ 2*(m:ℤ):=by
      by_contra h;exact hne ((hrng_m i).2 j (by omega))
     exact (hmult j hbd.1 hbd.2).mpr hj
    simp[h0]
  have hstep1 : ∑ i∈(AddMonoidAlgebra.coeffAddEquiv (DL^m)).support,∑ j∈(AddMonoidAlgebra.coeffAddEquiv ((AddMonoidAlgebra.coeffAddEquiv (DL^m)) i)).support,((((AddMonoidAlgebra.coeffAddEquiv ((AddMonoidAlgebra.coeffAddEquiv (DL^m)) i)) j:ℤ):ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(if ((p - 1:ℕ):ℤ)∣j then (-1:ZMod p) else 0)) =
    ∑ i∈(AddMonoidAlgebra.coeffAddEquiv (DL^m)).support,∑ j∈({-(2*(m:ℤ)),0,2*(m:ℤ)}:Finset ℤ),((((DL^m).coeff i).coeff j:ℤ):ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(-1) :=
   sum_congr rfl fun i _=>hinner i
  rw[hstep1]
  have houter_ite:∀ i:ℤ,(∑ j∈({-(2*(m:ℤ)),0,2*(m:ℤ)}:Finset ℤ),((((DL^m).coeff i).coeff j:ℤ):ZMod p)*(if ((p - 1:ℕ):ℤ)∣i then (-1:ZMod p) else 0)*(-1)) =
    if ((p - 1:ℕ):ℤ)∣i then
     ∑ j∈({-(2*(m:ℤ)),0,2*(m:ℤ)}:Finset ℤ),((((DL^m).coeff i).coeff j:ℤ):ZMod p)
    else 0:=by
   intro i
   split_ifs with hi
   ·apply sum_congr rfl;intro j _;ring
   ·apply sum_eq_zero;intro j _;ring
  simp_rw[houter_ite]
  rw[← sum_filter (p:=fun i=>((p - 1:ℕ):ℤ)∣i)]
  symm
  rw[← Finset.sum_subset (s₁:=(AddMonoidAlgebra.coeffAddEquiv (DL^m)).support.filter
     (fun i=>((p - 1:ℕ):ℤ)∣i))]
  ·intro i hi
   rw[mem_filter] at hi
   have hne:(DL^m).coeff i≠0:=Finsupp.mem_support_iff.mp hi.1
   have hbd : -(2*(m:ℤ))≤ i∧i≤ 2*(m:ℤ):=by
    by_contra h;exact hne ((hrng_m i).1 (by omega))
   exact (hmult i hbd.1 hbd.2).mp hi.2
  ·intro i hi hnot
   have h0:(DL^m).coeff i=0:=by
    by_contra hne
    apply hnot
    rw[mem_filter]
    refine ⟨Finsupp.mem_support_iff.mpr hne,?_⟩
    have hbd : -(2*(m:ℤ))≤ i∧i≤ 2*(m:ℤ):=by
     by_contra h;exact hne ((hrng_m i).1 (by omega))
    exact (hmult i hbd.1 hbd.2).mpr hi
   apply sum_eq_zero;intro j _;simp[h0]
 have htop:(DL^m).coeff (2*(m:ℤ))=(((1+T 1)*(1+2*T (-1)))^2)^m:=by
  have:=(u35 (by omega:(0:ℤ)≤ 2) DL (fun i hi=>(hrng i).1 (Or.inr hi)) m).1
  rw[mul_comm,hedge2] at this;exact this
 have hbot:(DL^m).coeff (-(2*(m:ℤ)))=(4*(1+T 1)^2)^m:=by
  have:=(u48 (by omega:(0:ℤ)≤ 2) DL (fun i hi=>(hrng i).1 (Or.inl hi)) m).1
  rw[mul_comm,hedgem2] at this;exact this
 have hsym:∀ a b:ℤ,(((DL^m).coeff a).coeff b)=(((DL^m).coeff b).coeff a):=by
  intro a b;rw[← u20,u42,u65]
 have htop_eq:(((1+T 1)*(1+2*T (-1)):L1)^2)^m =
   (1+T 1)^(2*m)*(1+2*T (-1))^(2*m):=by
  rw[← pow_mul,mul_pow]
 have h1pT_coeff:∀ (n:ℕ) (k:ℤ),((1+T 1:L1)^n).coeff k =
   if 0≤ k then (n.choose k.toNat:ℤ) else 0:=by
  intro n k
  let q:Pl ℤ:=(1+Polynomial.X)^n
  have hq:(Polynomial.toLaurent q:L1)=(1+T 1)^n:=by simp[q]
  rw[← hq,coeff_toLaurent]
  by_cases hk : 0≤ k
  ·rw[if_pos hk]
   have hk':k=(k.toNat:ℤ):=(Int.toNat_of_nonneg hk).symm
   rw[hk']
   change (Finsupp.mapDomain (Nat.castEmbedding:ℕ ↪ ℤ) q.toFinsupp.coeff) (Nat.castEmbedding k.toNat)=_
   rw[Finsupp.mapDomain_apply Nat.castEmbedding.injective]
   exact Polynomial.coeff_one_add_X_pow ℤ n k.toNat
  ·rw[if_neg hk]
   change (Finsupp.mapDomain (Nat.castEmbedding:ℕ ↪ ℤ) q.toFinsupp.coeff) k=0
   rw[Finsupp.mapDomain_notin_range]
   intro ⟨r,hr⟩;change (r:ℤ)=k at hr;omega
 have hcoeff_C_mul:∀ (c:ℤ) (g:L1) (k:ℤ),(C c*g).coeff k=c*g.coeff k:=by
  intro c g k
  rw[← single_eq_C,AddMonoidAlgebra.coeff_mul,Finsupp.sum_eq_single 0]
  ·rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_pos rfl,Finsupp.sum_eq_single k]
   ·simp
   ·intro b _ hbk;rw[if_neg (by omega)]
   ·intro _;simp
  ·intro a ha ha0
   exfalso;apply ha;rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg ha0.symm]
  ·intro _;rw[Finsupp.sum];apply sum_eq_zero;intro b _;split_ifs<;>simp
 have hbot_2m:((((DL^m).coeff (-(2*(m:ℤ)))).coeff (2*(m:ℤ)):ℤ):ZMod p)=1:=by
  rw[hbot,mul_pow,← pow_mul,show (4:L1)^m=C ((4:ℤ)^m) by simp,hcoeff_C_mul,h1pT_coeff,if_pos (by omega:(0:ℤ)≤ 2*(m:ℤ)),show (2*(m:ℤ)).toNat=2*m by omega,Nat.choose_self]
  push_cast;simpa using h4m
 have hbot_0:((((DL^m).coeff (-(2*(m:ℤ)))).coeff 0:ℤ):ZMod p)=1:=by
  rw[hbot,mul_pow,← pow_mul,show (4:L1)^m=C ((4:ℤ)^m) by simp,hcoeff_C_mul,h1pT_coeff,if_pos (le_refl 0),show (0:ℤ).toNat=0 by rfl,Nat.choose_zero_right]
  push_cast;simpa using h4m
 have hbot_m2m:((((DL^m).coeff (-(2*(m:ℤ)))).coeff (-(2*(m:ℤ))):ℤ):ZMod p)=0:=by
  rw[hbot,mul_pow,← pow_mul,show (4:L1)^m=C ((4:ℤ)^m) by simp,hcoeff_C_mul,h1pT_coeff,if_neg (by omega : ¬ (0≤ -(2*(m:ℤ))))]
  simp
 have htop_2m:((((DL^m).coeff (2*(m:ℤ))).coeff (2*(m:ℤ)):ℤ):ZMod p)=1:=by
  rw[htop]
  have h1:(((1+T 1)*(1+2*T (-1)):L1)^2).coeff 2=1 ∧
    ∀ i,2 < i→ (((1+T 1)*(1+2*T (-1)):L1)^2).coeff i=0:=by
   have hexp:((1+T 1)*(1+2*T (-1)):L1)^2 =
     T 2+6*T 1+13+12*T (-1)+4*T (-2):=by
    have hT1:(T 1:L1)*T (-1)=1:=by rw[← T_add];norm_num [T_zero]
    have hT2:(T 1:L1)^2=T 2:=by rw[sq,← T_add];norm_num
    have hTm2:(T (-1):L1)^2=T (-2):=by rw[sq,← T_add];norm_num
    have hlin:(1+T 1:L1)*(1+2*T (-1))=T 1+3+2*T (-1):=by
     linear_combination 2*hT1
    rw[hlin]
    linear_combination hT2+4*hTm2+4*hT1
   have hform:((1+T 1)*(1+2*T (-1)):L1)^2 =
     single 2 1+single 1 6+single 0 13+single (-1) 12+single (-2) 4:=by
    rw[hexp]
    simp only[single_eq_C_mul_T,single_eq_C,map_one,map_ofNat,one_mul,T_zero,mul_one]
   rw[hform]
   constructor
   ·simp only[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply];norm_num
   ·intro i hi
    simp only[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg (show (2:ℤ)≠i by omega),if_neg (show (1:ℤ)≠i by omega),if_neg (show (0:ℤ)≠i by omega),if_neg (show (-1:ℤ)≠i by omega),if_neg (show (-2:ℤ)≠i by omega)]
    ring
  have hpow:=(u35 (by omega:(0:ℤ)≤ 2) _ h1.2 m).1
  rw[mul_comm (m:ℤ) 2,h1.1,one_pow] at hpow
  rw[hpow];simp
 have htop_0:((((DL^m).coeff (2*(m:ℤ))).coeff 0:ℤ):ZMod p)=1:=by
  rw[htop,htop_eq]
  have hexpand:(((1+T 1:L1)^(2*m)*(1+2*T (-1))^(2*m)).coeff 0) =
    ∑ k∈range (2*m+1),((2*m).choose k:ℤ)^2*2^k:=by
   rw[show (1+2*T (-1):L1)=2*T (-1)+1 by ring,add_pow (2*T (-1):L1) 1 (2*m),mul_sum]
   let c0:L1 →+ ℤ:=(Finsupp.applyAddHom (0:ℤ)).comp
    (AddMonoidAlgebra.coeffAddEquiv:L1 ≃+ (ℤ →₀ ℤ)).toAddMonoidHom
   change c0 _=_
   rw[map_sum]
   apply sum_congr rfl;intro k _
   simp only[mul_pow,T_pow,mul_neg_one,one_pow,mul_one]
   have hterm:(1+T 1:L1)^(2*m)*(2^k*T (-(k:ℤ))*((2*m).choose k:L1)) =
     (1+T 1:L1)^(2*m)*single (-(k:ℤ)) (2^k*((2*m).choose k:ℤ)):=by
    rw[single_eq_C_mul_T]
    simp only[map_mul,map_pow,map_ofNat,map_natCast];ring
   rw[hterm]
   change (((1+T 1:L1)^(2*m)*single (-(k:ℤ)) (2^k*((2*m).choose k:ℤ))).coeff 0)=_
   rw[AddMonoidAlgebra.coeff_mul_single_apply,zero_add,neg_neg,h1pT_coeff,if_pos (Nat.cast_nonneg k),Int.toNat_natCast]
   ring
  rw[hexpand,Int.cast_sum]
  have hch:∀ k∈range (2*m+1),((2*m).choose k:ZMod p)^2=1:=by
   intro k hk
   rw[mem_range] at hk
   have h1:(((p - 1).choose k:ℕ):ZMod p)=(-1:ZMod p)^k:=by
    have hlt:k < p:=by omega
    induction k with
    | zero=>simp
    | succ r ih =>
     have hstep:=Nat.choose_succ_right_eq (p - 1) r
     have hZ:(((p - 1).choose (r+1):ZMod p)*((r+1:ℕ):ZMod p)) =
       (((p - 1).choose r:ZMod p)*(((p - 1 - r:ℕ):ZMod p))):=by
      have:=congrArg (fun x:ℕ=>(x:ZMod p)) hstep
      simpa [Nat.cast_mul,mul_comm] using this
     have hsub:((p - 1 - r:ℕ):ZMod p)=-((r+1:ℕ):ZMod p):=by
      rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega : 1≤ p),ZMod.natCast_self]
      push_cast;ring
     have hr1:((r+1:ℕ):ZMod p)≠0:=by
      intro h0
      have hdvd:=(ZMod.natCast_eq_zero_iff (r+1) p).mp h0
      have:=Nat.le_of_dvd (by omega) hdvd;omega
     rw[hsub,ih (by omega) (by omega)] at hZ
     have h0:(((p - 1).choose (r+1):ZMod p) - (-1:ZMod p)^(r+1))*((r+1:ℕ):ZMod p)=0:=by
      rw[pow_succ];linear_combination hZ
     exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hr1)
   rw[show 2*m=p - 1 by omega,h1,← pow_mul,mul_comm,pow_mul]
   norm_num
  have hgeom : ∑ k∈range (2*m+1),(((2*m).choose k:ZMod p)^2*(2:ZMod p)^k) =
    ∑ k∈range p,(2:ZMod p)^k:=by
   rw[hm]
   apply sum_congr rfl;intro k hk
   rw[← hm] at hk
   rw[hch k hk,one_mul]
  push_cast
  rw[hgeom]
  have hmul:=geom_sum_mul (2:ZMod p) p
  rw[show (2:ZMod p) - 1=1 by norm_num,mul_one,ZMod.pow_card,show (2:ZMod p) - 1=1 by norm_num] at hmul
  exact hmul
 have hne1 : -(2*(m:ℤ))≠0:=by omega
 have hne2 : -(2*(m:ℤ))≠2*(m:ℤ):=by omega
 have hne3:(0:ℤ)≠2*(m:ℤ):=by omega
 rw[hsumD_cast,hsum_eval,hS_9]
 simp only[sum_insert (show -(2*(m:ℤ)) ∉ ({0,2*(m:ℤ)}:Finset ℤ) by simp[hne1,hne2]),sum_insert (show (0:ℤ) ∉ ({2*(m:ℤ)}:Finset ℤ) by simp[hne3]),Finset.sum_singleton]
 have h2m_m2m:((((DL^m).coeff (2*(m:ℤ))).coeff (-(2*(m:ℤ))):ℤ):ZMod p)=1:=by
  rw[hsym,hbot_2m]
 have h0_m2m:((((DL^m).coeff 0).coeff (-(2*(m:ℤ))):ℤ):ZMod p)=1:=by
  rw[hsym,hbot_0]
 have h0_2m:((((DL^m).coeff 0).coeff (2*(m:ℤ)):ℤ):ZMod p)=1:=by
  rw[hsym,htop_0]
 rw[hbot_m2m,hbot_0,hbot_2m,h0_m2m,h0_2m,h2m_m2m,htop_0,htop_2m]
 ring
def u26 (p m:ℕ) [NeZero p]:ℤ :=
 ∑ t:ZMod p,∑ z:ZMod p,if t=0∨z=0 then 0 else
   chi p m ((t - 2*z - 1)^2 - 4*t)*chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)
lemma u40 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) (hp5 : 5 < p) :
  sumD p m=u26 p m+1:=by
 have hm1 : 1≤ m:=by omega
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h1ne2:(-1:ZMod p)≠-2:=by
  intro h;exact one_ne_zero (by linear_combination h:(1:ZMod p)=0)
 have h0ne1:(0:ZMod p)≠-1:=by
  intro h;exact one_ne_zero (by linear_combination h:(1:ZMod p)=0)
 have h0ne2:(0:ZMod p)≠-2:=by
  intro h;exact h2ne (by linear_combination h)
 let S:=univ.filter fun q:ZMod p × ZMod p × ZMod p =>
  q.1≠0∧q.2.1≠0∧q.2.2≠0 ∧
  (1+q.1)*(1+2*(1+q.2.2)*q.1⁻¹)*((1+q.2.1)*(1+2*(1+q.2.2⁻¹)*q.2.1⁻¹))=1
 have hA:(S.card:ℤ)=(p:ℤ)^2 - 7*(p:ℤ)+11+sumD p m:=by
  have hfib:S.card=∑ u:ZMod p,∑ v:ZMod p,(univ.filter fun z:ZMod p =>
     u≠0∧v≠0∧z≠0 ∧
     (1+u)*(1+2*(1+z)*u⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1).card:=by
   have h1:S=(univ ×ˢ univ).biUnion fun uv:ZMod p × ZMod p =>
     (univ.filter fun z:ZMod p =>
      uv.1≠0∧uv.2≠0∧z≠0 ∧
      (1+uv.1)*(1+2*(1+z)*uv.1⁻¹)*((1+uv.2)*(1+2*(1+z⁻¹)*uv.2⁻¹))=1).image fun z=>(uv.1,uv.2,z):=by
    ext ⟨u,v,z⟩;simp[S]
   rw[h1,Finset.card_biUnion,Finset.sum_product]
   ·apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _
    rw[Finset.card_image_of_injective]
    intro z1 z2 h;simpa using h
   ·intro ⟨u1,v1⟩ _ ⟨u2,v2⟩ _ hne
    dsimp only[Function.onFun]
    rw[Finset.disjoint_left];intro ⟨a,b,c⟩ h1 h2
    simp only[mem_image,mem_filter,mem_univ,true_and] at h1 h2
    obtain ⟨_,_,h1'⟩:=h1;obtain ⟨_,_,h2'⟩:=h2
    exact hne (by cases h1';cases h2';rfl)
  have hpt:∀ u v:ZMod p,((univ.filter fun z:ZMod p =>
     u≠0∧v≠0∧z≠0 ∧
     (1+u)*(1+2*(1+z)*u⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1).card:ℤ) -
    (if u=0∨v=0 then 0 else chi p m (u57 p u v)) =
    if u=0∨v=0 then 0
    else if u=-1∨v=-1 then -1
    else if u=-2∧v=-2 then (p:ℤ) - 1
    else if u=-2∨v=-2 then 0
    else 1:=by
   intro u v
   by_cases huv0:u=0∨v=0
   ·rw[if_pos huv0,if_pos huv0]
    have hemp:(univ.filter fun z:ZMod p =>
      u≠0∧v≠0∧z≠0 ∧
      (1+u)*(1+2*(1+z)*u⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1)=∅:=by
     ext z;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false]
     rintro ⟨hu,hv,_⟩;rcases huv0 with rfl | rfl<;>contradiction
    rw[hemp];simp
   ·rw[if_neg huv0,if_neg huv0]
    push Not at huv0
    obtain ⟨hu0,hv0⟩:=huv0
    let xu:=(1+u)*(1+2*u⁻¹)
    let xv:=(1+u)*2*u⁻¹
    let yu:=(1+v)*(1+2*v⁻¹)
    let yv:=(1+v)*2*v⁻¹
    let A:=xu*yu+xv*yv - 1
    let B:=xv*yu
    let E:=xu*yv
    have heq_z:∀ z:ZMod p,z≠0 →
      ((1+u)*(1+2*(1+z)*u⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1 ↔
       B*z^2+A*z+E=0):=by
     intro z hz
     have h1:(1+u)*(1+2*(1+z)*u⁻¹)=xu+xv*z:=by dsimp[xu,xv];ring
     have h2:(1+v)*(1+2*(1+z⁻¹)*v⁻¹)=yu+yv*z⁻¹:=by dsimp[yu,yv];ring
     rw[h1,h2]
     have hzi:z*z⁻¹=1:=mul_inv_cancel₀ hz
     constructor
     ·intro h
      have hmul:=congrArg (·*z) h
      dsimp[A,B,E]
      linear_combination hmul - (xu*yv+xv*yv*z)*hzi
     ·intro h
      apply mul_right_cancel₀ hz
      dsimp[A,B,E] at h
      linear_combination h+(xu*yv+xv*yv*z)*hzi
    by_cases hm1v:u=-1∨v=-1
    ·rw[if_pos hm1v]
     have h0:(univ.filter fun z:ZMod p =>
       u≠0∧v≠0∧z≠0 ∧
       (1+u)*(1+2*(1+z)*u⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1)=∅:=by
      ext z;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨_,_,_,heq⟩
      rcases hm1v with rfl | rfl<;>(simp at heq)
     have hD1:u57 p u v=1:=by
      rcases hm1v with rfl | rfl<;>simp[u57]
     rw[h0,hD1,u33];simp
    ·rw[if_neg hm1v];push Not at hm1v
     obtain ⟨hu1,hv1⟩:=hm1v
     have h1u : 1+u≠0:=fun h=>hu1 (by linear_combination h)
     have h1v : 1+v≠0:=fun h=>hv1 (by linear_combination h)
     have hxv_ne:xv≠0:=mul_ne_zero (mul_ne_zero h1u h2ne) (inv_ne_zero hu0)
     have hyv_ne:yv≠0:=mul_ne_zero (mul_ne_zero h1v h2ne) (inv_ne_zero hv0)
     have hxu_eq:xu=0↔u=-2:=by
      dsimp[xu]
      rw[mul_eq_zero,or_iff_right h1u]
      constructor
      ·intro h;have:=congrArg (·*u) h;rw[zero_mul] at this
       have hui:u⁻¹*u=1:=inv_mul_cancel₀ hu0
       linear_combination this - 2*hui
      ·intro h;subst h
       have hinv:(-2:ZMod p)⁻¹*(-2)=1:=inv_mul_cancel₀ (neg_ne_zero.mpr h2ne)
       linear_combination -hinv
     have hyu_eq:yu=0↔v=-2:=by
      dsimp[yu]
      rw[mul_eq_zero,or_iff_right h1v]
      constructor
      ·intro h;have:=congrArg (·*v) h;rw[zero_mul] at this
       have hvi:v⁻¹*v=1:=inv_mul_cancel₀ hv0
       linear_combination this - 2*hvi
      ·intro h;subst h
       have hinv:(-2:ZMod p)⁻¹*(-2)=1:=inv_mul_cancel₀ (neg_ne_zero.mpr h2ne)
       linear_combination -hinv
     by_cases hm22:u=-2∧v=-2
     ·rw[if_pos hm22]
      obtain ⟨rfl,rfl⟩:=hm22
      have hxu0:xu=0:=hxu_eq.mpr rfl
      have hyu0:yu=0:=hyu_eq.mpr rfl
      have hxv1:xv=1:=by
       dsimp[xv];rw[inv_neg];have:=mul_inv_cancel₀ h2ne
       linear_combination this
      have hyv1:yv=1:=hxv1
      have hD0:u57 p (-2) (-2)=0:=by
       change A^2 - 4*B*E=0
       simp[A,B,E,hxu0,hyu0,hxv1,hyv1]
      have hfilt:(univ.filter fun z:ZMod p =>
        (-2:ZMod p)≠0∧(-2:ZMod p)≠0∧z≠0 ∧
        (1+(-2:ZMod p))*(1+2*(1+z)*(-2:ZMod p)⁻¹)*((1+(-2:ZMod p))*(1+2*(1+z⁻¹)*(-2:ZMod p)⁻¹))=1) =
        univ.erase 0:=by
       ext z;simp only[mem_filter,mem_univ,true_and,mem_erase,and_true]
       constructor
       ·rintro ⟨_,_,hz,_⟩;exact hz
       ·intro hz
        refine ⟨hu0,hv0,hz,(heq_z z hz).mpr ?_⟩
        simp[A,B,E,hxu0,hyu0,hxv1,hyv1]
      rw[hfilt,Finset.card_erase_of_mem (mem_univ 0),Finset.card_univ,ZMod.card,hD0,u8,sub_zero,Nat.cast_sub (Fact.out:p.Prime).one_le,Nat.cast_one]
     ·rw[if_neg hm22]
      by_cases hm2:u=-2∨v=-2
      ·rw[if_pos hm2]
       rcases hm2 with rfl | rfl
       ·have hv2:v≠-2:=fun h=>hm22 ⟨rfl,h⟩
        have hxu0:xu=0:=hxu_eq.mpr rfl
        have hyu_ne:yu≠0:=fun h=>hv2 (hyu_eq.mp h)
        have hxv1:xv=1:=by
         dsimp[xv];rw[inv_neg];have:=mul_inv_cancel₀ h2ne;linear_combination this
        have hA_ne:A≠0:=by
         dsimp[A];rw[hxu0,zero_mul,zero_add,hxv1,one_mul]
         intro h;apply hv2
         have hmul:=congrArg (·*v) h;rw[zero_mul] at hmul
         have hvi:v⁻¹*v=1:=inv_mul_cancel₀ hv0
         dsimp[yv] at hmul
         linear_combination hmul - 2*(1+v)*hvi
        have hB_ne:B≠0:=mul_ne_zero hxv_ne hyu_ne
        have hE0:E=0:=by simp[E,hxu0]
        have hDsq:u57 p (-2) v=A^2:=by change A^2 - 4*B*E=A^2;rw[hE0];ring
        have hfilt:(univ.filter fun z:ZMod p =>
          (-2:ZMod p)≠0∧v≠0∧z≠0 ∧
          (1+(-2:ZMod p))*(1+2*(1+z)*(-2:ZMod p)⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1)={-A*B⁻¹}:=by
         ext z;simp only[mem_filter,mem_univ,true_and,mem_singleton]
         constructor
         ·rintro ⟨_,_,hz,heq⟩
          have hq:=(heq_z z hz).mp heq
          rw[hE0,add_zero] at hq
          have hlin:B*z+A=0:=(mul_eq_zero.mp (by linear_combination hq:z*(B*z+A)=0)).resolve_left hz
          have hBi:B⁻¹*B=1:=inv_mul_cancel₀ hB_ne
          linear_combination B⁻¹*hlin - z*hBi
         ·rintro rfl
          have hz : -A*B⁻¹≠0:=mul_ne_zero (neg_ne_zero.mpr hA_ne) (inv_ne_zero hB_ne)
          refine ⟨hu0,hv0,hz,(heq_z _ hz).mpr ?_⟩
          rw[hE0,add_zero]
          have hBi:B*B⁻¹=1:=mul_inv_cancel₀ hB_ne
          linear_combination (-A*B⁻¹)*(-A)*hBi
        rw[hfilt,card_singleton,hDsq,u30 hm hA_ne];norm_num
       ·have hu2:u≠-2:=fun h=>hm22 ⟨h,rfl⟩
        have hyu0:yu=0:=hyu_eq.mpr rfl
        have hxu_ne:xu≠0:=fun h=>hu2 (hxu_eq.mp h)
        have hyv1:yv=1:=by
         dsimp[yv];rw[inv_neg];have:=mul_inv_cancel₀ h2ne;linear_combination this
        have hA_ne:A≠0:=by
         dsimp[A];rw[hyu0,mul_zero,zero_add,hyv1,mul_one]
         intro h;apply hu2
         have hmul:=congrArg (·*u) h;rw[zero_mul] at hmul
         have hui:u⁻¹*u=1:=inv_mul_cancel₀ hu0
         dsimp[xv] at hmul
         linear_combination hmul - 2*(1+u)*hui
        have hB0:B=0:=by simp[B,hyu0]
        have hE_ne:E≠0:=mul_ne_zero hxu_ne hyv_ne
        have hDsq:u57 p u (-2)=A^2:=by change A^2 - 4*B*E=A^2;rw[hB0];ring
        have hfilt:(univ.filter fun z:ZMod p =>
          u≠0∧(-2:ZMod p)≠0∧z≠0 ∧
          (1+u)*(1+2*(1+z)*u⁻¹)*((1+(-2:ZMod p))*(1+2*(1+z⁻¹)*(-2:ZMod p)⁻¹))=1)={-E*A⁻¹}:=by
         ext z;simp only[mem_filter,mem_univ,true_and,mem_singleton]
         constructor
         ·rintro ⟨_,_,hz,heq⟩
          have hq:=(heq_z z hz).mp heq
          rw[hB0,zero_mul,zero_add] at hq
          have hAi:A⁻¹*A=1:=inv_mul_cancel₀ hA_ne
          linear_combination A⁻¹*hq - z*hAi
         ·rintro rfl
          have hz : -E*A⁻¹≠0:=mul_ne_zero (neg_ne_zero.mpr hE_ne) (inv_ne_zero hA_ne)
          refine ⟨hu0,hv0,hz,(heq_z _ hz).mpr ?_⟩
          rw[hB0,zero_mul,zero_add]
          have hAi:A*A⁻¹=1:=mul_inv_cancel₀ hA_ne
          linear_combination (-E)*hAi
        rw[hfilt,card_singleton,hDsq,u30 hm hA_ne];norm_num
      ·rw[if_neg hm2];push Not at hm2
       have hB_ne:B≠0:=mul_ne_zero hxv_ne (fun h=>hm2.2 (hyu_eq.mp h))
       have hE_ne:E≠0:=mul_ne_zero (fun h=>hm2.1 (hxu_eq.mp h)) hyv_ne
       have hfilt:(univ.filter fun z:ZMod p =>
         u≠0∧v≠0∧z≠0 ∧
         (1+u)*(1+2*(1+z)*u⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1) =
         univ.filter fun z:ZMod p=>B*z^2+A*z+E=0:=by
        ext z;simp only[mem_filter,mem_univ,true_and]
        constructor
        ·rintro ⟨_,_,hz,heq⟩;exact (heq_z z hz).mp heq
        ·intro hq
         have hz:z≠0:=by intro h0;subst h0;simp at hq;exact hE_ne hq
         exact ⟨hu0,hv0,hz,(heq_z z hz).mpr hq⟩
       rw[hfilt,u13 hm hm1 B A E hB_ne]
       change (1+chi p m (u57 p u v)) - chi p m (u57 p u v)=1
       ring
  rw[hfib,Nat.cast_sum]
  simp_rw[Nat.cast_sum]
  have hdiff:(∑ u:ZMod p,∑ v:ZMod p,((univ.filter fun z:ZMod p =>
      u≠0∧v≠0∧z≠0 ∧
      (1+u)*(1+2*(1+z)*u⁻¹)*((1+v)*(1+2*(1+z⁻¹)*v⁻¹))=1).card:ℤ)) - sumD p m =
    ∑ u:ZMod p,∑ v:ZMod p,if u=0∨v=0 then (0:ℤ)
     else if u=-1∨v=-1 then -1
     else if u=-2∧v=-2 then (p:ℤ) - 1
     else if u=-2∨v=-2 then 0
     else 1:=by
   rw[sumD,← sum_sub_distrib]
   apply sum_congr rfl;intro u _
   rw[← sum_sub_distrib]
   apply sum_congr rfl;intro v _
   exact hpt u v
  have hcnt:(∑ u:ZMod p,∑ v:ZMod p,if u=0∨v=0 then (0:ℤ)
     else if u=-1∨v=-1 then -1
     else if u=-2∧v=-2 then (p:ℤ) - 1
     else if u=-2∨v=-2 then 0
     else 1)=(p:ℤ)^2 - 7*(p:ℤ)+11:=by
   have hinner:∀ u:ZMod p,(∑ v:ZMod p,if u=0∨v=0 then (0:ℤ)
      else if u=-1∨v=-1 then -1
      else if u=-2∧v=-2 then (p:ℤ) - 1
      else if u=-2∨v=-2 then 0
      else 1) =
     if u=0 then 0
     else if u=-1 then -((p:ℤ) - 1)
     else if u=-2 then (p:ℤ) - 2
     else (p:ℤ) - 4:=by
    intro u
    have hsum_c:∀ (c:ℤ),∑ _v:ZMod p,c=(p:ℤ)*c:=by
     intro c;simp[ZMod.card]
    by_cases hu0:u=0
    ·subst hu0;simp
    ·rw[if_neg hu0]
     by_cases hu1:u=-1
     ·subst hu1;conv_rhs=>rw[if_pos rfl]
      have h1:∀ v:ZMod p,(if (-1:ZMod p)=0∨v=0 then (0:ℤ)
        else if (-1:ZMod p)=-1∨v=-1 then -1
        else if (-1:ZMod p)=-2∧v=-2 then (p:ℤ) - 1
        else if (-1:ZMod p)=-2∨v=-2 then 0
        else 1)=-1+(if v=0 then 1 else 0):=by
       intro v;by_cases hv:v=0<;>simp[hv,h0ne1.symm]
      rw[sum_congr rfl fun v _=>h1 v]
      simp_rw[sum_add_distrib,hsum_c,sum_ite_eq',mem_univ,if_true];ring
     ·rw[if_neg hu1]
      by_cases hu2:u=-2
      ·subst hu2;conv_rhs=>rw[if_pos rfl]
       have h2:∀ v:ZMod p,(if (-2:ZMod p)=0∨v=0 then (0:ℤ)
         else if (-2:ZMod p)=-1∨v=-1 then -1
         else if (-2:ZMod p)=-2∧v=-2 then (p:ℤ) - 1
         else if (-2:ZMod p)=-2∨v=-2 then 0
         else 1)=(if v=-1 then -1 else 0)+(if v=-2 then (p:ℤ) - 1 else 0):=by
        intro v
        by_cases hv0:v=0
        ·subst hv0;simp[h0ne1,h0ne2]
        by_cases hv1:v=-1
        ·subst hv1;simp[h0ne1.symm,h0ne2.symm,h1ne2]
        by_cases hv2:v=-2
        ·subst hv2;simp[h0ne2.symm,h1ne2.symm]
        simp[hv0,hv1,hv2,h0ne2.symm,h1ne2.symm]
       rw[sum_congr rfl fun v _=>h2 v]
       simp_rw[sum_add_distrib,sum_ite_eq',mem_univ,if_true];ring
      ·rw[if_neg hu2]
       have h3:∀ v:ZMod p,(if u=0∨v=0 then (0:ℤ)
         else if u=-1∨v=-1 then -1
         else if u=-2∧v=-2 then (p:ℤ) - 1
         else if u=-2∨v=-2 then 0
         else 1)=1+(if v=0 then -1 else 0)+(if v=-1 then -2 else 0)+(if v=-2 then -1 else 0):=by
        intro v
        by_cases hv0:v=0
        ·subst hv0;simp[h0ne1,h0ne2]
        by_cases hv1:v=-1
        ·subst hv1;simp[hu0,hu1,h0ne1.symm,h1ne2]
        by_cases hv2:v=-2
        ·subst hv2;simp[hu0,hu1,hu2,h0ne2.symm,h1ne2.symm]
        simp[hu0,hu1,hu2,hv0,hv1,hv2]
       simp_rw[h3,sum_add_distrib,hsum_c,sum_ite_eq',mem_univ,if_true];ring
   simp_rw[hinner]
   have houter:∀ u:ZMod p,(if u=0 then (0:ℤ)
     else if u=-1 then -((p:ℤ) - 1)
     else if u=-2 then (p:ℤ) - 2
     else (p:ℤ) - 4) =
     ((p:ℤ) - 4)+(if u=0 then -((p:ℤ) - 4) else 0)+(if u=-1 then -(2*(p:ℤ) - 5) else 0)+(if u=-2 then 2 else 0):=by
    intro u
    by_cases hu0:u=0
    ·subst hu0;simp[h0ne1,h0ne2]
    by_cases hu1:u=-1
    ·subst hu1;simp[h0ne1.symm,h1ne2];ring
    by_cases hu2:u=-2
    ·subst hu2;simp[h0ne2.symm,h1ne2.symm];ring
    simp[hu0,hu1,hu2]
   simp_rw[houter,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
   ring
  linarith
 have hB:(S.card:ℤ)=(p:ℤ)^2 - 7*(p:ℤ)+12+u26 p m:=by
  let F (t z:ZMod p):=univ.filter fun u:ZMod p =>
   u≠0∧(1+u)*(1+2*(1+z)*u⁻¹)=t
  have hfib:S.card=∑ t:ZMod p,∑ z:ZMod p,if t=0∨z=0 then 0 else (F t z).card*(F t⁻¹ z⁻¹).card:=by
   have h1:S=((univ ×ˢ univ).filter fun tz:ZMod p × ZMod p =>
     tz.1≠0∧tz.2≠0).biUnion fun tz =>
     ((F tz.1 tz.2) ×ˢ (F tz.1⁻¹ tz.2⁻¹)).image fun uv=>(uv.1,uv.2,tz.2):=by
    ext ⟨u,v,z⟩
    simp only[S,F,mem_filter,mem_univ,true_and,mem_biUnion,mem_product,mem_image]
    constructor
    ·rintro ⟨hu,hv,hz,heq⟩
     let t:=(1+u)*(1+2*(1+z)*u⁻¹)
     have ht:t≠0:=by
      intro h0
      have h0':(1+u)*(1+2*(1+z)*u⁻¹)=0:=h0
      rw[h0',zero_mul] at heq;exact zero_ne_one heq
     refine ⟨(t,z),⟨ht,hz⟩,(u,v),⟨⟨hu,rfl⟩,⟨hv,?_⟩⟩,rfl⟩
     apply mul_left_cancel₀ ht
     rw[mul_inv_cancel₀ ht];exact heq
    ·rintro ⟨⟨t,z'⟩,⟨ht,hz'⟩,⟨u',v'⟩,⟨⟨hu',hu_eq⟩,⟨hv',hv_eq⟩⟩,hprod⟩
     cases hprod
     exact ⟨hu',hv',hz',by rw[hu_eq,hv_eq,mul_inv_cancel₀ ht]⟩
   rw[h1,Finset.card_biUnion]
   ·have hfl : ∑ x:ZMod p,∑ y:ZMod p,(if x=0∨y=0 then 0 else (F x y).card*(F x⁻¹ y⁻¹).card) =
      ∑ tz∈(univ ×ˢ univ).filter (fun tz:ZMod p × ZMod p=>tz.1≠0∧tz.2≠0),(((F tz.1 tz.2) ×ˢ (F tz.1⁻¹ tz.2⁻¹)).image fun uv=>(uv.1,uv.2,tz.2)).card:=by
     rw[← Finset.sum_product',sum_filter]
     apply sum_congr rfl;intro ⟨t,z⟩ _
     by_cases h:t=0∨z=0
     ·rw[if_pos h,if_neg (by tauto)]
     ·rw[if_neg h,if_pos (by push Not at h;exact h),Finset.card_image_of_injective,Finset.card_product]
      intro ⟨a1,b1⟩ ⟨a2,b2⟩ heq;simpa using heq
    exact hfl.symm
   ·intro ⟨t1,z1⟩ _ ⟨t2,z2⟩ _ hne
    dsimp only[Function.onFun]
    rw[Finset.disjoint_left];intro ⟨u,v,z⟩ h1 h2
    simp only[mem_image,mem_product,F,mem_filter,mem_univ,true_and] at h1 h2
    obtain ⟨⟨u1,v1⟩,⟨⟨_,ht1⟩,_⟩,heq1⟩:=h1
    obtain ⟨⟨u2,v2⟩,⟨⟨_,ht2⟩,_⟩,heq2⟩:=h2
    cases heq1;cases heq2
    exact hne (Prod.ext (ht1.symm.trans ht2) rfl)
  have hF_card:∀ t z:ZMod p,t≠0→ z≠0 →
    ((F t z).card:ℤ)=if z=-1 then (if t=1 then 0 else 1)
     else 1+chi p m ((t - 2*z - 1)^2 - 4*t):=by
   intro t z ht hz
   have hquad:∀ u:ZMod p,u≠0 →
     ((1+u)*(1+2*(1+z)*u⁻¹)=t ↔
      1*u^2+(3+2*z - t)*u+2*(1+z)=0):=by
    intro u hu
    have hui:u⁻¹*u=1:=inv_mul_cancel₀ hu
    constructor
    ·intro h
     have hm:=congrArg (·*u) h
     linear_combination hm - 2*(1+u)*(1+z)*hui
    ·intro h
     apply mul_right_cancel₀ hu
     linear_combination h+2*(1+u)*(1+z)*hui
   by_cases hz1:z=-1
   ·subst hz1;rw[if_pos rfl]
    by_cases ht1:t=1
    ·subst ht1;rw[if_pos rfl]
     have hemp:F 1 (-1)=∅:=by
      ext u;simp only[F,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨hu,heq⟩;rw[show (1:ZMod p)+-1=0 by ring] at heq
      simp at heq;exact hu heq
     rw[hemp];simp
    ·rw[if_neg ht1]
     have hsing:F t (-1)={t - 1}:=by
      ext u;simp only[F,mem_filter,mem_univ,true_and,mem_singleton]
      rw[show (1:ZMod p)+-1=0 by ring]
      simp only[mul_zero,zero_mul,add_zero,mul_one]
      constructor
      ·rintro ⟨_,heq⟩;linear_combination heq
      ·rintro rfl;exact ⟨sub_ne_zero.mpr ht1,by ring⟩
     rw[hsing,card_singleton];norm_num
   ·rw[if_neg hz1]
    have h2z : 2*(1+z)≠0:=mul_ne_zero h2ne (fun h=>hz1 (by linear_combination h))
    have hfilt:F t z=univ.filter fun u:ZMod p =>
      1*u^2+(3+2*z - t)*u+2*(1+z)=0:=by
     ext u;simp only[F,mem_filter,mem_univ,true_and]
     constructor
     ·rintro ⟨hu,heq⟩;exact (hquad u hu).mp heq
     ·intro hq
      have hu:u≠0:=by
       intro h0;subst h0
       simp only[zero_pow (by norm_num : 2≠0),mul_zero,zero_add] at hq
       exact h2z hq
      exact ⟨hu,(hquad u hu).mpr hq⟩
    rw[hfilt,u13 hm hm1 1 (3+2*z - t) (2*(1+z)) one_ne_zero]
    congr 2;ring
  have hsd1 : ∑ t:ZMod p,∑ z:ZMod p,(if t=0∨z=0 then 0 else chi p m ((t - 2*z - 1)^2 - 4*t))=-(p:ℤ)+3:=by
   have hinner:∀ t:ZMod p,t≠0 →
     ∑ z:ZMod p,(if t=0∨z=0 then 0 else chi p m ((t - 2*z - 1)^2 - 4*t)) =
      -1 - chi p m (t^2 - 6*t+1):=by
    intro t ht
    have hall : ∑ z:ZMod p,chi p m ((t - 2*z - 1)^2 - 4*t)=-1:=by
     have hrew:∀ z:ZMod p,(t - 2*z - 1)^2 - 4*t =
       4*z^2+(-4*(t - 1))*z+(t^2 - 6*t+1):=fun z=>by ring
     simp_rw[hrew]
     have h4:(4:ZMod p)≠0:=by
      rw[show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h2ne h2ne
     rw[u17 hm hm1 4 (-4*(t - 1)) (t^2 - 6*t+1) h4]
     have hdisc:(-4*(t - 1))^2 - 4*4*(t^2 - 6*t+1)=64*t:=by ring
     have h64:(64:ZMod p)*t≠0:=by
      rw[show (64:ZMod p)=2^6 by norm_num];exact mul_ne_zero (pow_ne_zero 6 h2ne) ht
     rw[hdisc,if_neg h64,u23 hm]
    have h0 : ∑ z:ZMod p,(if t=0∨z=0 then 0 else chi p m ((t - 2*z - 1)^2 - 4*t)) =
      (∑ z:ZMod p,chi p m ((t - 2*z - 1)^2 - 4*t)) -
       chi p m ((t - 2*0 - 1)^2 - 4*t):=by
     have hsplit:∀ z:ZMod p,(if t=0∨z=0 then 0 else chi p m ((t - 2*z - 1)^2 - 4*t)) =
       chi p m ((t - 2*z - 1)^2 - 4*t) -
        (if z=0 then chi p m ((t - 2*0 - 1)^2 - 4*t) else 0):=by
      intro z;by_cases hz:z=0<;>simp[ht,hz]
     simp_rw[hsplit,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
    rw[h0,hall];congr 2;ring
   have hsum_t : ∑ t:ZMod p,∑ z:ZMod p,(if t=0∨z=0 then 0 else chi p m ((t - 2*z - 1)^2 - 4*t)) =
     ∑ t:ZMod p,if t=0 then 0 else (-1 - chi p m (t^2 - 6*t+1)):=by
    apply sum_congr rfl;intro t _
    by_cases ht:t=0
    ·subst ht;simp
    ·rw[if_neg ht,hinner t ht]
   rw[hsum_t]
   have hsplit:∀ t:ZMod p,(if t=0 then (0:ℤ) else (-1 - chi p m (t^2 - 6*t+1))) =
     (-1 - chi p m (1*t^2+(-6)*t+1))+(if t=0 then 1+chi p m 1 else 0):=by
    intro t;by_cases ht:t=0
    ·subst ht;simp
    ·rw[if_neg ht,if_neg ht,add_zero];congr 2;ring
   simp_rw[hsplit,sum_add_distrib,sum_sub_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
   rw[u17 hm hm1 1 (-6) 1 one_ne_zero]
   have h32:(-6:ZMod p)^2 - 4*1*1=32:=by ring
   have h32ne:(32:ZMod p)≠0:=by
    rw[show (32:ZMod p)=2^5 by norm_num];exact pow_ne_zero 5 h2ne
   rw[h32,if_neg h32ne,u33];ring
  have hsd2 : ∑ t:ZMod p,∑ z:ZMod p,(if t=0∨z=0 then 0 else chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹))=-(p:ℤ)+3:=by
   rw[← hsd1]
   refine Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ fun t=>?_
   refine Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ fun z=>?_
   simp[inv_eq_zero]
  have hdiff:(S.card:ℤ) -
    ∑ t:ZMod p,∑ z:ZMod p,(if t=0∨z=0 then 0 else
     (1+chi p m ((t - 2*z - 1)^2 - 4*t))*(1+chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)))=-(3*(p:ℤ) - 5):=by
   rw[hfib,Nat.cast_sum]
   simp_rw[Nat.cast_sum]
   rw[← sum_sub_distrib]
   have hterm:∀ t:ZMod p,(∑ z:ZMod p,((if t=0∨z=0 then 0 else (F t z).card*(F t⁻¹ z⁻¹).card:ℕ):ℤ)) -
     (∑ z:ZMod p,if t=0∨z=0 then 0 else
      (1+chi p m ((t - 2*z - 1)^2 - 4*t))*(1+chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹))) =
     if t=0 then 0 else if t=1 then -1 else -3:=by
    intro t
    rw[← sum_sub_distrib]
    by_cases ht0:t=0
    ·subst ht0;simp
    ·rw[if_neg ht0]
     have hzt:∀ z:ZMod p,((if t=0∨z=0 then 0 else (F t z).card*(F t⁻¹ z⁻¹).card:ℕ):ℤ) -
       (if t=0∨z=0 then 0 else
        (1+chi p m ((t - 2*z - 1)^2 - 4*t))*(1+chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹))) =
       if z=-1 then (if t=1 then -1 else -3) else 0:=by
      intro z
      by_cases hz0:z=0
      ·subst hz0;simp[h0ne1]
      ·simp only[ht0,hz0,or_self,↓reduceIte,Nat.cast_mul]
       rw[hF_card t z ht0 hz0,hF_card t⁻¹ z⁻¹ (inv_ne_zero ht0) (inv_ne_zero hz0)]
       by_cases hz1:z=-1
       ·subst hz1
        have hinv1:(-1:ZMod p)⁻¹=-1:=by simp
        rw[hinv1,if_pos rfl,if_pos rfl,if_pos rfl]
        have hd1:(t - 2*(-1:ZMod p) - 1)^2 - 4*t=(t - 1)^2:=by ring
        have hd2:(t⁻¹ - 2*(-1:ZMod p) - 1)^2 - 4*t⁻¹=(t⁻¹ - 1)^2:=by ring
        rw[hd1,hd2]
        by_cases ht1:t=1
        ·subst ht1;simp[u8]
        ·have hti1:t⁻¹≠1:=fun h=>ht1 (by simpa using congrArg Inv.inv h)
         rw[if_neg ht1,if_neg hti1,if_neg ht1,u30 hm (sub_ne_zero.mpr ht1),u30 hm (sub_ne_zero.mpr hti1)]
         norm_num
       ·have hzi1:z⁻¹≠-1:=fun h=>hz1 (by simpa using congrArg Inv.inv h)
        rw[if_neg hz1,if_neg hzi1,if_neg hz1];ring
     simp_rw[hzt,sum_ite_eq',mem_univ,if_true]
   simp_rw[hterm]
   have hsplit:∀ t:ZMod p,(if t=0 then (0:ℤ) else if t=1 then -1 else -3) =
     -3+(if t=0 then 3 else 0)+(if t=1 then 2 else 0):=by
    intro t
    by_cases ht0:t=0
    ·subst ht0;simp
    by_cases ht1:t=1
    ·subst ht1;simp
    simp[ht0,ht1]
   simp_rw[hsplit,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
   ring
  have hexp : ∑ t:ZMod p,∑ z:ZMod p,(if t=0∨z=0 then (0:ℤ) else
     (1+chi p m ((t - 2*z - 1)^2 - 4*t))*(1+chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹))) =
    ((p:ℤ) - 1)^2+(-(p:ℤ)+3)+(-(p:ℤ)+3)+u26 p m:=by
   have h1cnt : ∑ t:ZMod p,∑ z:ZMod p,(if t=0∨z=0 then (0:ℤ) else 1) =
     ((p:ℤ) - 1)^2:=by
    have h:∀ t z:ZMod p,(if t=0∨z=0 then (0:ℤ) else 1) =
      (if t=0 then 0 else 1)*(if z=0 then 0 else 1):=by
     intro t z;by_cases ht:t=0<;>by_cases hz:z=0<;>simp[ht,hz]
    simp_rw[h,← mul_sum,← sum_mul]
    have hu : ∑ x:ZMod p,(if x=0 then (0:ℤ) else 1)=(p:ℤ) - 1:=by
     have hs:∀ x:ZMod p,(if x=0 then (0:ℤ) else 1)=1+(if x=0 then -1 else 0):=by
      intro x;by_cases hx:x=0<;>simp[hx]
     simp_rw[hs,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true];ring
    rw[hu];ring
   calc
    ∑ t:ZMod p,∑ z:ZMod p,(if t=0∨z=0 then (0:ℤ) else
      (1+chi p m ((t - 2*z - 1)^2 - 4*t))*(1+chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)))
     = (∑ t:ZMod p,∑ z:ZMod p,if t=0∨z=0 then (0:ℤ) else 1)+(∑ t:ZMod p,∑ z:ZMod p,if t=0∨z=0 then 0 else chi p m ((t - 2*z - 1)^2 - 4*t))+(∑ t:ZMod p,∑ z:ZMod p,if t=0∨z=0 then 0 else chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹))+u26 p m:=by
       rw[u26]
       simp_rw[← sum_add_distrib]
       apply sum_congr rfl;intro t _
       apply sum_congr rfl;intro z _
       split_ifs<;>ring
    _=((p:ℤ) - 1)^2+(-(p:ℤ)+3)+(-(p:ℤ)+3)+u26 p m:=by
       rw[h1cnt,hsd1,hsd2]
  linarith
 linarith
def u67 (p m:ℕ) [NeZero p]:ℤ :=
 ∑ u:ZMod p,∑ w:ZMod p,chi p m (u*(u+1)*(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))
lemma u68 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) (hp5 : 5 < p) :
  u26 p m=u67 p m+chi p m (-1)*(p:ℤ)+4 - chi p m (-1):=by
 have hm1 : 1≤ m:=by omega
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h4ne:(4:ZMod p)≠0:=by rw[show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h2ne h2ne
 have ht1_sum : ∑ z:ZMod p,(if (1:ZMod p)=0∨z=0 then (0:ℤ) else
   chi p m ((1 - 2*z - 1)^2 - 4*1)*chi p m ((1⁻¹ - 2*z⁻¹ - 1)^2 - 4*1⁻¹)) =
   ((p:ℤ) - 3)*chi p m (-1):=by
  have hterm:∀ z:ZMod p,(if (1:ZMod p)=0∨z=0 then (0:ℤ) else
    chi p m ((1 - 2*z - 1)^2 - 4*1)*chi p m ((1⁻¹ - 2*z⁻¹ - 1)^2 - 4*1⁻¹)) =
    chi p m (-1)+(if z=0 then -chi p m (-1) else 0)+(if z=1 then -chi p m (-1) else 0)+(if z=-1 then -chi p m (-1) else 0):=by
   intro z
   have h1m1:(1:ZMod p)≠-1:=fun h=>h2ne (by linear_combination h)
   by_cases hz0:z=0
   ·subst hz0;simp[one_ne_zero.symm,(neg_ne_zero.mpr one_ne_zero).symm]
   by_cases hz1:z=1
   ·subst hz1
    rw[show (1 - 2*(1:ZMod p) - 1)^2 - 4*1=0 by ring]
    simp[one_ne_zero,h1m1,u8]
   by_cases hzm1:z=-1
   ·subst hzm1
    rw[show (1 - 2*(-1:ZMod p) - 1)^2 - 4*1=0 by ring]
    simp[neg_ne_zero.mpr one_ne_zero,h1m1.symm,u8]
   simp only[one_ne_zero,hz0,hz1,hzm1,or_self,↓reduceIte,add_zero,inv_one]
   have hid:((1 - 2*z - 1)^2 - 4*1)*((1 - 2*z⁻¹ - 1)^2 - 4*1) =
     (-1)*(4*(z^2 - 1)*z⁻¹)^2:=by
    have hzi:z*z⁻¹=1:=mul_inv_cancel₀ hz0
    calc
     ((1 - 2*z - 1)^2 - 4*1)*((1 - 2*z⁻¹ - 1)^2 - 4*1)
      = 16*(z^2 - 1)*(z⁻¹^2 - 1):=by ring
     _=-16*(z^2 - 1)*(z^2*z⁻¹^2 - z⁻¹^2):=by
       rw[show z^2*z⁻¹^2=(z*z⁻¹)^2 by ring,hzi,one_pow];ring
     _=(-1)*(4*(z^2 - 1)*z⁻¹)^2:=by ring
   rw[← u6 hm,hid,u5 hm]
   refine mul_ne_zero (mul_ne_zero h4ne ?_) (inv_ne_zero hz0)
   intro h0
   have:(z - 1)*(z+1)=0:=by linear_combination h0
   rcases mul_eq_zero.mp this with h | h
   ·exact hz1 (sub_eq_zero.mp h)
   ·exact hzm1 (eq_neg_of_add_eq_zero_left h)
  simp_rw[hterm,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  ring
 let Q1 (s v:ZMod p):ZMod p:=4*(s - 6)*v^2+4*(s - 10)*v+(s - 18)
 let Q2 (s v:ZMod p):ZMod p:=(s - 2)*v^2+4
 have hfiber_t:∀ t:ZMod p,t≠0→ t≠1 →
   ∑ z:ZMod p,(if t=0∨z=0 then (0:ℤ) else
    chi p m ((t - 2*z - 1)^2 - 4*t)*chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)) =
   ∑ v:ZMod p,chi p m (t*Q1 (t+t⁻¹) v)+∑ v:ZMod p,chi p m (Q2 (t+t⁻¹) v*Q1 (t+t⁻¹) v):=by
  intro t ht0 ht1
  let R (u0:ZMod p):ZMod p :=
   4*(t^2 - 6*t+1)*u0^2+4*(1 - t)*(t^2 - 10*t+1)*u0+(1 - t)^2*(t^2 - 18*t+1)
  have hprod_z:∀ z:ZMod p,z≠0 →
    chi p m ((t - 2*z - 1)^2 - 4*t)*chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹) =
     chi p m (R (z - t*z⁻¹)):=by
   intro z hz0
   rw[← u6 hm]
   have htz:t*z≠0:=mul_ne_zero ht0 hz0
   have hti:t*t⁻¹=1:=mul_inv_cancel₀ ht0
   have hzi:z*z⁻¹=1:=mul_inv_cancel₀ hz0
   have hid:((t - 2*z - 1)^2 - 4*t)*((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)*(t*z)^2 =
     R (z - t*z⁻¹)*z^2:=by
    have h2:((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)*(t*z)^2 =
      (t^2 - 6*t+1)*z^2+4*(t - 1)*t*z+4*t^2:=by
     calc
      ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)*(t*z)^2
       = ((t*t⁻¹)*z - 2*t*(z*z⁻¹) - t*z)^2 - 4*(t*t⁻¹)*t*z^2:=by ring
      _=(z - 2*t - t*z)^2 - 4*t*z^2:=by rw[hti,hzi];ring
      _=(t^2 - 6*t+1)*z^2+4*(t - 1)*t*z+4*t^2:=by ring
    rw[mul_assoc,h2]
    have hR:R (z - t*z⁻¹)*z^2 =
      4*(t^2 - 6*t+1)*(z^2 - t*(z*z⁻¹))^2+4*(1 - t)*(t^2 - 10*t+1)*(z^2 - t*(z*z⁻¹))*z+(1 - t)^2*(t^2 - 18*t+1)*z^2:=by dsimp[R];ring
    rw[hR,hzi];ring
   have hchi:=congrArg (chi p m) hid
   rw[u5 hm _ _ htz,u5 hm _ _ hz0] at hchi
   exact hchi
  have hsum_u0 : ∑ z:ZMod p,(if t=0∨z=0 then (0:ℤ) else
    chi p m ((t - 2*z - 1)^2 - 4*t)*chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)) =
    ∑ u0:ZMod p,(1+chi p m (u0^2+4*t))*chi p m (R u0):=by
   have h1 : ∑ z:ZMod p,(if t=0∨z=0 then (0:ℤ) else
     chi p m ((t - 2*z - 1)^2 - 4*t)*chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)) =
     ∑ z∈univ.erase 0,chi p m (R (z - t*z⁻¹)):=by
    rw[← add_sum_erase _ _ (mem_univ 0),if_pos (Or.inr rfl),zero_add]
    apply sum_congr rfl;intro z hz
    have hz0:z≠0:=(mem_erase.mp hz).1
    simp only[ht0,hz0,or_self,↓reduceIte]
    exact hprod_z z hz0
   rw[h1,u36 (univ.erase 0) (fun z=>z - t*z⁻¹) (fun u0=>chi p m (R u0))]
   apply sum_congr rfl;intro u0 _
   have hfilt:(univ.erase 0).filter (fun z:ZMod p=>z - t*z⁻¹=u0) =
     univ.filter (fun z:ZMod p=>1*z^2+(-u0)*z+(-t)=0):=by
    ext z;simp only[mem_filter,mem_erase,mem_univ,and_true,true_and]
    constructor
    ·rintro ⟨hz0,heq⟩
     have hzi:z⁻¹*z=1:=inv_mul_cancel₀ hz0
     have hm:=congrArg (·*z) heq
     linear_combination hm+t*hzi
    ·intro hq
     have hz0:z≠0:=by intro h0;subst h0;simp at hq;exact ht0 hq
     refine ⟨hz0,?_⟩
     apply mul_right_cancel₀ hz0
     have hzi:z⁻¹*z=1:=inv_mul_cancel₀ hz0
     linear_combination hq - t*hzi
   rw[hfilt,u13 hm hm1 1 (-u0) (-t) one_ne_zero]
   congr 2;ring
  rw[hsum_u0]
  have h1mt:(1:ZMod p) - t≠0:=sub_ne_zero.mpr ht1.symm
  have hbij : ∑ u0:ZMod p,(1+chi p m (u0^2+4*t))*chi p m (R u0) =
    ∑ v:ZMod p,(1+chi p m (((1 - t)*v)^2+4*t))*chi p m (R ((1 - t)*v)) :=
   (Fintype.sum_equiv (Equiv.mulLeft₀ (1 - t) h1mt) _ _ (fun _=>rfl)).symm
  rw[hbij,← sum_add_distrib]
  apply sum_congr rfl;intro v _
  have hti:t*t⁻¹=1:=mul_inv_cancel₀ ht0
  have hR_eq:R ((1 - t)*v)=(t*Q1 (t+t⁻¹) v)*(1 - t)^2:=by
   dsimp[R,Q1]
   calc
    4*(t^2 - 6*t+1)*((1 - t)*v)^2+4*(1 - t)*(t^2 - 10*t+1)*((1 - t)*v)+(1 - t)^2*(t^2 - 18*t+1)
     = (4*(t^2 - 6*t+t*t⁻¹)*v^2+4*(t^2 - 10*t+t*t⁻¹)*v+(t^2 - 18*t+t*t⁻¹))*(1 - t)^2:=by rw[hti];ring
    _=(t*(4*(t+t⁻¹ - 6)*v^2+4*(t+t⁻¹ - 10)*v+(t+t⁻¹ - 18)))*(1 - t)^2:=by ring
  have hQ2_eq:((1 - t)*v)^2+4*t=t*Q2 (t+t⁻¹) v:=by
   dsimp[Q2]
   calc
    ((1 - t)*v)^2+4*t
     = (t^2 - 2*t+t*t⁻¹)*v^2+4*t:=by rw[hti];ring
    _=t*((t+t⁻¹ - 2)*v^2+4):=by ring
  rw[hR_eq,u5 hm _ _ h1mt,hQ2_eq,add_mul,one_mul,← u6 hm]
  congr 1
  rw[show t*Q2 (t+t⁻¹) v*(t*Q1 (t+t⁻¹) v) =
    (Q2 (t+t⁻¹) v*Q1 (t+t⁻¹) v)*t^2 by ring,u5 hm _ _ ht0]
 have hTermA : ∑ t:ZMod p,(if t=0∨t=1 then (0:ℤ) else
   ∑ v:ZMod p,chi p m (t*Q1 (t+t⁻¹) v))=2+chi p m (-1):=by
  have hinner:∀ t:ZMod p,t≠0→ t≠1 →
    ∑ v:ZMod p,chi p m (t*Q1 (t+t⁻¹) v)=-chi p m (t^2 - 6*t+1):=by
   intro t ht0 ht1
   set s:=t+t⁻¹
   have hs2:s - 2≠0:=by
    intro h0
    have hmul:=congrArg (·*t) h0
    rw[zero_mul] at hmul
    have hti:t⁻¹*t=1:=inv_mul_cancel₀ ht0
    have hsq:(t - 1)^2=0:=by dsimp[s] at hmul;linear_combination hmul - hti
    exact ht1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
   have hti:t*t⁻¹=1:=mul_inv_cancel₀ ht0
   have hts6:t*(s - 6)=t^2 - 6*t+1:=by
    dsimp[s];linear_combination hti
   simp_rw[u6 hm t (Q1 s _),← mul_sum]
   by_cases hs6:s - 6=0
   ·have hQ1_lin:∀ v:ZMod p,Q1 s v=(-16)*v+(-12):=by
     intro v;dsimp[Q1];linear_combination (4*v^2+4*v+1)*hs6
    simp_rw[hQ1_lin]
    have h16:(-16:ZMod p)≠0:=by
     rw[show (-16:ZMod p)=-(2^4) by norm_num];exact neg_ne_zero.mpr (pow_ne_zero 4 h2ne)
    rw[u16 hm hm1 (-16) (-12) h16,mul_zero]
    rw[← hts6,hs6,mul_zero,u8,neg_zero]
   ·have ha : 4*(s - 6)≠0:=mul_ne_zero h4ne hs6
    have hrew:∀ v:ZMod p,Q1 s v=(4*(s - 6))*v^2+(4*(s - 10))*v+(s - 18) :=
     fun _=>rfl
    simp_rw[hrew]
    rw[u17 hm hm1 (4*(s - 6)) (4*(s - 10)) (s - 18) ha]
    have hdisc:(4*(s - 10))^2 - 4*(4*(s - 6))*(s - 18)=64*(s - 2):=by ring
    have h64ne:(64:ZMod p)*(s - 2)≠0:=by
     rw[show (64:ZMod p)=2^6 by norm_num];exact mul_ne_zero (pow_ne_zero 6 h2ne) hs2
    rw[hdisc,if_neg h64ne,u6 hm 4 (s - 6),u23 hm,one_mul,mul_neg,← u6 hm,hts6]
  have hrew:∀ t:ZMod p,(if t=0∨t=1 then (0:ℤ) else
    ∑ v:ZMod p,chi p m (t*Q1 (t+t⁻¹) v)) =
    -chi p m (1*t^2+(-6)*t+1)+(if t=0 then chi p m 1 else 0)+(if t=1 then chi p m (-4) else 0):=by
   intro t
   by_cases ht0:t=0
   ·subst ht0;simp
   by_cases ht1:t=1
   ·subst ht1;simp[one_ne_zero];congr 1;ring
   simp only[ht0,ht1,or_self,↓reduceIte,add_zero]
   rw[hinner t ht0 ht1];congr 2;ring
  simp_rw[hrew,sum_add_distrib,sum_neg_distrib,sum_ite_eq',mem_univ,if_true]
  rw[u17 hm hm1 1 (-6) 1 one_ne_zero]
  have h32:(-6:ZMod p)^2 - 4*1*1=32:=by ring
  have h32ne:(32:ZMod p)≠0:=by
   rw[show (32:ZMod p)=2^5 by norm_num];exact pow_ne_zero 5 h2ne
  rw[h32,if_neg h32ne,u33,show (-4:ZMod p)=(-1)*4 by ring,u6 hm,u23 hm];ring
 have hTermB : ∑ t:ZMod p,(if t=0∨t=1 then (0:ℤ) else
   ∑ v:ZMod p,chi p m (Q2 (t+t⁻¹) v*Q1 (t+t⁻¹) v)) =
   2+chi p m (-1)+u67 p m:=by
  let g (s:ZMod p):ℤ:=∑ v:ZMod p,chi p m (Q2 s v*Q1 s v)
  have hfib_s : ∑ t:ZMod p,(if t=0∨t=1 then (0:ℤ) else g (t+t⁻¹)) =
    ∑ s:ZMod p,if s=2 then 0 else (1+chi p m (s^2 - 4))*g s:=by
   have h1 : ∑ t:ZMod p,(if t=0∨t=1 then (0:ℤ) else g (t+t⁻¹)) =
     ∑ t∈(univ.erase 0).erase 1,g (t+t⁻¹):=by
    rw[Finset.sum_erase_eq_sub (mem_erase.mpr ⟨one_ne_zero,mem_univ 1⟩),Finset.sum_erase_eq_sub (mem_univ 0)]
    have h01 : ∑ t:ZMod p,(if t=0∨t=1 then (0:ℤ) else g (t+t⁻¹)) =
      (∑ t:ZMod p,g (t+t⁻¹)) - g (0+0⁻¹) - g (1+1⁻¹):=by
     have hs:∀ t:ZMod p,(if t=0∨t=1 then (0:ℤ) else g (t+t⁻¹)) =
       g (t+t⁻¹) - (if t=0 then g (0+0⁻¹) else 0) - (if t=1 then g (1+1⁻¹) else 0):=by
      intro t
      by_cases ht0:t=0
      ·subst ht0;simp[one_ne_zero.symm]
      by_cases ht1:t=1
      ·subst ht1;simp[one_ne_zero]
      simp[ht0,ht1]
     simp_rw[hs,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
    rw[h01]
   rw[h1,u36 ((univ.erase 0).erase 1) (fun t=>t+t⁻¹) g]
   apply sum_congr rfl;intro s _
   by_cases hs2:s=2
   ·subst hs2;rw[if_pos rfl]
    have hemp:((univ.erase 0).erase 1).filter (fun t:ZMod p=>t+t⁻¹=2)=∅:=by
     ext t;simp only[mem_filter,mem_erase,mem_univ,and_true,notMem_empty,iff_false]
     rintro ⟨⟨ht1,ht0⟩,heq⟩
     have hti:t⁻¹*t=1:=inv_mul_cancel₀ ht0
     have hm:=congrArg (·*t) heq
     have hsq:(t - 1)^2=0:=by linear_combination hm - hti
     exact ht1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw[hemp];simp
   ·rw[if_neg hs2]
    have hfilt:((univ.erase 0).erase 1).filter (fun t:ZMod p=>t+t⁻¹=s) =
      univ.filter (fun t:ZMod p=>1*t^2+(-s)*t+1=0):=by
     ext t;simp only[mem_filter,mem_erase,mem_univ,and_true,true_and]
     constructor
     ·rintro ⟨⟨_,ht0⟩,heq⟩
      have hti:t⁻¹*t=1:=inv_mul_cancel₀ ht0
      have hm:=congrArg (·*t) heq
      linear_combination hm - hti
     ·intro hq
      have ht0:t≠0:=by intro h0;subst h0;simp at hq
      have ht1:t≠1:=by
       intro h1;subst h1;apply hs2;linear_combination -hq
      refine ⟨⟨ht1,ht0⟩,?_⟩
      apply mul_right_cancel₀ ht0
      have hti:t⁻¹*t=1:=inv_mul_cancel₀ ht0
      linear_combination hq+hti
    rw[hfilt,u13 hm hm1 1 (-s) 1 one_ne_zero]
    congr 2;ring
  rw[hfib_s]
  let es:ZMod p ≃ ZMod p:=(Equiv.mulLeft₀ 4 h4ne).trans (Equiv.addRight 2)
  have hre_s : ∑ s:ZMod p,(if s=2 then 0 else (1+chi p m (s^2 - 4))*g s) =
    ∑ u:ZMod p,(if u=0 then 0 else (1+chi p m (u*(u+1)))*∑ w:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))):=by
   refine (Fintype.sum_equiv es _ _ fun u=>?_).symm
   have hes:es u=4*u+2:=rfl
   rw[hes]
   have hu2 : 4*u+2=2↔u=0:=by
    constructor
    ·intro h;exact (mul_eq_zero.mp (by linear_combination h : 4*u=0)).resolve_left h4ne
    ·intro h;subst h;ring
   rw[if_congr hu2 rfl rfl]
   by_cases hu0:u=0
   ·simp[hu0]
   ·rw[if_neg hu0,if_neg hu0]
    have hs4:(4*u+2)^2 - 4=u*(u+1)*4^2:=by ring
    rw[hs4,u5 hm _ _ h4ne]
    congr 1
    let ew:ZMod p ≃ ZMod p:=(Equiv.addRight (-1)).trans (Equiv.mulLeft₀ (2:ZMod p)⁻¹ (inv_ne_zero h2ne))
    refine Fintype.sum_equiv ew _ _ fun w=>?_
    have hew:ew w=(2:ZMod p)⁻¹*(w+(-1)):=rfl
    rw[hew]
    have h2i:(2:ZMod p)*2⁻¹=1:=mul_inv_cancel₀ h2ne
    have hq2:Q2 (4*u+2) (2⁻¹*(w+-1))=u*(w - 1)^2+4:=by
     dsimp[Q2]
     calc
      (4*u+2 - 2)*(2⁻¹*(w+-1))^2+4
       = u*(w - 1)^2*(2*2⁻¹)^2+4:=by ring
      _=u*(w - 1)^2+4:=by rw[h2i];ring
    have hq1:Q1 (4*u+2) (2⁻¹*(w+-1))=(u*w^2 - (w+1)^2)*2^2:=by
     dsimp[Q1]
     calc
      4*(4*u+2 - 6)*(2⁻¹*(w+-1))^2+4*(4*u+2 - 10)*(2⁻¹*(w+-1))+(4*u+2 - 18)
       = 4*(u - 1)*(w - 1)^2*(2*2⁻¹)^2+8*(u - 2)*(w - 1)*(2*2⁻¹)+4*(u - 4):=by ring
      _=4*(u - 1)*(w - 1)^2+8*(u - 2)*(w - 1)+4*(u - 4):=by rw[h2i];ring
      _=(u*w^2 - (w+1)^2)*2^2:=by ring
    rw[hq2,hq1,← mul_assoc,u5 hm _ _ h2ne]
  rw[hre_s]
  have hsplit : ∑ u:ZMod p,(if u=0 then (0:ℤ) else (1+chi p m (u*(u+1)))*∑ w:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))) =
    (∑ u:ZMod p,if u=0 then (0:ℤ) else
     ∑ w:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))) +
    u67 p m:=by
   rw[u67,← sum_add_distrib]
   apply sum_congr rfl;intro u _
   by_cases hu0:u=0
   ·subst hu0;simp[u8]
   ·rw[if_neg hu0,if_neg hu0,add_mul,one_mul,mul_sum]
    congr 1
    apply sum_congr rfl;intro w _
    rw[← u6 hm];congr 1;ring
  rw[hsplit]
  have hB1:(∑ u:ZMod p,if u=0 then (0:ℤ) else
    ∑ w:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))) =
    2+chi p m (-1):=by
   have hu0_sub:(∑ u:ZMod p,if u=0 then (0:ℤ) else
     ∑ w:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))) =
     (∑ w:ZMod p,∑ u:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))) -
     (∑ w:ZMod p,chi p m (4*(-(w+1)^2))):=by
    rw[sum_comm]
    have hs:∀ u:ZMod p,(if u=0 then (0:ℤ) else
      ∑ w:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))) =
      (∑ w:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2))) -
      (if u=0 then ∑ w:ZMod p,chi p m (4*(-(w+1)^2)) else 0):=by
     intro u;by_cases hu:u=0
     ·subst hu;simp
     ·simp[hu]
    simp_rw[hs,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
   rw[hu0_sub]
   have hsub_u0 : ∑ w:ZMod p,chi p m (4*(-(w+1)^2))=((p:ℤ) - 1)*chi p m (-1):=by
    have ht:∀ w:ZMod p,chi p m (4*(-(w+1)^2)) =
      chi p m (-1)+(if w=-1 then -chi p m (-1) else 0):=by
     intro w
     by_cases hw:w=-1
     ·subst hw;simp[u8]
     ·rw[if_neg hw,add_zero,show (4:ZMod p)*(-(w+1)^2)=(-1)*(2*(w+1))^2 by ring,u5 hm _ _ (mul_ne_zero h2ne (fun h=>hw (by linear_combination h)))]
    simp_rw[ht,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
    ring
   have hall_w : ∑ w:ZMod p,∑ u:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)) =
     chi p m (-1)*(p:ℤ)+2:=by
    have hw_eval:∀ w:ZMod p,∑ u:ZMod p,chi p m ((u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)) =
      if w=0∨w=1 then 0
      else if w^2=-1 then (p:ℤ) - 1
      else -1:=by
     intro w
     by_cases hw0:w=0
     ·subst hw0;rw[if_pos (Or.inl rfl)]
      have hl:∀ u:ZMod p,(u*(0 - 1:ZMod p)^2+4)*(u*0^2 - (0+1)^2) =
        (-1)*u+(-4):=fun u=>by ring
      simp_rw[hl]
      exact u16 hm hm1 (-1) (-4) (neg_ne_zero.mpr one_ne_zero)
     by_cases hw1:w=1
     ·subst hw1;rw[if_pos (Or.inr rfl)]
      have hl:∀ u:ZMod p,(u*(1 - 1:ZMod p)^2+4)*(u*1^2 - (1+1)^2) =
        4*u+(-16):=fun u=>by ring
      simp_rw[hl]
      exact u16 hm hm1 4 (-16) h4ne
     rw[if_neg (by tauto)]
     have hlead:(w - 1)^2*w^2≠0 :=
      mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hw1)) (pow_ne_zero 2 hw0)
     have hq:∀ u:ZMod p,(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2) =
       ((w - 1)^2*w^2)*u^2+(4*w^2 - (w - 1)^2*(w+1)^2)*u+(-4*(w+1)^2):=fun u=>by ring
     simp_rw[hq]
     rw[u17 hm hm1 _ _ _ hlead]
     have hdisc:(4*w^2 - (w - 1)^2*(w+1)^2)^2 -
       4*((w - 1)^2*w^2)*(-4*(w+1)^2)=(w^2+1)^4:=by ring
     have hchi_l:chi p m ((w - 1)^2*w^2)=1:=by
      rw[show (w - 1)^2*w^2=((w - 1)*w)^2 by ring]
      exact u30 hm (mul_ne_zero (sub_ne_zero.mpr hw1) hw0)
     have hiff:(w^2+1)^4=0↔w^2=-1:=by
      rw[pow_eq_zero_iff (by norm_num : 4≠0)]
      exact ⟨fun h=>by linear_combination h,fun h=>by linear_combination h⟩
     rw[hdisc,if_congr hiff rfl rfl,hchi_l,mul_one]
    simp_rw[hw_eval]
    have hsplit_w:∀ w:ZMod p,(if w=0∨w=1 then (0:ℤ) else if w^2=-1 then (p:ℤ) - 1 else -1) =
      -1+(if w=0 then 1 else 0)+(if w=1 then 1 else 0)+(if w^2=-1 then (p:ℤ) else 0):=by
     intro w
     by_cases hw0:w=0
     ·subst hw0
      have h0m1:(0:ZMod p)^2≠-1:=by simp
      simp[h0m1,one_ne_zero.symm]
     by_cases hw1:w=1
     ·subst hw1
      have h1m1:(1:ZMod p)^2≠-1:=fun h=>h2ne (by linear_combination h)
      rw[if_pos (Or.inr rfl),if_neg one_ne_zero,if_pos rfl,if_neg h1m1];ring
     by_cases hwm1:w^2=-1<;>simp[hw0,hw1,hwm1]<;>ring
    simp_rw[hsplit_w,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
    have hcard_m1:(∑ w:ZMod p,if w^2=-1 then (p:ℤ) else 0) =
      (1+chi p m (-1))*(p:ℤ):=by
     rw[← sum_filter,sum_const,nsmul_eq_mul,u32 hm hm1 (-1)]
    rw[hcard_m1];ring
   rw[hall_w,hsub_u0];ring
  rw[hB1]
 have hcross_split:u26 p m =
   (∑ z:ZMod p,if (1:ZMod p)=0∨z=0 then (0:ℤ) else
    chi p m ((1 - 2*z - 1)^2 - 4*1)*chi p m ((1⁻¹ - 2*z⁻¹ - 1)^2 - 4*1⁻¹)) +
   (∑ t:ZMod p,if t=0∨t=1 then (0:ℤ) else
    ∑ v:ZMod p,chi p m (t*Q1 (t+t⁻¹) v)) +
   (∑ t:ZMod p,if t=0∨t=1 then (0:ℤ) else
    ∑ v:ZMod p,chi p m (Q2 (t+t⁻¹) v*Q1 (t+t⁻¹) v)):=by
  rw[u26,add_assoc,← sum_add_distrib]
  have hsplit_t:∀ t:ZMod p,(∑ z:ZMod p,if t=0∨z=0 then (0:ℤ) else
     chi p m ((t - 2*z - 1)^2 - 4*t)*chi p m ((t⁻¹ - 2*z⁻¹ - 1)^2 - 4*t⁻¹)) =
    (if t=1 then ∑ z:ZMod p,if (1:ZMod p)=0∨z=0 then (0:ℤ) else
     chi p m ((1 - 2*z - 1)^2 - 4*1)*chi p m ((1⁻¹ - 2*z⁻¹ - 1)^2 - 4*1⁻¹)
    else 0)+((if t=0∨t=1 then 0 else ∑ v:ZMod p,chi p m (t*Q1 (t+t⁻¹) v))+(if t=0∨t=1 then 0 else ∑ v:ZMod p,chi p m (Q2 (t+t⁻¹) v*Q1 (t+t⁻¹) v))):=by
   intro t
   by_cases ht0:t=0
   ·subst ht0;simp[one_ne_zero.symm]
   by_cases ht1:t=1
   ·subst ht1;simp
   rw[if_neg ht1,if_neg (by tauto),if_neg (by tauto),zero_add]
   exact hfiber_t t ht0 ht1
  rw[sum_congr rfl fun t _=>hsplit_t t]
  simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]
 rw[hcross_split,ht1_sum,hTermA,hTermB];ring
def u41 (p m:ℕ) [NeZero p]:ℤ :=
 ∑ u:ZMod p,∑ x:ZMod p,if u=0∨x=0 then 0 else chi p m (1+u)*chi p m (x*(x - 4)*(u^2*x+1))
lemma u72 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) (hp5 : 5 < p) :
  u67 p m=u41 p m+1+chi p m (-1):=by
 have hm1 : 1≤ m:=by omega
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h4ne:(4:ZMod p)≠0:=by rw[show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h2ne h2ne
 have hpt_u:∀ u:ZMod p,u≠0→ u≠-1 →
   ∑ w:ZMod p,chi p m (u*(u+1)*(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)) =
   -chi p m (u^2 - 1)+∑ x:ZMod p,if x=0 then 0 else
     chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1)):=by
  intro u hu0 hu1
  have hu1_ne:u+1≠0:=fun h=>hu1 (by linear_combination h)
  let a:ZMod p:=2*u*(u+1)
  let mv:ZMod p:=-u*(3*u+2)
  let c:ZMod p:=u*(u+1)*(13*u^2 - 4)
  let d:ZMod p:=-2*u^2*(u+1)*(3*u - 2)
  let ev:ZMod p:=u^2*(u+1)*(u - 1)
  let P (t:ZMod p):ZMod p :=
   u*(u+1)*(4*(u+1)*t^2 - 4*u*t+u)*(u*t^2 - 2*u*t+u - 1)
  have hP_exp:∀ t:ZMod p,P t=a^2*t^4+2*a*mv*t^3+c*t^2+d*t+ev:=by
   intro t;dsimp[P,a,mv,c,d,ev];ring
  have hS2u : ∑ w:ZMod p,chi p m (u*(u+1)*(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)) =
    1 - chi p m (u^2 - 1)+∑ t:ZMod p,chi p m (P t):=by
   have hw_split : ∑ w:ZMod p,chi p m (u*(u+1)*(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)) =
     1+∑ w∈univ.erase (-1),chi p m (u*(u+1)*(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)):=by
    rw[← add_sum_erase _ _ (mem_univ (-1))]
    congr 1
    have hwm1:u*(u+1)*(u*(-1 - 1:ZMod p)^2+4)*(u*(-1)^2 - (-1+1)^2) =
      (2*u*(u+1))^2:=by ring
    rw[hwm1,u30 hm (mul_ne_zero (mul_ne_zero h2ne hu0) hu1_ne)]
   have hbij_t : ∑ w∈univ.erase (-1),chi p m (u*(u+1)*(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)) =
     ∑ t∈univ.erase 0,chi p m (P t):=by
    refine sum_bij (fun w _=>(w+1)⁻¹) ?_ ?_ ?_ ?_
    ·intro w hw
     have hw1:w+1≠0:=fun h=>(mem_erase.mp hw).1 (by linear_combination h)
     exact mem_erase.mpr ⟨inv_ne_zero hw1,mem_univ _⟩
    ·intro w1 _ w2 _ h
     have:=congrArg Inv.inv h;simp only[inv_inv] at this;linear_combination this
    ·intro t ht
     have ht0:t≠0:=(mem_erase.mp ht).1
     refine ⟨t⁻¹ - 1,mem_erase.mpr ⟨fun h=>inv_ne_zero ht0 (by linear_combination h),mem_univ _⟩,?_⟩
     simp
    ·intro w hw
     have hw1:w+1≠0:=fun h=>(mem_erase.mp hw).1 (by linear_combination h)
     set t:=(w+1)⁻¹
     have ht0:t≠0:=inv_ne_zero hw1
     have hwt:w=t⁻¹ - 1:=by simp[t]
     have hti:t*t⁻¹=1:=mul_inv_cancel₀ ht0
     have hid:u*(u+1)*(u*(w - 1)^2+4)*(u*w^2 - (w+1)^2)*(t^2)^2=P t:=by
      rw[hwt]
      calc
       u*(u+1)*(u*(t⁻¹ - 1 - 1)^2+4)*(u*(t⁻¹ - 1)^2 - (t⁻¹ - 1+1)^2)*(t^2)^2
        = u*(u+1)*(u*(t*t⁻¹ - 2*t)^2+4*t^2)*(u*(t*t⁻¹ - t)^2 - (t*t⁻¹)^2):=by ring
       _=u*(u+1)*(u*(1 - 2*t)^2+4*t^2)*(u*(1 - t)^2 - 1):=by rw[hti,one_pow]
       _=P t:=by dsimp[P];ring
     have hchi:=congrArg (chi p m) hid
     rw[u5 hm _ _ (pow_ne_zero 2 ht0)] at hchi
     exact hchi
   have hP0:chi p m (P 0)=chi p m (u^2 - 1):=by
    have h0:P 0=(u^2 - 1)*u^2:=by dsimp[P];ring
    rw[h0,u5 hm _ _ hu0]
   rw[hw_split,hbij_t,Finset.sum_erase_eq_sub (mem_univ 0),hP0];ring
  let Disc (X:ZMod p):ZMod p :=
   (2*mv*X - d)^2 - 4*(2*a*X+mv^2 - c)*(X^2 - ev)
  have hP_to_Disc : ∑ t:ZMod p,chi p m (P t)=(∑ X:ZMod p,chi p m (Disc X)) - 1:=by
   let Cu:=univ.filter fun q:ZMod p × ZMod p=>q.2^2=P q.1
   have hC1:(Cu.card:ℤ)=(p:ℤ)+∑ t:ZMod p,chi p m (P t):=by
    have hfib:Cu.card=∑ t:ZMod p,(univ.filter fun Y:ZMod p=>Y^2=P t).card:=by
     have h1:Cu=univ.biUnion fun t:ZMod p =>
       (univ.filter fun Y:ZMod p=>Y^2=P t).image fun Y=>(t,Y):=by
      ext ⟨t,Y⟩;simp[Cu]
     rw[h1,Finset.card_biUnion]
     ·apply sum_congr rfl;intro t _
      rw[Finset.card_image_of_injective];intro y1 y2 h;simpa using h
     ·intro t1 _ t2 _ hne
      dsimp only[Function.onFun]
      rw[Finset.disjoint_left];intro ⟨x,y⟩ h1 h2
      simp only[mem_image,mem_filter,mem_univ,true_and] at h1 h2
      obtain ⟨_,_,h1'⟩:=h1;obtain ⟨_,_,h2'⟩:=h2
      exact hne (by cases h1';cases h2';rfl)
    rw[hfib,Nat.cast_sum]
    simp_rw[u32 hm hm1,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
   have hC2:(Cu.card:ℤ)=(p:ℤ)+(∑ X:ZMod p,chi p m (Disc X)) - 1:=by
    have hfib:Cu.card=∑ X:ZMod p,(univ.filter fun t:ZMod p =>
       (2*a*X+mv^2 - c)*t^2+(2*mv*X - d)*t+(X^2 - ev)=0).card:=by
     have h1:Cu=univ.biUnion fun X:ZMod p =>
       (univ.filter fun t:ZMod p =>
        (2*a*X+mv^2 - c)*t^2+(2*mv*X - d)*t+(X^2 - ev)=0).image
        fun t=>(t,X+a*t^2+mv*t):=by
      ext ⟨t,Y⟩
      simp only[Cu,mem_filter,mem_univ,true_and,mem_biUnion,mem_image]
      constructor
      ·intro hY
       refine ⟨Y - a*t^2 - mv*t,t,?_,Prod.ext rfl (by ring)⟩
       rw[hP_exp] at hY;linear_combination hY
      ·rintro ⟨X,t',ht',hprod⟩
       cases hprod
       rw[hP_exp];linear_combination ht'
     rw[h1,Finset.card_biUnion]
     ·apply sum_congr rfl;intro X _
      rw[Finset.card_image_of_injective];intro t1 t2 h;exact congrArg Prod.fst h
     ·intro X1 _ X2 _ hne
      dsimp only[Function.onFun]
      rw[Finset.disjoint_left];intro ⟨t,Y⟩ h1 h2
      simp only[mem_image,mem_filter,mem_univ,true_and] at h1 h2
      obtain ⟨t1,_,h1'⟩:=h1;obtain ⟨t2,_,h2'⟩:=h2
      have ht:t1=t2:=(congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm
      subst ht
      have hY:X1+a*t1^2+mv*t1=X2+a*t1^2+mv*t1 :=
       (congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm
      exact hne (by linear_combination hY)
    rw[hfib,Nat.cast_sum]
    have h2a : 2*a≠0:=mul_ne_zero h2ne (mul_ne_zero (mul_ne_zero h2ne hu0) hu1_ne)
    let XA:ZMod p:=(c - mv^2)*(2*a)⁻¹
    have hAX_zero:∀ X:ZMod p,2*a*X+mv^2 - c=0↔X=XA:=by
     intro X;dsimp[XA]
     have h2ai : 2*a*(2*a)⁻¹=1:=mul_inv_cancel₀ h2a
     constructor
     ·intro h
      have h1 : 2*a*(X - (c - mv^2)*(2*a)⁻¹)=0:=by
       linear_combination h - (c - mv^2)*h2ai
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2a)
     ·rintro rfl;linear_combination (c - mv^2)*h2ai
    have hnot_both : ¬ (2*mv*XA - d=0∧XA^2 - ev=0):=by
     rintro ⟨hB0,hC0⟩
     have h2ai : 2*a*(2*a)⁻¹=1:=mul_inv_cancel₀ h2a
     have hBnum:u^2*(8+20*u+18*u^2+5*u^3)=0:=by
      have h:=congrArg (·*a) hB0
      have hEq:(2*mv*XA - d)*a =
        mv*(c - mv^2)*(2*a*(2*a)⁻¹) - a*d:=by dsimp[XA];ring
      rw[hEq,h2ai,mul_one,zero_mul] at h
      dsimp[a,mv,c,d] at h
      linear_combination h
     have hCnum:u^2*(16+64*u+72*u^2 - 16*u^3 - 63*u^4 - 24*u^5)=0:=by
      have h:=congrArg (·*(4*a^2)) hC0
      have hEq:(XA^2 - ev)*(4*a^2) =
        (c - mv^2)^2*(2*a*(2*a)⁻¹)^2 - 4*a^2*ev:=by dsimp[XA];ring
      rw[hEq,h2ai,one_pow,mul_one,zero_mul] at h
      dsimp[a,mv,c,ev] at h
      linear_combination h
     have hB0' : 8+20*u+18*u^2+5*u^3=0 :=
      (mul_eq_zero.mp hBnum).resolve_left (pow_ne_zero 2 hu0)
     have hC0' : 16+64*u+72*u^2 - 16*u^3 - 63*u^4 - 24*u^5=0 :=
      (mul_eq_zero.mp hCnum).resolve_left (pow_ne_zero 2 hu0)
     have h2048:(2048:ZMod p)=0:=by
      linear_combination (-2232 - 7124*u - 142*u^2+4803*u^3+1848*u^4)*hB0'+(1244+1376*u+385*u^2)*hC0'
     have hne:(2048:ZMod p)≠0:=by
      rw[show (2048:ZMod p)=2^11 by norm_num];exact pow_ne_zero 11 h2ne
     exact hne h2048
    have hpt_X:∀ X:ZMod p,((univ.filter fun t:ZMod p =>
       (2*a*X+mv^2 - c)*t^2+(2*mv*X - d)*t+(X^2 - ev)=0).card:ℤ) =
      1+chi p m (Disc X) - (if X=XA then 1 else 0):=by
     intro X
     by_cases hX:X=XA
     ·subst hX;rw[if_pos rfl]
      have hA0 : 2*a*XA+mv^2 - c=0:=(hAX_zero XA).mpr rfl
      simp only[hA0,zero_mul,mul_zero,zero_add,Disc,sub_zero]
      by_cases hB : 2*mv*XA - d=0
      ·have hC:XA^2 - ev≠0:=fun hc=>hnot_both ⟨hB,hc⟩
       have hemp:(univ.filter fun t:ZMod p =>
         (2*mv*XA - d)*t+(XA^2 - ev)=0)=∅:=by
        ext t;simp[hB,hC]
       rw[hemp,card_empty,hB,zero_pow (by norm_num : 2≠0),u8];norm_num
      ·have hsing:(univ.filter fun t:ZMod p =>
         (2*mv*XA - d)*t+(XA^2 - ev)=0) =
         {-(XA^2 - ev)*(2*mv*XA - d)⁻¹}:=by
        ext t;simp only[mem_filter,mem_univ,true_and,mem_singleton]
        have hBi:(2*mv*XA - d)*(2*mv*XA - d)⁻¹=1:=mul_inv_cancel₀ hB
        constructor
        ·intro h
         have h1:(2*mv*XA - d)*(t - (-(XA^2 - ev)*(2*mv*XA - d)⁻¹))=0:=by
          linear_combination h+(XA^2 - ev)*hBi
         exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hB)
        ·rintro rfl;linear_combination -(XA^2 - ev)*hBi
       rw[hsing,card_singleton,u30 hm hB];norm_num
     ·rw[if_neg hX,sub_zero]
      exact u13 hm hm1 _ _ _ (fun h=>hX ((hAX_zero X).mp h))
    simp_rw[hpt_X,sum_sub_distrib,sum_add_distrib,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ,if_true]
   linarith
  have hDisc_eq : ∑ X:ZMod p,chi p m (Disc X) =
    ∑ x:ZMod p,if x=0 then 0 else
     chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1)):=by
   have h1pu:chi p m (1+u⁻¹)=chi p m (u*(u+1)):=by
    have hui:u*u⁻¹=1:=mul_inv_cancel₀ hu0
    have hid:(1+u⁻¹)*u^2=u*(u+1):=by linear_combination u*hui
    have:=congrArg (chi p m) hid
    rwa [u5 hm _ _ hu0] at this
   by_cases hu4:u^2+4=0
   ·
    have hD_fac:∀ X:ZMod p,Disc X=(-1)*u*(u+1)*(X+2)*(4*(X+6))^2:=by
     intro X;dsimp[Disc]
     have hsq:u^2=-4:=by linear_combination hu4
     have ha_eq:a=2*u - 8:=by dsimp[a];linear_combination 2*hsq
     have hmv_eq:mv=12 - 2*u:=by dsimp[mv];linear_combination -3*hsq
     have hc_eq:c=224 - 56*u:=by
      dsimp[c]
      calc
       u*(u+1)*(13*u^2 - 4)
        = (u^2+u)*(13*u^2 - 4):=by ring
       _=(-4+u)*(13*(-4) - 4):=by rw[hsq]
       _=224 - 56*u:=by ring
     have hd_eq:d=8*u - 112:=by
      dsimp[d]
      calc
       -2*u^2*(u+1)*(3*u - 2)
        = -2*u^2*(3*u^2+u - 2):=by ring
       _=-2*(-4)*(3*(-4)+u - 2):=by rw[hsq]
       _=8*u - 112:=by ring
     have hev_eq:ev=20:=by
      dsimp[ev]
      calc
       u^2*(u+1)*(u - 1)=u^2*(u^2 - 1):=by ring
       _=(-4)*(-4 - 1):=by rw[hsq]
       _=20:=by ring
     rw[ha_eq,hmv_eq,hc_eq,hd_eq,hev_eq]
     linear_combination (16*X^3+224*X^2+1024*X+1536)*hsq
    have hL : ∑ X:ZMod p,chi p m (Disc X)=-chi p m (u*(u+1)):=by
     have hterm:∀ X:ZMod p,chi p m (Disc X) =
       chi p m ((-1)*u*(u+1))*(chi p m (1*X+2) - (if X=-6 then chi p m (-4) else 0)):=by
      intro X;rw[hD_fac X]
      by_cases hX:X=-6
      ·subst hX
       rw[show (-6:ZMod p)+6=0 by ring,show (1:ZMod p)*(-6)+2=-4 by ring]
       simp[u8]
      ·rw[if_neg hX,sub_zero,u5 hm _ _ (mul_ne_zero h4ne (fun h=>hX (by linear_combination h))),u6 hm,one_mul]
     simp_rw[hterm,← mul_sum,sum_sub_distrib,u16 hm hm1 1 2 one_ne_zero,sum_ite_eq',mem_univ,if_true,zero_sub]
     rw[show (-4:ZMod p)=(-1)*4 by ring,u6 hm (-1) 4,u23 hm,mul_one,show (-1:ZMod p)*u*(u+1)=(-1)*(u*(u+1)) by ring,u6 hm (-1),mul_neg]
     have:=u58 hm
     linear_combination -chi p m (u*(u+1))*this
    have hR:(∑ x:ZMod p,if x=0 then (0:ℤ) else
      chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1))) =
      -chi p m (u*(u+1)):=by
     have hui2:(u⁻¹)^2=-(4:ZMod p)⁻¹:=by
      have hui:u*u⁻¹=1:=mul_inv_cancel₀ hu0
      have h4i:(4:ZMod p)*4⁻¹=1:=mul_inv_cancel₀ h4ne
      have h0 : 4*u^2*((u⁻¹)^2+4⁻¹)=0:=by
       calc
        4*u^2*((u⁻¹)^2+4⁻¹)=4*(u*u⁻¹)^2+(4*4⁻¹)*u^2:=by ring
        _=4+u^2:=by rw[hui,h4i];ring
        _=0:=by linear_combination hu4
      have:(u⁻¹)^2+4⁻¹=0:=(mul_eq_zero.mp h0).resolve_left (mul_ne_zero h4ne (pow_ne_zero 2 hu0))
      linear_combination this
     have hterm:∀ x:ZMod p,(if x=0 then (0:ℤ) else
       chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1))) =
       chi p m (u*(u+1))*(chi p m (-x) - (if x=4 then chi p m (-4) else 0)):=by
      intro x
      rw[h1pu]
      by_cases hx0:x=0
      ·subst hx0;simp[h4ne.symm,u8]
      ·rw[if_neg hx0]
       by_cases hx4:x=4
       ·subst hx4
        have h0:(u⁻¹)^2*4+1=0:=by
         rw[hui2];have h4i:(4:ZMod p)⁻¹*4=1:=inv_mul_cancel₀ h4ne;linear_combination -h4i
        simp[u8,h0]
       ·rw[if_neg hx4,sub_zero,hui2]
        congr 1
        have h4i:(4:ZMod p)*4⁻¹=1:=mul_inv_cancel₀ h4ne
        have hid:x*(x - 4)*(-(4:ZMod p)⁻¹*x+1) =
          (-x)*((x - 4)*(2:ZMod p)⁻¹)^2:=by
         have h2i:(2:ZMod p)*2⁻¹=1:=mul_inv_cancel₀ h2ne
         have h42:(4:ZMod p)⁻¹=(2⁻¹)^2:=by
          apply mul_left_cancel₀ h4ne
          rw[h4i,show (4:ZMod p)*(2⁻¹)^2=(2*2⁻¹)^2 by ring,h2i,one_pow]
         rw[h42]
         calc
          x*(x - 4)*(-(2⁻¹)^2*x+1)
           = x*(x - 4)*(-(2⁻¹)^2*x+(2*2⁻¹)^2):=by rw[h2i];ring
          _=(-x)*((x - 4)*2⁻¹)^2:=by ring
        rw[hid,u5 hm _ _ (mul_ne_zero (sub_ne_zero.mpr hx4) (inv_ne_zero h2ne))]
     simp_rw[hterm,← mul_sum,sum_sub_distrib,show (∑ x:ZMod p,chi p m (-x))=∑ x:ZMod p,chi p m ((-1)*x+0) by
       apply sum_congr rfl;intro x _;congr 1;ring,
      u16 hm hm1 (-1) 0 (neg_ne_zero.mpr one_ne_zero),sum_ite_eq',mem_univ,if_true,zero_sub]
     have hchim1:chi p m (-1)=1:=by
      have hsq:(u*(2:ZMod p)⁻¹)^2=-1:=by
       have h2i:(2:ZMod p)*2⁻¹=1:=mul_inv_cancel₀ h2ne
       calc
        (u*2⁻¹)^2=(2⁻¹)^2*(u^2+4) - (2*2⁻¹)^2:=by ring
        _=-1:=by rw[hu4,h2i];ring
      rw[← hsq,u30 hm (mul_ne_zero hu0 (inv_ne_zero h2ne))]
     rw[show (-4:ZMod p)=(-1)*4 by ring,u6 hm (-1) 4,u23 hm,hchim1];ring
    rw[hL,hR]
   ·
    let eX:ZMod p ≃ ZMod p :=
     (Equiv.mulLeft₀ (-(u^2+4)*4⁻¹) (mul_ne_zero (neg_ne_zero.mpr hu4) (inv_ne_zero h4ne))).trans
      (Equiv.addRight ((5*u^2 - 4)*4⁻¹))
    have hDisc_z:∀ z:ZMod p,chi p m (Disc (eX z))=chi p m (u*(u+1)*z*(u^2*(z - 1)^2+4*(z+1)^2)):=by
     intro z
     have h4i:(4:ZMod p)*4⁻¹=1:=mul_inv_cancel₀ h4ne
     have h2i:(2:ZMod p)*2⁻¹=1:=mul_inv_cancel₀ h2ne
     have heX:eX z=((5*u^2 - 4) - (u^2+4)*z)*4⁻¹:=by
      change -(u^2+4)*4⁻¹*z+(5*u^2 - 4)*4⁻¹=_;ring
     have hid:Disc (eX z)*4^2 =
       u*(u+1)*z*(u^2*(z - 1)^2+4*(z+1)^2)*(2*(u^2+4))^2:=by
      rw[heX];dsimp[Disc,a,mv,c,d,ev]
      set q:=(5*u^2 - 4) - (u^2+4)*z
      have hstep:((2*(-u*(3*u+2))*(q*4⁻¹) - -2*u^2*(u+1)*(3*u - 2))^2 -
         4*(2*(2*u*(u+1))*(q*4⁻¹)+(-u*(3*u+2))^2 -
          u*(u+1)*(13*u^2 - 4))*((q*4⁻¹)^2 - u^2*(u+1)*(u - 1)))*4^2 =
        (2*(-u*(3*u+2))*q*(4*4⁻¹)+8*u^2*(u+1)*(3*u - 2))^2 -
        (4*(u*(u+1))*q*(4*4⁻¹)+4*((-u*(3*u+2))^2 - u*(u+1)*(13*u^2 - 4)))*(q^2*(4*4⁻¹)^2 - 16*u^2*(u+1)*(u - 1)):=by ring
      rw[hstep,h4i]
      dsimp[q];ring
     have hchi:=congrArg (chi p m) hid
     rw[u5 hm _ _ h4ne,u5 hm _ _ (mul_ne_zero h2ne hu4)] at hchi
     exact hchi
    have hsum_z : ∑ X:ZMod p,chi p m (Disc X) =
      ∑ z:ZMod p,chi p m (u*(u+1)*z*(u^2*(z - 1)^2+4*(z+1)^2)):=by
     rw[← Fintype.sum_equiv eX _ _ (fun _=>rfl)]
     apply sum_congr rfl;intro z _;exact hDisc_z z
    have hsum_a : ∑ z:ZMod p,chi p m (u*(u+1)*z*(u^2*(z - 1)^2+4*(z+1)^2)) =
      chi p m (u*(u+1))+∑ av:ZMod p,chi p m ((av^2 - 4)*u*(u+1)*(u^2+av^2)):=by
     rw[← add_sum_erase _ _ (mem_univ 1)]
     have hz1:chi p m (u*(u+1)*1*(u^2*(1 - 1)^2+4*(1+1)^2)) =
       chi p m (u*(u+1)):=by
      rw[show u*(u+1)*1*(u^2*(1 - 1:ZMod p)^2+4*(1+1)^2) =
        u*(u+1)*4^2 by ring,u5 hm _ _ h4ne]
     rw[hz1];congr 1
     have ha2:chi p m (((2:ZMod p)^2 - 4)*u*(u+1)*(u^2+2^2))=0:=by
      rw[show (2:ZMod p)^2 - 4=0 by ring];simp[u8]
     rw[← add_sum_erase _ _ (mem_univ 2),ha2,zero_add]
     refine sum_bij (fun z _=>2*(z+1)*(z - 1)⁻¹) ?_ ?_ ?_ ?_
     ·intro z hz
      have hz1':z - 1≠0:=sub_ne_zero.mpr (mem_erase.mp hz).1
      refine mem_erase.mpr ⟨fun heq=>?_,mem_univ _⟩
      have hmul:=congrArg (·*(z - 1)) heq
      have hzi:(z - 1)⁻¹*(z - 1)=1:=inv_mul_cancel₀ hz1'
      have h0:(4:ZMod p)=0:=by linear_combination hmul - 2*(z+1)*hzi
      exact h4ne h0
     ·intro z1 hz1' z2 hz2' heq
      have h1:z1 - 1≠0:=sub_ne_zero.mpr (mem_erase.mp hz1').1
      have h2:z2 - 1≠0:=sub_ne_zero.mpr (mem_erase.mp hz2').1
      have h1i:(z1 - 1)⁻¹*(z1 - 1)=1:=inv_mul_cancel₀ h1
      have h2i:(z2 - 1)⁻¹*(z2 - 1)=1:=inv_mul_cancel₀ h2
      have hm:=congrArg (·*((z1 - 1)*(z2 - 1))) heq
      have h0 : 4*(z2 - z1)=0:=by
       linear_combination hm - 2*(z1+1)*(z2 - 1)*h1i+2*(z2+1)*(z1 - 1)*h2i
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4ne)).symm
     ·intro av hav
      have hav2:av - 2≠0:=sub_ne_zero.mpr (mem_erase.mp hav).1
      have havi:(av - 2)⁻¹*(av - 2)=1:=inv_mul_cancel₀ hav2
      let z:=(av+2)*(av - 2)⁻¹
      have hz1':z≠1:=by
       intro h;have hm:=congrArg (·*(av - 2)) h
       have:(4:ZMod p)=0:=by dsimp[z] at hm;linear_combination hm - (av+2)*havi
       exact h4ne this
      refine ⟨z,mem_erase.mpr ⟨hz1',mem_univ _⟩,?_⟩
      have hz1_sub:z - 1=4*(av - 2)⁻¹:=by
       dsimp[z];apply mul_right_cancel₀ hav2;linear_combination (av+2)*havi - 4*havi
      have hz1_add:z+1=2*av*(av - 2)⁻¹:=by
       dsimp[z];apply mul_right_cancel₀ hav2;linear_combination (av+2)*havi - 2*av*havi
      rw[hz1_add,hz1_sub,mul_inv,inv_inv]
      have h4i:(4:ZMod p)*4⁻¹=1:=mul_inv_cancel₀ h4ne
      calc
       2*(2*av*(av - 2)⁻¹)*(4⁻¹*(av - 2))
        = av*(4*4⁻¹)*((av - 2)⁻¹*(av - 2)):=by ring
       _=av:=by rw[h4i,havi];ring
     ·intro z hz
      have hz1':z - 1≠0:=sub_ne_zero.mpr (mem_erase.mp hz).1
      have hzi:(z - 1)⁻¹*(z - 1)=1:=inv_mul_cancel₀ hz1'
      set av:=2*(z+1)*(z - 1)⁻¹
      have hid:((av^2 - 4)*u*(u+1)*(u^2+av^2))*((z - 1)^2)^2 =
        u*(u+1)*z*(u^2*(z - 1)^2+4*(z+1)^2)*4^2:=by
       have hav_z:av*(z - 1)=2*(z+1):=by dsimp[av];linear_combination 2*(z+1)*hzi
       calc
        ((av^2 - 4)*u*(u+1)*(u^2+av^2))*((z - 1)^2)^2
         = ((av*(z - 1))^2 - 4*(z - 1)^2)*u*(u+1)*(u^2*(z - 1)^2+(av*(z - 1))^2):=by ring
        _=((2*(z+1))^2 - 4*(z - 1)^2)*u*(u+1)*(u^2*(z - 1)^2+(2*(z+1))^2):=by rw[hav_z]
        _=u*(u+1)*z*(u^2*(z - 1)^2+4*(z+1)^2)*4^2:=by ring
      have hchi:=congrArg (chi p m) hid
      rw[u5 hm _ _ (pow_ne_zero 2 hz1'),u5 hm _ _ h4ne] at hchi
      exact hchi.symm
    have hsum_x : ∑ av:ZMod p,chi p m ((av^2 - 4)*u*(u+1)*(u^2+av^2)) =
      -chi p m (u*(u+1))+∑ x:ZMod p,if x=0 then 0 else
        chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1)):=by
     have hrew_a:∀ av:ZMod p,chi p m ((av^2 - 4)*u*(u+1)*(u^2+av^2)) =
       chi p m (1+u⁻¹)*chi p m ((av^2 - 4)*((u⁻¹)^2*av^2+1)):=by
      intro av
      rw[h1pu,← u6 hm]
      have hui:u*u⁻¹=1:=mul_inv_cancel₀ hu0
      have hid:u*(u+1)*((av^2 - 4)*((u⁻¹)^2*av^2+1))*u^2 =
        (av^2 - 4)*u*(u+1)*(u^2+av^2):=by
       calc
        u*(u+1)*((av^2 - 4)*((u⁻¹)^2*av^2+1))*u^2
         = (av^2 - 4)*u*(u+1)*(u^2+(u*u⁻¹)^2*av^2):=by ring
        _=(av^2 - 4)*u*(u+1)*(u^2+av^2):=by rw[hui];ring
      have:=congrArg (chi p m) hid
      rw[u5 hm _ _ hu0] at this
      exact this.symm
     simp_rw[hrew_a,← mul_sum]
     rw[u36 univ (fun av:ZMod p=>av^2)
       (fun x=>chi p m ((x - 4)*((u⁻¹)^2*x+1)))]
     simp_rw[u32 hm hm1,add_mul,one_mul,sum_add_distrib]
     have hquad_x : ∑ x:ZMod p,chi p m ((x - 4)*((u⁻¹)^2*x+1))=-1:=by
      have hq:∀ x:ZMod p,(x - 4)*((u⁻¹)^2*x+1) =
        (u⁻¹)^2*x^2+(1 - 4*(u⁻¹)^2)*x+(-4):=fun _=>by ring
      simp_rw[hq]
      rw[u17 hm hm1 _ _ _ (pow_ne_zero 2 (inv_ne_zero hu0))]
      have hdisc:(1 - 4*(u⁻¹)^2)^2 - 4*(u⁻¹)^2*(-4)=((u^2+4)*(u⁻¹)^2)^2:=by
       have hui:u*u⁻¹=1:=mul_inv_cancel₀ hu0
       calc
        (1 - 4*(u⁻¹)^2)^2 - 4*(u⁻¹)^2*(-4)
         = (1+4*(u⁻¹)^2)^2:=by ring
        _=((u*u⁻¹)^2+4*(u⁻¹)^2)^2:=by rw[hui,one_pow]
        _=((u^2+4)*(u⁻¹)^2)^2:=by ring
      have hdne:((u^2+4)*(u⁻¹)^2)^2≠0 :=
       pow_ne_zero 2 (mul_ne_zero hu4 (pow_ne_zero 2 (inv_ne_zero hu0)))
      rw[hdisc,if_neg hdne,u30 hm (inv_ne_zero hu0)]
     rw[hquad_x,mul_add,mul_neg_one,← h1pu,mul_sum]
     congr 1
     apply sum_congr rfl;intro x _
     by_cases hx:x=0
     ·subst hx;simp[u8]
     ·rw[if_neg hx,← u6 hm];congr 2;ring
    rw[hsum_z,hsum_a,hsum_x];ring
  rw[hS2u,hP_to_Disc,hDisc_eq];ring
 have hS2_sum:u67 p m =
   (∑ u:ZMod p,if u=0∨u=-1 then 0 else -chi p m (u^2 - 1))+(∑ u:ZMod p,if u=0∨u=-1 then 0 else
    ∑ x:ZMod p,if x=0 then 0 else
     chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1))):=by
  rw[u67,← sum_add_distrib]
  apply sum_congr rfl;intro u _
  by_cases h:u=0∨u=-1
  ·rw[if_pos h,if_pos h,add_zero]
   apply sum_eq_zero;intro w _
   rcases h with rfl | rfl<;>simp[u8]
  ·rw[if_neg h,if_neg h];push Not at h
   exact hpt_u u h.1 h.2
 have hpart1:(∑ u:ZMod p,if u=0∨u=-1 then (0:ℤ) else -chi p m (u^2 - 1)) =
   1+chi p m (-1):=by
  have hs:∀ u:ZMod p,(if u=0∨u=-1 then (0:ℤ) else -chi p m (u^2 - 1)) =
    -chi p m (u^2 - 1)+(if u=0 then chi p m (-1) else 0):=by
   intro u
   by_cases hu0:u=0
   ·subst hu0;simp
   by_cases hu1:u=-1
   ·subst hu1;simp[u8]
   simp[hu0,hu1]
  simp_rw[hs,sum_add_distrib,sum_neg_distrib,u44 hm hm1 1 one_ne_zero,sum_ite_eq',mem_univ,if_true]
  ring
 have hpart2:(∑ u:ZMod p,if u=0∨u=-1 then (0:ℤ) else
    ∑ x:ZMod p,if x=0 then 0 else
     chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1)))=u41 p m:=by
  have hdrop:∀ u:ZMod p,(if u=0∨u=-1 then (0:ℤ) else
    ∑ x:ZMod p,if x=0 then 0 else
     chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1))) =
    ∑ x:ZMod p,if u⁻¹=0∨x=0 then 0 else
     chi p m (1+u⁻¹)*chi p m (x*(x - 4)*((u⁻¹)^2*x+1)):=by
   intro u
   by_cases hu0:u=0
   ·subst hu0;simp
   by_cases hu1:u=-1
   ·subst hu1;simp[u8]
   rw[if_neg (by tauto)]
   apply sum_congr rfl;intro x _
   simp[hu0]
  simp_rw[hdrop]
  exact Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun _=>rfl)
 rw[hS2_sum,hpart1,hpart2];ring
def u76 (p m:ℕ):ZMod p :=
 ∑ k∈range (m / 2+1),(m.choose (2*k):ZMod p)*(m.choose k:ZMod p)^2*(-(4:ZMod p)⁻¹)^k
lemma u49 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) (hm1 : 1≤ m) :
  (u41 p m:ZMod p) - 1=(-1:ZMod p)^m*u76 p m:=by
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h4ne:(4:ZMod p)≠0:=by rw[show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h2ne h2ne
 have h4m:(4:ZMod p)^m=1:=by
  rw[show (4:ZMod p)=2^2 by norm_num,← pow_mul,show 2*m=p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one h2ne
 have hcast:(u41 p m:ZMod p) =
   ∑ a∈range (m+1),∑ b∈range (m+1),∑ c∈range (m+1),(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(if (p - 1)∣(a+2*c) then (-1:ZMod p) else 0)*(if (p - 1)∣(m+b+c) then (-1:ZMod p) else 0):=by
  have h1:(u41 p m:ZMod p) =
    ∑ u:ZMod p,∑ x:ZMod p,if u=0∨x=0 then (0:ZMod p)
     else (u+1)^m*x^m*(x+(-4))^m*(u^2*x+1)^m:=by
   simp only[u41,Int.cast_sum]
   apply sum_congr rfl;intro u _
   apply sum_congr rfl;intro x _
   split_ifs with h
   ·simp
   ·push_cast
    rw[u60 hm hm1,u60 hm hm1,← mul_pow,← mul_pow,← mul_pow,← mul_pow]
    congr 1;ring
  rw[h1]
  have hexp:∀ u x:ZMod p,(if u=0∨x=0 then (0:ZMod p)
     else (u+1)^m*x^m*(x+(-4))^m*(u^2*x+1)^m) =
    ∑ a∈range (m+1),∑ b∈range (m+1),∑ c∈range (m+1),(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(if u=0 then 0 else u^(a+2*c))*(if x=0 then 0 else x^(m+b+c)):=by
   intro u x
   by_cases h:u=0∨x=0
   ·rw[if_pos h];symm
    apply sum_eq_zero;intro a _
    apply sum_eq_zero;intro b _
    apply sum_eq_zero;intro c _
    rcases h with rfl | rfl<;>simp
   ·rw[if_neg h];push Not at h
    simp only[h.1,h.2,↓reduceIte,add_pow,one_pow,mul_one]
    calc
     (∑ a∈range (m+1),u^a*(m.choose a:ZMod p))*x^m*(∑ b∈range (m+1),x^b*(-4:ZMod p)^(m - b)*(m.choose b:ZMod p))*(∑ c∈range (m+1),(u^2*x)^c*(m.choose c:ZMod p))
      = (∑ a∈range (m+1),u^a*(m.choose a:ZMod p))*(x^m*((∑ b∈range (m+1),x^b*(-4:ZMod p)^(m - b)*(m.choose b:ZMod p))*(∑ c∈range (m+1),(u^2*x)^c*(m.choose c:ZMod p)))):=by ring
     _=∑ a∈range (m+1),u^a*(m.choose a:ZMod p)*(x^m*((∑ b∈range (m+1),x^b*(-4:ZMod p)^(m - b)*(m.choose b:ZMod p))*(∑ c∈range (m+1),(u^2*x)^c*(m.choose c:ZMod p)))):=sum_mul ..
     _=_:=by
        apply sum_congr rfl;intro a _
        rw[sum_mul,mul_sum,mul_sum]
        apply sum_congr rfl;intro b _
        rw[mul_sum,mul_sum,mul_sum]
        apply sum_congr rfl;intro c _
        rw[mul_pow,← pow_mul,pow_add,pow_add,pow_add];ring
  simp_rw[hexp]
  conv_lhs=>enter [2,u];rw[sum_comm]
  rw[sum_comm]
  apply sum_congr rfl;intro a _
  conv_lhs=>enter [2,u];rw[sum_comm]
  rw[sum_comm]
  apply sum_congr rfl;intro b _
  conv_lhs=>enter [2,u];rw[sum_comm]
  rw[sum_comm]
  apply sum_congr rfl;intro c _
  calc
   ∑ u:ZMod p,∑ x:ZMod p,(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(if u=0 then 0 else u^(a+2*c))*(if x=0 then 0 else x^(m+b+c))
    = (m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(∑ u:ZMod p,if u=0 then 0 else u^(a+2*c))*(∑ x:ZMod p,if x=0 then 0 else x^(m+b+c)):=by
      rw[mul_sum (a:=(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)),sum_mul]
      apply sum_congr rfl;intro u _
      rw[mul_sum]
   _=_:=by rw[u37,u37]
 rw[hcast]
 have hpm:p - 1=2*m:=by omega
 have hb_eval:∀ a∈range (m+1),∀ c∈range (m+1),∑ b∈range (m+1),(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(if (p - 1)∣(a+2*c) then (-1:ZMod p) else 0)*(if (p - 1)∣(m+b+c) then (-1:ZMod p) else 0) =
   if (2*m)∣(a+2*c) then
    (m.choose a:ZMod p)*(m.choose (m - c):ZMod p)*(-4:ZMod p)^c*(m.choose c:ZMod p)
   else 0:=by
  intro a _ c hc
  rw[mem_range] at hc
  rw[sum_eq_single (m - c)]
  ·have hmb:m+(m - c)+c=2*m:=by omega
   have hmc:m - (m - c)=c:=by omega
   rw[hpm,hmb,hmc,if_pos (dvd_refl _)]
   split_ifs<;>ring
  ·intro b hb hne
   rw[mem_range] at hb
   have hndvd : ¬ ((p - 1)∣(m+b+c)):=by
    rw[hpm];rintro ⟨q,hq⟩
    rcases q with _ | _ | q
    ·omega
    ·omega
    ·have : 4*m≤ 2*m*(q+1+1):=by nlinarith
     omega
   rw[if_neg hndvd,mul_zero]
  ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
 have hsum2:(∑ a∈range (m+1),∑ b∈range (m+1),∑ c∈range (m+1),(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(if (p - 1)∣(a+2*c) then (-1:ZMod p) else 0)*(if (p - 1)∣(m+b+c) then (-1:ZMod p) else 0)) =
   ∑ c∈range (m+1),∑ a∈range (m+1),if (2*m)∣(a+2*c) then
     (m.choose a:ZMod p)*(m.choose (m - c):ZMod p)*(-4:ZMod p)^c*(m.choose c:ZMod p)
    else 0:=by
  calc
   (∑ a∈range (m+1),∑ b∈range (m+1),∑ c∈range (m+1),(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(if (p - 1)∣(a+2*c) then (-1:ZMod p) else 0)*(if (p - 1)∣(m+b+c) then (-1:ZMod p) else 0))
    = ∑ a∈range (m+1),∑ c∈range (m+1),∑ b∈range (m+1),(m.choose a:ZMod p)*(m.choose b:ZMod p)*(-4:ZMod p)^(m - b)*(m.choose c:ZMod p)*(if (p - 1)∣(a+2*c) then (-1:ZMod p) else 0)*(if (p - 1)∣(m+b+c) then (-1:ZMod p) else 0):=by
     apply sum_congr rfl;intro a _;exact sum_comm
   _=∑ a∈range (m+1),∑ c∈range (m+1),if (2*m)∣(a+2*c) then
       (m.choose a:ZMod p)*(m.choose (m - c):ZMod p)*(-4:ZMod p)^c*(m.choose c:ZMod p)
      else 0:=by
     apply sum_congr rfl;intro a ha
     apply sum_congr rfl;intro c hc
     exact hb_eval a ha c hc
   _=_:=sum_comm
 rw[hsum2]
 rw[sum_range_succ']
 have hc0:(∑ a∈range (m+1),if (2*m)∣(a+2*0) then
     (m.choose a:ZMod p)*(m.choose (m - 0):ZMod p)*(-4:ZMod p)^0*(m.choose 0:ZMod p)
    else 0)=1:=by
  rw[sum_eq_single 0]
  ·simp
  ·intro a ha hne
   rw[mem_range] at ha
   have hndvd : ¬ ((2*m)∣(a+2*0)):=by
    rintro ⟨q,hq⟩
    rcases q with _ | q
    ·omega
    ·have : 2*m≤ 2*m*(q+1):=by nlinarith
     omega
   rw[if_neg hndvd]
  ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
 have hcpos:∀ c'∈range m,(∑ a∈range (m+1),if (2*m)∣(a+2*(c'+1)) then
     (m.choose a:ZMod p)*(m.choose (m - (c'+1)):ZMod p)*(-4:ZMod p)^(c'+1)*(m.choose (c'+1):ZMod p)
    else 0) =
   if m - (c'+1)≤ m / 2 then
    (m.choose (2*(m - (c'+1))):ZMod p)*(m.choose (m - (c'+1)):ZMod p)*(-4:ZMod p)^(c'+1)*(m.choose (c'+1):ZMod p)
   else 0:=by
  intro c' hc'
  rw[mem_range] at hc'
  by_cases hk:m - (c'+1)≤ m / 2
  ·rw[if_pos hk]
   rw[sum_eq_single (2*(m - (c'+1)))]
   ·have heq : 2*(m - (c'+1))+2*(c'+1)=2*m:=by omega
    rw[heq,if_pos (dvd_refl _)]
   ·intro a ha hne
    rw[mem_range] at ha
    have hndvd : ¬ ((2*m)∣(a+2*(c'+1))):=by
     rintro ⟨q,hq⟩
     rcases q with _ | _ | q
     ·omega
     ·omega
     ·have : 4*m≤ 2*m*(q+1+1):=by nlinarith
      omega
    rw[if_neg hndvd]
   ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
  ·rw[if_neg hk]
   apply sum_eq_zero;intro a ha
   rw[mem_range] at ha
   have hndvd : ¬ ((2*m)∣(a+2*(c'+1))):=by
    rintro ⟨q,hq⟩
    rcases q with _ | _ | q
    ·omega
    ·omega
    ·have : 4*m≤ 2*m*(q+1+1):=by nlinarith
     omega
   rw[if_neg hndvd]
 rw[hc0,add_sub_cancel_right]
 rw[sum_congr rfl hcpos]
 have hpow_neg4:∀ k≤ m,(-4:ZMod p)^(m - k)=(-1:ZMod p)^m*(-(4:ZMod p)⁻¹)^k:=by
  intro k hk
  have hm4ne:(-4:ZMod p)≠0:=neg_ne_zero.mpr h4ne
  have h4i:(4:ZMod p)*4⁻¹=1:=mul_inv_cancel₀ h4ne
  apply mul_right_cancel₀ (pow_ne_zero k hm4ne)
  rw[← pow_add,Nat.sub_add_cancel hk]
  calc
   (-4:ZMod p)^m=((-1:ZMod p)*4)^m:=by congr 1;ring
   _=(-1:ZMod p)^m*4^m:=mul_pow _ _ _
   _=(-1:ZMod p)^m:=by rw[h4m,mul_one]
   _=(-1:ZMod p)^m*((-(4:ZMod p)⁻¹)*(-4))^k:=by
      rw[show (-(4:ZMod p)⁻¹)*(-4)=4*4⁻¹ by ring,h4i,one_pow,mul_one]
   _=(-1:ZMod p)^m*(-(4:ZMod p)⁻¹)^k*(-4:ZMod p)^k:=by rw[mul_pow];ring
 have hsub:(range (m / 2+1)).image (fun k=>m - 1 - k) ⊆ range m:=by
  intro c' hc'
  rcases mem_image.mp hc' with ⟨k,hk,rfl⟩
  rw[mem_range] at hk ⊢;omega
 rw[← Finset.sum_subset hsub]
 ·rw[sum_image]
  ·rw[u76,mul_sum]
   apply sum_congr rfl;intro k hk
   rw[mem_range] at hk
   have h1:m - (m - 1 - k+1)=k:=by omega
   have h2:m - 1 - k+1=m - k:=by omega
   rw[h1,h2,if_pos (by omega),Nat.choose_symm (by omega:k≤ m),hpow_neg4 k (by omega)]
   ring
  ·intro k1 hk1 k2 hk2 heq
   rw[mem_coe,mem_range] at hk1 hk2
   dsimp only at heq
   omega
 ·intro c' hc' hnot
  rw[mem_range] at hc'
  rw[if_neg]
  intro hle
  apply hnot
  exact mem_image.mpr ⟨m - (c'+1),mem_range.mpr (by omega),by omega⟩
section ClausenModP
open Polynomial
def u25 (p m:ℕ):Pl (ZMod p) :=
 ∑ j∈range (m / 2+1),Polynomial.C ((m.choose (2*j):ZMod p)*((2*j).choose j:ZMod p)*((4:ZMod p)⁻¹)^j)*Polynomial.X^j
def u29 (p m:ℕ):Pl (ZMod p) :=
 ∑ k∈range (m / 2+1),Polynomial.C ((m.choose (2*k):ZMod p)*(m.choose k:ZMod p)^2)*Polynomial.X^k
def u52 {R:Type} [CommRing R] (Q:Pl R):Pl R :=
 16*X^2*(1 - X)^2*derivative (derivative (derivative Q))+48*X*(1 - X)*(1 - 2*X)*derivative (derivative Q)+(16 - 108*X+108*X^2)*derivative Q -
 6*(1 - 2*X)*Q
def u74 {R:Type} [CommRing R] (F:Pl R):Pl R :=
 32*X^2*(1 - X)*derivative (derivative (derivative F))+(96*X - 144*X^2)*derivative (derivative F)+(32 - 102*X)*derivative F -
 3*F
lemma u31 (p m n:ℕ) :
  (u25 p m).coeff n =
   (m.choose (2*n):ZMod p)*((2*n).choose n:ZMod p)*((4:ZMod p)⁻¹)^n:=by
 simp only[u25,finset_sum_coeff,coeff_C_mul_X_pow]
 by_cases hn:n≤ m / 2
 ·rw[sum_eq_single n]
  ·simp
  ·intro j _ hne;rw[if_neg (Ne.symm hne)]
  ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
 ·rw[sum_eq_zero]
  ·have hgt:m < 2*n:=by omega
   rw[Nat.choose_eq_zero_of_lt hgt];simp
  ·intro j hj;rw[mem_range] at hj;rw[if_neg (by omega)]
lemma u19 (p m n:ℕ) :
  (u29 p m).coeff n=(m.choose (2*n):ZMod p)*(m.choose n:ZMod p)^2:=by
 simp only[u29,finset_sum_coeff,coeff_C_mul_X_pow]
 by_cases hn:n≤ m / 2
 ·rw[sum_eq_single n]
  ·simp
  ·intro k _ hne;rw[if_neg (Ne.symm hne)]
  ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
 ·rw[sum_eq_zero]
  ·have hgt:m < 2*n:=by omega
   rw[Nat.choose_eq_zero_of_lt hgt];simp
  ·intro k hk;rw[mem_range] at hk;rw[if_neg (by omega)]
lemma u46 (p m:ℕ):(u25 p m).natDegree≤ m / 2:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>?_
 rw[u31,Nat.choose_eq_zero_of_lt (by omega:m < 2*n)];simp
lemma u47 (p m:ℕ):(u29 p m).natDegree≤ m / 2:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>?_
 rw[u19,Nat.choose_eq_zero_of_lt (by omega:m < 2*n)];simp
lemma u9 (m r:ℕ) :
  ((m.choose (r+1):ℤ)*(r+1:ℤ))=(m.choose r:ℤ)*((m:ℤ) - (r:ℤ)):=by
 by_cases h:r < m
 ·have hnat:=Nat.choose_succ_right_eq m r
  have hcast:((m.choose (r+1)*(r+1):ℕ):ℤ)=((m.choose r*(m - r):ℕ):ℤ) :=
   congrArg Nat.cast hnat
  push_cast [Nat.cast_sub (le_of_lt h)] at hcast
  exact hcast
 ·have hge:m≤ r:=by omega
  rw[Nat.choose_eq_zero_of_lt (by omega:m < r+1)]
  by_cases heq:m=r
  ·subst heq;simp
  ·rw[Nat.choose_eq_zero_of_lt (by omega:m < r)];simp
lemma u66 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) (j:ℕ) :
  16*((j+1:ℕ):ZMod p)^2*(u25 p m).coeff (j+1) =
   (16*(j:ZMod p)^2+16*(j:ZMod p)+3)*(u25 p m).coeff j:=by
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h4ne:(4:ZMod p)≠0:=by rw[show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h2ne h2ne
 have h4i:(4:ZMod p)*4⁻¹=1:=mul_inv_cancel₀ h4ne
 have h2m:(2:ZMod p)*(m:ZMod p)=-1:=by
  have hp0:((2*m+1:ℕ):ZMod p)=0:=by rw[hm,ZMod.natCast_self]
  push_cast at hp0;linear_combination hp0
 have hmid:((m.choose (2*j+2):ℤ)*((2*j+2).choose (j+1):ℤ))*(j+1:ℤ)^2 =
   ((m.choose (2*j):ℤ)*((2*j).choose j:ℤ))*((m:ℤ) - 2*j)*((m:ℤ) - 2*j - 1):=by
  have h1:=u9 m (2*j)
  have h2:=u9 m (2*j+1)
  push_cast at h1 h2
  have h4:(((2*j+2).choose (j+1):ℤ)*(j+1:ℤ)) =
    ((2*j+1).choose j:ℤ)*(2*j+2:ℤ):=by
   have hnat:=Nat.choose_mul_succ_eq (2*j+1) j
   have hstep:=u9 (2*j+2) j
   have hcast:(((2*j+1).choose j*(2*j+1+1):ℕ):ℤ) =
     (((2*j+1+1).choose j*(2*j+1+1 - j):ℕ):ℤ):=congrArg Nat.cast hnat
   push_cast [Nat.cast_sub (by omega:j≤ 2*j+1+1)] at hcast hstep
   linarith
  have hmul:((m.choose (2*j+2):ℤ)*((2*j+2).choose (j+1):ℤ)*(j+1:ℤ)^2 -
     (m.choose (2*j):ℤ)*((2*j).choose j:ℤ)*((m:ℤ) - 2*j)*((m:ℤ) - 2*j - 1))*((2*j+2:ℤ)*(2*j+1:ℤ))=0:=by
   have hA:(m.choose (2*j+2):ℤ)*(2*j+2)*(2*j+1) =
     (m.choose (2*j):ℤ)*((m:ℤ) - 2*j)*((m:ℤ) - 2*j - 1):=by
    linear_combination (2*j+1:ℤ)*h2+((m:ℤ) - 2*j - 1)*h1
   have hB:((2*j+2).choose (j+1):ℤ)*(j+1:ℤ)^2 =
     ((2*j).choose j:ℤ)*(2*j+2:ℤ)*(2*j+1:ℤ):=by
    have hnat:=Nat.choose_mul_succ_eq (2*j) j
    have hsymZ:((2*j+1).choose j:ℤ)*(j+1:ℤ)=((2*j).choose j:ℤ)*(2*j+1:ℤ):=by
     have hcast:(((2*j).choose j*(2*j+1):ℕ):ℤ) =
       (((2*j+1).choose j*(2*j+1 - j):ℕ):ℤ):=congrArg Nat.cast hnat
     push_cast [Nat.cast_sub (by omega:j≤ 2*j+1)] at hcast
     linarith
    linear_combination (j+1:ℤ)*h4+(2*j+2:ℤ)*hsymZ
   linear_combination ((2*j+2).choose (j+1):ℤ)*(j+1:ℤ)^2*hA+(m.choose (2*j):ℤ)*((m:ℤ) - 2*j)*((m:ℤ) - 2*j - 1)*hB
  have hne:(2*j+2:ℤ)*(2*j+1:ℤ)≠0:=by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
 have hmidZ:((m.choose (2*j+2):ZMod p)*((2*j+2).choose (j+1):ZMod p))*((j+1:ℕ):ZMod p)^2 =
   ((m.choose (2*j):ZMod p)*((2*j).choose j:ZMod p))*((m:ZMod p) - 2*(j:ZMod p))*((m:ZMod p) - 2*(j:ZMod p) - 1):=by
  have:=congrArg (Int.cast (R:=ZMod p)) hmid
  push_cast at this ⊢;exact this
 rw[u31,u31,show 2*(j+1)=2*j+2 by ring]
 calc
  16*((j+1:ℕ):ZMod p)^2*((m.choose (2*j+2):ZMod p)*((2*j+2).choose (j+1):ZMod p)*((4:ZMod p)⁻¹^(j+1)))
   = 4*(4*(4:ZMod p)⁻¹)*(4:ZMod p)⁻¹^j*(((m.choose (2*j+2):ZMod p)*((2*j+2).choose (j+1):ZMod p))*((j+1:ℕ):ZMod p)^2):=by rw[pow_succ];ring
  _=4*(4:ZMod p)⁻¹^j*(((m.choose (2*j):ZMod p)*((2*j).choose j:ZMod p))*((m:ZMod p) - 2*(j:ZMod p))*((m:ZMod p) - 2*(j:ZMod p) - 1)):=by
     rw[h4i,hmidZ];ring
  _=((2*(m:ZMod p) - 4*(j:ZMod p))*(2*(m:ZMod p) - 4*(j:ZMod p) - 2))*((m.choose (2*j):ZMod p)*((2*j).choose j:ZMod p)*(4:ZMod p)⁻¹^j):=by ring
  _=(16*(j:ZMod p)^2+16*(j:ZMod p)+3)*((m.choose (2*j):ZMod p)*((2*j).choose j:ZMod p)*(4:ZMod p)⁻¹^j):=by
     rw[h2m];ring
lemma u70 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
  16*X*(1 - X)*derivative (derivative (u25 p m))+16*(1 - 2*X)*derivative (u25 p m) - 3*u25 p m=0:=by
 set H:=u25 p m
 have hexp : 16*X*(1 - X)*derivative (derivative H)+16*(1 - 2*X)*derivative H - 3*H =
   Polynomial.C 16*(X*derivative (derivative H)) -
   Polynomial.C 16*(X^2*derivative (derivative H))+Polynomial.C 16*derivative H -
   Polynomial.C 32*(X*derivative H) -
   Polynomial.C 3*H:=by
  simp only[map_ofNat];ring
 rw[hexp]
 ext j
 simp only[Polynomial.coeff_sub,Polynomial.coeff_add,coeff_C_mul,coeff_X_mul_zero,Polynomial.coeff_zero]
 have h1:(X*derivative (derivative H)).coeff j =
   (j:ZMod p)*((j+1:ℕ):ZMod p)*H.coeff (j+1):=by
  cases j with
  | zero=>simp
  | succ n =>
   rw[coeff_X_mul,coeff_derivative,coeff_derivative]
   push_cast;ring
 have h2:(X^2*derivative (derivative H)).coeff j =
   (j:ZMod p)*((j:ZMod p) - 1)*H.coeff j:=by
  cases j with
  | zero=>simp[coeff_X_pow_mul']
  | succ n =>
   cases n with
   | zero=>simp[coeff_X_pow_mul']
   | succ r =>
    rw[coeff_X_pow_mul',if_pos (by omega),show r+1+1 - 2=r by omega,coeff_derivative,coeff_derivative]
    push_cast;ring
 have h3:(derivative H).coeff j=((j+1:ℕ):ZMod p)*H.coeff (j+1):=by
  rw[coeff_derivative];push_cast;ring
 have h4:(X*derivative H).coeff j=(j:ZMod p)*H.coeff j:=by
  cases j with
  | zero=>simp
  | succ n=>rw[coeff_X_mul,coeff_derivative];push_cast;ring
 rw[h1,h2,h3,h4]
 have hrec:=u66 p m hm j
 change 16*((j+1:ℕ):ZMod p)^2*H.coeff (j+1) =
  (16*(j:ZMod p)^2+16*(j:ZMod p)+3)*H.coeff j at hrec
 push_cast at hrec ⊢
 linear_combination hrec
lemma u53 {R:Type} [CommRing R] (H:Pl R)
  (hH : 16*X*(1 - X)*derivative (derivative H)+16*(1 - 2*X)*derivative H - 3*H=0) :
  u52 (H^2)=0:=by
 have hH' : 16*X*(1 - X)*derivative (derivative (derivative H))+32*(1 - 2*X)*derivative (derivative H) - 35*derivative H=0:=by
  have hd:=congrArg derivative hH
  simp only[derivative_sub,derivative_add,derivative_mul,derivative_X,derivative_one,derivative_ofNat,derivative_zero,map_zero] at hd
  linear_combination hd
 have hQ1:derivative (H^2)=2*H*derivative H:=by
  rw[sq,derivative_mul];ring
 have hQ2:derivative (derivative (H^2)) =
   2*(derivative H)^2+2*H*derivative (derivative H):=by
  rw[hQ1,derivative_mul,derivative_mul,derivative_ofNat];ring
 have hQ3:derivative (derivative (derivative (H^2))) =
   6*derivative H*derivative (derivative H)+2*H*derivative (derivative (derivative H)):=by
  rw[hQ2,derivative_add,derivative_mul,derivative_mul,derivative_pow,derivative_mul,derivative_ofNat]
  simp only[map_natCast,Nat.cast_ofNat,zero_mul,mul_zero,zero_add,add_zero,Nat.add_sub_cancel,pow_one]
  rw[show (Polynomial.C (2:R):Pl R)=2 from map_ofNat Polynomial.C 2];ring
 rw[u52,hQ3,hQ2,hQ1]
 linear_combination (2*X*(1 - X)*H)*hH'+(2*(1 - 2*X)*H+6*X*(1 - X)*derivative H)*hH
lemma u69 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) (k:ℕ) :
  32*((k+1:ℕ):ZMod p)^3*(u29 p m).coeff (k+1) =
   (32*(k:ZMod p)^3+48*(k:ZMod p)^2+22*(k:ZMod p)+3)*(u29 p m).coeff k:=by
 by_cases hk:k≤ m / 2
 ·have h2m:(2:ZMod p)*(m:ZMod p)=-1:=by
   have hp0:((2*m+1:ℕ):ZMod p)=0:=by rw[hm,ZMod.natCast_self]
   push_cast at hp0;linear_combination hp0
  have h2k1_ne:((2*k+1:ℕ):ZMod p)≠0:=by
   intro h0
   have hdvd:p∣(2*k+1):=(ZMod.natCast_eq_zero_iff (2*k+1) p).mp h0
   have hle:=Nat.le_of_dvd (by omega) hdvd
   have h2le:=(Fact.out:p.Prime).two_le
   omega
  have hint:((m.choose (2*k+2):ℤ)*(m.choose (k+1):ℤ)^2)*(2*(k+1:ℤ)^3*(2*k+1:ℤ)) =
    ((m.choose (2*k):ℤ)*(m.choose k:ℤ)^2)*((m:ℤ) - 2*k)*((m:ℤ) - 2*k - 1)*((m:ℤ) - k)^2:=by
   have h1:=u9 m (2*k)
   have h2:=u9 m (2*k+1)
   have h3:=u9 m k
   push_cast at h1 h2 h3
   have hA:(m.choose (2*k+2):ℤ)*(2*k+2)*(2*k+1) =
     (m.choose (2*k):ℤ)*((m:ℤ) - 2*k)*((m:ℤ) - 2*k - 1):=by
    linear_combination (2*k+1:ℤ)*h2+((m:ℤ) - 2*k - 1)*h1
   have hB:((m.choose (k+1):ℤ)*(k+1:ℤ))^2 =
     ((m.choose k:ℤ)*((m:ℤ) - k))^2:=congrArg (·^2) h3
   linear_combination ((m.choose (k+1):ℤ)*(k+1:ℤ))^2*hA+(m.choose (2*k):ℤ)*((m:ℤ) - 2*k)*((m:ℤ) - 2*k - 1)*hB
  have hZ:((m.choose (2*k+2):ZMod p)*(m.choose (k+1):ZMod p)^2)*(2*((k+1:ℕ):ZMod p)^3*((2*k+1:ℕ):ZMod p)) =
    ((m.choose (2*k):ZMod p)*(m.choose k:ZMod p)^2)*((m:ZMod p) - 2*(k:ZMod p))*((m:ZMod p) - 2*(k:ZMod p) - 1)*((m:ZMod p) - (k:ZMod p))^2:=by
   have:=congrArg (Int.cast (R:=ZMod p)) hint
   push_cast at this ⊢;exact this
  rw[u19,u19,show 2*(k+1)=2*k+2 by ring]
  apply mul_right_cancel₀ h2k1_ne
  calc
   32*((k+1:ℕ):ZMod p)^3*((m.choose (2*k+2):ZMod p)*(m.choose (k+1):ZMod p)^2)*((2*k+1:ℕ):ZMod p)
    = 16*(((m.choose (2*k+2):ZMod p)*(m.choose (k+1):ZMod p)^2)*(2*((k+1:ℕ):ZMod p)^3*((2*k+1:ℕ):ZMod p))):=by ring
   _=16*(((m.choose (2*k):ZMod p)*(m.choose k:ZMod p)^2)*((m:ZMod p) - 2*(k:ZMod p))*((m:ZMod p) - 2*(k:ZMod p) - 1)*((m:ZMod p) - (k:ZMod p))^2):=by rw[hZ]
   _=(2*(m:ZMod p) - 4*(k:ZMod p))*(2*(m:ZMod p) - 4*(k:ZMod p) - 2)*(2*(m:ZMod p) - 2*(k:ZMod p))^2*((m.choose (2*k):ZMod p)*(m.choose k:ZMod p)^2):=by ring
   _=(32*(k:ZMod p)^3+48*(k:ZMod p)^2+22*(k:ZMod p)+3)*((m.choose (2*k):ZMod p)*(m.choose k:ZMod p)^2)*((2*k+1:ℕ):ZMod p):=by rw[h2m];push_cast;ring
 ·rw[u19,u19,Nat.choose_eq_zero_of_lt (by omega:m < 2*(k+1)),Nat.choose_eq_zero_of_lt (by omega:m < 2*k)]
  simp
lemma u71 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
  u74 (u29 p m)=0:=by
 set F:=u29 p m
 have hexp:u74 F =
   Polynomial.C 32*(X^2*derivative (derivative (derivative F))) -
   Polynomial.C 32*(X^3*derivative (derivative (derivative F)))+Polynomial.C 96*(X*derivative (derivative F)) -
   Polynomial.C 144*(X^2*derivative (derivative F))+Polynomial.C 32*derivative F -
   Polynomial.C 102*(X*derivative F) -
   Polynomial.C 3*F:=by
  simp only[u74,map_ofNat];ring
 rw[hexp]
 ext k
 simp only[Polynomial.coeff_sub,Polynomial.coeff_add,coeff_C_mul,Polynomial.coeff_zero]
 have h1:(X^2*derivative (derivative (derivative F))).coeff k =
   (k:ZMod p)*((k:ZMod p) - 1)*((k+1:ℕ):ZMod p)*F.coeff (k+1):=by
  cases k with
  | zero=>simp[coeff_X_pow_mul']
  | succ n =>
   cases n with
   | zero=>simp[coeff_X_pow_mul']
   | succ r =>
    rw[coeff_X_pow_mul',if_pos (by omega),show r+1+1 - 2=r by omega,coeff_derivative,coeff_derivative,coeff_derivative]
    push_cast;ring
 have h2:(X^3*derivative (derivative (derivative F))).coeff k =
   (k:ZMod p)*((k:ZMod p) - 1)*((k:ZMod p) - 2)*F.coeff k:=by
  cases k with
  | zero=>simp[coeff_X_pow_mul']
  | succ n =>
   cases n with
   | zero=>simp[coeff_X_pow_mul']
   | succ r =>
    cases r with
    | zero=>simp[coeff_X_pow_mul']
    | succ s =>
     rw[coeff_X_pow_mul',if_pos (by omega),show s+1+1+1 - 3=s by omega,coeff_derivative,coeff_derivative,coeff_derivative]
     push_cast;ring
 have h3:(X*derivative (derivative F)).coeff k =
   (k:ZMod p)*((k+1:ℕ):ZMod p)*F.coeff (k+1):=by
  cases k with
  | zero=>simp
  | succ n=>rw[coeff_X_mul,coeff_derivative,coeff_derivative];push_cast;ring
 have h4:(X^2*derivative (derivative F)).coeff k =
   (k:ZMod p)*((k:ZMod p) - 1)*F.coeff k:=by
  cases k with
  | zero=>simp[coeff_X_pow_mul']
  | succ n =>
   cases n with
   | zero=>simp[coeff_X_pow_mul']
   | succ r =>
    rw[coeff_X_pow_mul',if_pos (by omega),show r+1+1 - 2=r by omega,coeff_derivative,coeff_derivative]
    push_cast;ring
 have h5:(derivative F).coeff k=((k+1:ℕ):ZMod p)*F.coeff (k+1):=by
  rw[coeff_derivative];push_cast;ring
 have h6:(X*derivative F).coeff k=(k:ZMod p)*F.coeff k:=by
  cases k with
  | zero=>simp
  | succ n=>rw[coeff_X_mul,coeff_derivative];push_cast;ring
 rw[h1,h2,h3,h4,h5,h6]
 have hrec:=u69 p m hm k
 change 32*((k+1:ℕ):ZMod p)^3*F.coeff (k+1) =
  (32*(k:ZMod p)^3+48*(k:ZMod p)^2+22*(k:ZMod p)+3)*F.coeff k at hrec
 push_cast at hrec ⊢
 linear_combination hrec
lemma u64 {R:Type} [CommRing R] (F:Pl R) :
  u52 (F.comp (4*X*(1 - X))) =
   2*(1 - 2*X)*(u74 F).comp (4*X*(1 - X)):=by
 set u:Pl R:=4*X*(1 - X)
 have hu1:derivative u=4*(1 - 2*X):=by
  dsimp[u]
  simp only[derivative_mul,derivative_sub,derivative_one,derivative_X,derivative_ofNat]
  ring
 have hu2:derivative (derivative u)=-8:=by
  rw[hu1]
  simp only[derivative_mul,derivative_sub,derivative_one,derivative_X,derivative_ofNat]
  ring
 have hd1:derivative (F.comp u)=(derivative F).comp u*(4*(1 - 2*X)):=by
  rw[derivative_comp,hu1];ring
 have hd2:derivative (derivative (F.comp u)) =
   (derivative (derivative F)).comp u*(4*(1 - 2*X))^2+(derivative F).comp u*(-8):=by
  rw[hd1,derivative_mul,derivative_comp,hu1,← hu1,hu2];ring
 have hd3:derivative (derivative (derivative (F.comp u))) =
   (derivative (derivative (derivative F))).comp u*(4*(1 - 2*X))^3+3*(derivative (derivative F)).comp u*(4*(1 - 2*X))*(-8):=by
  rw[hd2,derivative_add,derivative_mul,derivative_mul,derivative_comp,derivative_comp,derivative_pow,derivative_neg,derivative_ofNat]
  have hdu:derivative (4*(1 - 2*X):Pl R)=-8:=by rw[← hu1,hu2]
  rw[hdu,hu1]
  simp only[map_natCast,Nat.cast_ofNat,zero_mul,mul_zero,zero_add,add_zero,Nat.add_sub_cancel,pow_one,neg_zero]
  rw[show (Polynomial.C (2:R):Pl R)=2 from map_ofNat Polynomial.C 2]
  ring
 rw[u52,hd3,hd2,hd1,u74]
 simp only[sub_comp,add_comp,mul_comp,pow_comp,X_comp,one_comp,ofNat_comp]
 dsimp[u];ring
lemma u56 (p m:ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
  (u29 p m).comp (4*X*(1 - X))=(u25 p m)^2:=by
 set D:Pl (ZMod p):=(u29 p m).comp (4*X*(1 - X)) - (u25 p m)^2
 have hL3:u52 D=0:=by
  have hL3_sub:∀ P Q:Pl (ZMod p),u52 (P - Q)=u52 P - u52 Q:=by
   intro P Q;simp only[u52,derivative_sub];ring
  rw[hL3_sub,u64,u71 p m hm,zero_comp,mul_zero,u53 _ (u70 p m hm),sub_self]
 have hdegD:D.natDegree≤ m:=by
  have h1:((u29 p m).comp (4*X*(1 - X))).natDegree≤ m:=by
   calc
    ((u29 p m).comp (4*X*(1 - X))).natDegree
     ≤ (u29 p m).natDegree*(4*X*(1 - X):Pl (ZMod p)).natDegree:=natDegree_comp_le
    _≤ (m / 2)*2:=by
      apply Nat.mul_le_mul (u47 p m)
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>?_
      rw[show (4*X*(1 - X):Pl (ZMod p))=Polynomial.C 4*X - Polynomial.C 4*X^2 by
       simp only[map_ofNat];ring]
      simp only[Polynomial.coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow,if_neg (by omega : 1≠n),if_neg (by omega:n≠2),mul_zero,sub_zero]
    _≤ m:=by omega
  have h2:((u25 p m)^2).natDegree≤ m:=by
   calc
    ((u25 p m)^2).natDegree≤ 2*(u25 p m).natDegree:=natDegree_pow_le
    _≤ 2*(m / 2):=Nat.mul_le_mul_left 2 (u46 p m)
    _≤ m:=by omega
  exact le_trans (natDegree_sub_le _ _) (max_le h1 h2)
 have hD0:D.coeff 0=0:=by
  dsimp[D]
  rw[Polynomial.coeff_sub,Polynomial.coeff_zero_eq_eval_zero,eval_comp,eval_mul,eval_mul,eval_ofNat,eval_X,eval_sub,eval_one,mul_zero,zero_mul,← Polynomial.coeff_zero_eq_eval_zero,u19,Polynomial.coeff_zero_eq_eval_zero,eval_pow,← Polynomial.coeff_zero_eq_eval_zero,u31]
  simp
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h16ne:(16:ZMod p)≠0:=by
  rw[show (16:ZMod p)=2^4 by norm_num];exact pow_ne_zero 4 h2ne
 have hcoeff_zero:∀ n:ℕ,D.coeff n=0:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
   by_cases hn0:n=0
   ·subst hn0;exact hD0
   by_cases hnm:m < n
   ·exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegD hnm)
   have hL3_exp:u52 D =
     Polynomial.C 16*(X^2*derivative (derivative (derivative D))) -
     Polynomial.C 32*(X^3*derivative (derivative (derivative D)))+Polynomial.C 16*(X^4*derivative (derivative (derivative D)))+Polynomial.C 48*(X*derivative (derivative D)) -
     Polynomial.C 144*(X^2*derivative (derivative D))+Polynomial.C 96*(X^3*derivative (derivative D))+Polynomial.C 16*derivative D -
     Polynomial.C 108*(X*derivative D)+Polynomial.C 108*(X^2*derivative D) -
     Polynomial.C 6*D+Polynomial.C 12*(X*D):=by
    simp only[u52,map_ofNat];ring
   have hc0:(u52 D).coeff (n - 1)=0:=by rw[hL3,Polynomial.coeff_zero]
   rw[hL3_exp] at hc0
   simp only[Polynomial.coeff_add,Polynomial.coeff_sub,coeff_C_mul] at hc0
   have hk_lt:∀ j < n,D.coeff j=0:=ih
   have h_d0:D.coeff (n - 1)=0:=hk_lt (n - 1) (by omega)
   have h_Xd0:(X*D).coeff (n - 1)=0:=by
    cases h:n - 1 with
    | zero=>simp
    | succ r=>rw[coeff_X_mul];exact hk_lt r (by omega)
   have h_Xd1:(X*derivative D).coeff (n - 1)=0:=by
    cases h:n - 1 with
    | zero=>simp
    | succ r=>rw[coeff_X_mul,coeff_derivative,hk_lt (r+1) (by omega),zero_mul]
   have h_X2d1:(X^2*derivative D).coeff (n - 1)=0:=by
    rw[coeff_X_pow_mul']
    split_ifs with hle
    ·rw[coeff_derivative,hk_lt (n - 1 - 2+1) (by omega),zero_mul]
    ·rfl
   have h_X2d2:(X^2*derivative (derivative D)).coeff (n - 1)=0:=by
    rw[coeff_X_pow_mul']
    split_ifs with hle
    ·rw[coeff_derivative,coeff_derivative,hk_lt (n - 1 - 2+1+1) (by omega),zero_mul,zero_mul]
    ·rfl
   have h_X3d2:(X^3*derivative (derivative D)).coeff (n - 1)=0:=by
    rw[coeff_X_pow_mul']
    split_ifs with hle
    ·rw[coeff_derivative,coeff_derivative,hk_lt (n - 1 - 3+1+1) (by omega),zero_mul,zero_mul]
    ·rfl
   have h_X3d3:(X^3*derivative (derivative (derivative D))).coeff (n - 1)=0:=by
    rw[coeff_X_pow_mul']
    split_ifs with hle
    ·rw[coeff_derivative,coeff_derivative,coeff_derivative,hk_lt (n - 1 - 3+1+1+1) (by omega),zero_mul,zero_mul,zero_mul]
    ·rfl
   have h_X4d3:(X^4*derivative (derivative (derivative D))).coeff (n - 1)=0:=by
    rw[coeff_X_pow_mul']
    split_ifs with hle
    ·rw[coeff_derivative,coeff_derivative,coeff_derivative,hk_lt (n - 1 - 4+1+1+1) (by omega),zero_mul,zero_mul,zero_mul]
    ·rfl
   have h_d1:(derivative D).coeff (n - 1)=(n:ZMod p)*D.coeff n:=by
    rw[coeff_derivative,show n - 1+1=n by omega,show (n:ZMod p)=((n - 1:ℕ):ZMod p)+1 by
      rw[← Nat.cast_add_one,Nat.sub_add_cancel (by omega)]]
    ring
   have h_Xd2:(X*derivative (derivative D)).coeff (n - 1) =
     (n:ZMod p)*((n:ZMod p) - 1)*D.coeff n:=by
    cases hn1:n - 1 with
    | zero =>
     have hn1':n=1:=by omega
     subst hn1';simp
    | succ r =>
     have hr:r+2=n:=by omega
     rw[coeff_X_mul,coeff_derivative,coeff_derivative,show r+1+1=n by omega]
     have hcast:(n:ZMod p)=(r:ZMod p)+2:=by rw[← hr];push_cast;ring
     push_cast;rw[hcast];ring
   have h_X2d3:(X^2*derivative (derivative (derivative D))).coeff (n - 1) =
     (n:ZMod p)*((n:ZMod p) - 1)*((n:ZMod p) - 2)*D.coeff n:=by
    rw[coeff_X_pow_mul']
    split_ifs with hle
    ·rw[coeff_derivative,coeff_derivative,coeff_derivative,show n - 1 - 2+1+1+1=n by omega]
     have hcast:(n:ZMod p)=((n - 1 - 2:ℕ):ZMod p)+3:=by
      rw[show n=(n - 1 - 2)+3 by omega];push_cast;ring
     push_cast;rw[hcast];ring
    ·have hn12:n=1∨n=2:=by omega
     rcases hn12 with rfl | rfl<;>simp
   rw[h_d0,h_Xd0,h_Xd1,h_X2d1,h_X2d2,h_X3d2,h_X3d3,h_X4d3,h_d1,h_Xd2,h_X2d3] at hc0
   have hfinal:(16*(n:ZMod p)^3)*D.coeff n=0:=by linear_combination hc0
   have hn_ne:(n:ZMod p)≠0:=by
    intro h0
    have hdvd:p∣n:=(ZMod.natCast_eq_zero_iff n p).mp h0
    have:=Nat.le_of_dvd (by omega) hdvd
    omega
   exact (mul_eq_zero.mp hfinal).resolve_left (mul_ne_zero h16ne (pow_ne_zero 3 hn_ne))
 exact sub_eq_zero.mp (Polynomial.ext hcoeff_zero)
lemma u55 {K:Type} [Field K] {p m:ℕ} [Fact p.Prime] (hm : 2*m+1=p)
  (f:ZMod p →+* K) (B:K) :
  ((u25 p m).map f).eval (B*(4:K)⁻¹) =
   ((X^2+4*X+Polynomial.C B)^m).coeff m:=by
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h4ne:(4:ZMod p)≠0:=by rw[show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h2ne h2ne
 have h4m:(4:ZMod p)^m=1:=by
  rw[show (4:ZMod p)=2^2 by norm_num,← pow_mul,show 2*m=p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one h2ne
 have h4neK:(4:K)≠0:=by
  intro h0;exact h4ne ((f.injective) (by rw[map_ofNat,map_zero];exact h0))
 have h4mK:(4:K)^m=1:=by
  have:=congrArg f h4m
  rw[map_pow,map_ofNat,map_one] at this;exact this
 have h4invK:f (4:ZMod p)⁻¹=(4:K)⁻¹:=by
  apply mul_left_cancel₀ h4neK
  rw[mul_inv_cancel₀ h4neK,← map_ofNat f 4,← map_mul,mul_inv_cancel₀ h4ne,map_one]
 have hRHS:((X^2+4*X+Polynomial.C B)^m).coeff m =
   ∑ j∈range (m / 2+1),(m.choose (2*j):K)*((2*j).choose j:K)*B^j*(4:K)^(m - 2*j):=by
  rw[show X^2+4*X+Polynomial.C B=(X^2+Polynomial.C B)+4*X by ring,add_pow,finset_sum_coeff]
  have hinner:∀ r∈range (m+1),((X^2+Polynomial.C B)^r*(4*X)^(m - r)*(m.choose r:Pl K)).coeff m =
    if 2∣r then
     (m.choose r:K)*(r.choose (r / 2):K)*B^(r / 2)*(4:K)^(m - r)
    else 0:=by
   intro r hr
   rw[mem_range] at hr
   rw[add_pow,sum_mul,sum_mul,finset_sum_coeff]
   have hterm:∀ j∈range (r+1),((X^2)^j*(Polynomial.C B)^(r - j)*(r.choose j:Pl K)*(4*X)^(m - r)*(m.choose r:Pl K)).coeff m =
     if 2*j+(m - r)=m then
      (m.choose r:K)*(r.choose j:K)*B^(r - j)*(4:K)^(m - r)
     else 0:=by
    intro j _
    have heq:(X^2)^j*(Polynomial.C B)^(r - j)*(r.choose j:Pl K)*(4*X)^(m - r)*(m.choose r:Pl K) =
      Polynomial.C ((m.choose r:K)*(r.choose j:K)*B^(r - j)*(4:K)^(m - r))*X^(2*j+(m - r)):=by
     rw[← pow_mul,mul_pow,pow_add,← C_pow,show (4:Pl K)=Polynomial.C 4 by rw[map_ofNat],← C_pow,show (r.choose j:Pl K)=Polynomial.C (r.choose j:K) by rw[map_natCast],show (m.choose r:Pl K)=Polynomial.C (m.choose r:K) by rw[map_natCast]]
     simp only[map_mul];ring
    rw[heq,coeff_C_mul_X_pow]
    split_ifs with h1 h2<;>first | rfl | omega
   rw[sum_congr rfl hterm]
   by_cases h2r : 2∣r
   ·rw[if_pos h2r]
    rw[sum_eq_single (r / 2)]
    ·have h1 : 2*(r / 2)+(m - r)=m:=by omega
     have h2:r - r / 2=r / 2:=by omega
     rw[if_pos h1,h2]
    ·intro j _ hne;rw[if_neg (by omega)]
    ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
   ·rw[if_neg h2r]
    apply sum_eq_zero;intro j _;rw[if_neg (by omega)]
  rw[sum_congr rfl hinner]
  have hsub:(range (m / 2+1)).image (fun j=>2*j) ⊆ range (m+1):=by
   intro r hr;rcases mem_image.mp hr with ⟨j,hj,rfl⟩
   rw[mem_range] at hj ⊢;omega
  rw[← Finset.sum_subset hsub]
  ·rw[sum_image]
   ·apply sum_congr rfl;intro j _
    rw[if_pos ⟨j,rfl⟩,Nat.mul_div_cancel_left j (by norm_num)]
   ·intro a _ b _ h;dsimp only at h;omega
  ·intro r hr hnot
   rw[mem_range] at hr
   rw[if_neg]
   rintro ⟨j,rfl⟩
   exact hnot (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
 rw[hRHS,u25,Polynomial.map_sum,eval_finsetSum]
 apply sum_congr rfl;intro j hj
 rw[mem_range] at hj
 rw[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X]
 simp only[map_mul,map_pow,map_natCast,h4invK]
 have h4pow:(4:K)^(m - 2*j)=((4:K)⁻¹)^j*((4:K)⁻¹)^j:=by
  apply mul_right_cancel₀ (pow_ne_zero (2*j) h4neK)
  rw[← pow_add,Nat.sub_add_cancel (by omega : 2*j≤ m),h4mK]
  symm
  calc
   ((4:K)⁻¹)^j*((4:K)⁻¹)^j*(4:K)^(2*j)
    = ((4:K)⁻¹*(4:K))^(2*j):=by rw[mul_pow,← pow_add,show j+j=2*j by ring]
   _=1:=by rw[inv_mul_cancel₀ h4neK,one_pow]
 rw[h4pow,mul_pow];ring
theorem part4a_main {K:Type} [Field K] {p m:ℕ} [Fact p.Prime] (hm : 2*m+1=p)
  (hp5 : 5 < p) (f:ZMod p →+* K) {s:K} (hs:s^2=5) :
  ((((DL^m).coeff 0).coeff 0:ℤ):K) =
   (-1:K)^m*(((X^2+4*X+Polynomial.C (2 - s))^m).coeff m)^2:=by
 have hm1 : 1≤ m:=by omega
 have h2ne:(2:ZMod p)≠0:=u3 hm
 have h4ne:(4:ZMod p)≠0:=by rw[show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h2ne h2ne
 have h4neK:(4:K)≠0:=by
  intro h0;exact h4ne (f.injective (by rw[map_ofNat,map_zero];exact h0))
 have hCT_Fp:((((DL^m).coeff 0).coeff 0:ℤ):ZMod p)=(-1:ZMod p)^m*u76 p m:=by
  have h1:=u39 p m hm hm1
  have h2:=u40 p m hm hp5
  have h3:=u68 p m hm hp5
  have h4:=u72 p m hm hp5
  have h5:=u49 p m hm hm1
  have h234:(sumD p m:ZMod p) - 7=(u41 p m:ZMod p) - 1:=by
   have hint:sumD p m - 7=u41 p m - 1+chi p m (-1)*(p:ℤ):=by linarith
   have hcast:=congrArg (Int.cast (R:=ZMod p)) hint
   push_cast at hcast
   rwa [ZMod.natCast_self,mul_zero,add_zero] at hcast
  rw[h1,h234,h5]
 have hcl:=congrArg (fun P=>(P.map f).eval ((2 - s)*(4:K)⁻¹)) (u56 p m hm)
 have h4invK:f (4:ZMod p)⁻¹=(4:K)⁻¹:=by
  apply mul_left_cancel₀ h4neK
  rw[mul_inv_cancel₀ h4neK,← map_ofNat f 4,← map_mul,mul_inv_cancel₀ h4ne,map_one]
 have hLHS:(((u29 p m).comp (4*X*(1 - X))).map f).eval ((2 - s)*(4:K)⁻¹) =
   f (u76 p m):=by
  rw[Polynomial.map_comp,eval_comp]
  have harg:((4*X*(1 - X):Pl (ZMod p)).map f).eval ((2 - s)*(4:K)⁻¹) =
    -(4:K)⁻¹:=by
   rw[Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_ofNat,Polynomial.map_X,Polynomial.map_one]
   simp only[eval_mul,eval_sub,eval_ofNat,eval_X,eval_one]
   have h4i:(4:K)*(4:K)⁻¹=1:=mul_inv_cancel₀ h4neK
   apply mul_right_cancel₀ h4neK
   calc
    4*((2 - s)*(4:K)⁻¹)*(1 - (2 - s)*(4:K)⁻¹)*4
     = (4*(4:K)⁻¹)*(2 - s)*(4 - (2 - s)*(4*(4:K)⁻¹)):=by ring
    _=(2 - s)*(2+s):=by rw[h4i];ring
    _=4 - s^2:=by ring
    _=-1:=by rw[hs];ring
    _=-(4:K)⁻¹*4:=by rw[neg_mul,inv_mul_cancel₀ h4neK]
  rw[harg,u29,u76,Polynomial.map_sum,eval_finsetSum,map_sum]
  apply sum_congr rfl;intro k _
  rw[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X]
  simp only[map_mul,map_pow,map_neg,map_natCast,h4invK]
 have hRHS:(((u25 p m)^2).map f).eval ((2 - s)*(4:K)⁻¹) =
   (((X^2+4*X+Polynomial.C (2 - s))^m).coeff m)^2:=by
  rw[Polynomial.map_pow,eval_pow,u55 hm f (2 - s)]
 have hCTK:=congrArg f hCT_Fp
 simp only[map_intCast,map_mul,map_pow,map_neg,map_one] at hCTK
 rw[hCTK,← hLHS,hcl,hRHS]
end ClausenModP
end MO491655H2_C1

namespace MO491655H2_C2
open Finset
open scoped BigOperators
open PowerSeries (C X subst coeff constantCoeff derivative HasSubst substAlgHom
 coeff_zero_eq_constantCoeff coe_substAlgHom coeff_mk coeff_C_mul coeff_map coeff_derivative
 coeff_mul coeff_X_pow coeff_X_pow_mul' constantCoeff_X constantCoeff_C subst_comp_subst_apply
 substAlgHom_X derivative_subst derivative_pow derivative_C derivative_X isUnit_iff_constantCoeff
 map_C map_X map_injective coeff_succ_X_mul constantCoeff_subst_eq_zero coeff_subst_X_pow
 subst_zero_of_constantCoeff_zero subst_X)
private lemma hsZ0 {R:Type}[CommRing R]{g:PS R}(h:constantCoeff g=0):HasSubst g:=HasSubst.of_constantCoeff_zero' h
private lemma czZ0 {R:Type}[Semiring R]:⇑(coeff (R:=R) 0)=⇑(constantCoeff (R:=R)):=coeff_zero_eq_constantCoeff
private lemma csZ0 {R:Type}[CommRing R]{g:PS R}(hg:HasSubst g):⇑(substAlgHom (R:=R) hg)=subst g:=coe_substAlgHom hg
section Rings
lemma v95 {q:ℚ} {a:ℤ} {b:ℕ} (hb:b≠0) (h:q=(a:ℚ) / (b:ℚ)) :
  q.den∣b:=by
 have hq:(q.num:ℚ) / (q.den:ℚ)=(a:ℚ) / (b:ℚ):=by rw[Rat.num_div_den,h]
 have hd:(q.den:ℚ)≠0:=Nat.cast_ne_zero.mpr q.den_nz
 have hb':(b:ℚ)≠0:=Nat.cast_ne_zero.mpr hb
 have hmulQ:(q.num:ℚ)*(b:ℚ)=(a:ℚ)*(q.den:ℚ):=by field_simp at hq;linarith
 have hmulZ:q.num*(b:ℤ)=a*(q.den:ℤ):=by exact_mod_cast hmulQ
 have hmulN:q.num.natAbs*b=a.natAbs*q.den:=by
  have:=congrArg Int.natAbs hmulZ
  simpa [Int.natAbs_mul] using this
 have hdvd:q.den∣q.num.natAbs*b:=⟨a.natAbs,by linarith⟩
 exact q.reduced.symm.dvd_of_dvd_mul_left hdvd
def IntLoc (p:ℕ) [Fact p.Prime]:Subring ℚ where
 carrier:={q:ℚ | ¬ p∣q.den}
 zero_mem':=by
  change ¬ p∣(0:ℚ).den
  rw[Rat.zero_den];exact (Fact.out:p.Prime).not_dvd_one
 one_mem':=by
  change ¬ p∣(1:ℚ).den
  rw[Rat.one_den];exact (Fact.out:p.Prime).not_dvd_one
 neg_mem':=by intro q hq;simpa [Rat.neg_den] using hq
 add_mem':=by
  intro a b ha hb h
  rcases (Fact.out:p.Prime).dvd_mul.mp (dvd_trans h (Rat.add_den_dvd a b)) with h1 | h2
  ·exact ha h1
  ·exact hb h2
 mul_mem':=by
  intro a b ha hb h
  rcases (Fact.out:p.Prime).dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd a b)) with h1 | h2
  ·exact ha h1
  ·exact hb h2
lemma v32 (p:ℕ) [Fact p.Prime] (q:IntLoc p) :
  ((q:ℚ).den:ZMod p)≠0 :=
 fun h0=>q.2 ((ZMod.natCast_eq_zero_iff (q:ℚ).den p).mp h0)
def v92 (p:ℕ) [Fact p.Prime]:IntLoc p →+* ZMod p where
 toFun q:=((q:ℚ).num:ZMod p)*((q:ℚ).den:ZMod p)⁻¹
 map_one':=by simp
 map_zero':=by simp
 map_mul' a b:=by
  have ha:=v32 p a
  have hb:=v32 p b
  have hab:=v32 p (a*b)
  have hq:((a*b:IntLoc p):ℚ).num*((a:ℚ).den*(b:ℚ).den:ℤ) =
    ((a:ℚ).num*(b:ℚ).num)*((a*b:IntLoc p):ℚ).den:=by
   have ha':((a:ℚ).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (a:ℚ).den_nz
   have hb':((b:ℚ).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (b:ℚ).den_nz
   have hab':(((a*b:IntLoc p):ℚ).den:ℚ)≠0:=Nat.cast_ne_zero.mpr ((a*b:IntLoc p):ℚ).den_nz
   have hrat:(((a*b:IntLoc p):ℚ).num:ℚ) / (((a*b:IntLoc p):ℚ).den:ℚ) =
     ((a:ℚ).num:ℚ) / ((a:ℚ).den:ℚ)*(((b:ℚ).num:ℚ) / ((b:ℚ).den:ℚ)):=by
    rw[Rat.num_div_den,Rat.num_div_den,Rat.num_div_den];rfl
   have hmul:(((a*b:IntLoc p):ℚ).num:ℚ)*(((a:ℚ).den:ℚ)*((b:ℚ).den:ℚ)) =
     (((a:ℚ).num:ℚ)*((b:ℚ).num:ℚ))*(((a*b:IntLoc p):ℚ).den:ℚ):=by
    field_simp at hrat;linarith
   exact_mod_cast hmul
  have hZ:(((a*b:IntLoc p):ℚ).num:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p)) =
    (((a:ℚ).num:ZMod p)*((b:ℚ).num:ZMod p))*(((a*b:IntLoc p):ℚ).den:ZMod p):=by
   have:=congrArg (Int.cast (R:=ZMod p)) hq
   simpa using this
  apply mul_right_cancel₀ (mul_ne_zero hab (mul_ne_zero ha hb))
  have hai:=inv_mul_cancel₀ ha
  have hbi:=inv_mul_cancel₀ hb
  have habi:=inv_mul_cancel₀ hab
  calc
   ((((a*b:IntLoc p):ℚ).num:ZMod p)*(((a*b:IntLoc p):ℚ).den:ZMod p)⁻¹)*((((a*b:IntLoc p):ℚ).den:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p)))
    = (((a*b:IntLoc p):ℚ).num:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p))*((((a*b:IntLoc p):ℚ).den:ZMod p)⁻¹*(((a*b:IntLoc p):ℚ).den:ZMod p)):=by ring
   _=(((a:ℚ).num:ZMod p)*((b:ℚ).num:ZMod p))*(((a*b:IntLoc p):ℚ).den:ZMod p):=by
     rw[habi,mul_one,hZ]
   _=(((a:ℚ).num:ZMod p)*((a:ℚ).den:ZMod p)⁻¹*(((b:ℚ).num:ZMod p)*((b:ℚ).den:ZMod p)⁻¹))*((((a*b:IntLoc p):ℚ).den:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p))):=by
     calc
      (((a:ℚ).num:ZMod p)*((b:ℚ).num:ZMod p))*(((a*b:IntLoc p):ℚ).den:ZMod p)
       = (((a:ℚ).num:ZMod p)*((b:ℚ).num:ZMod p))*(((a*b:IntLoc p):ℚ).den:ZMod p)*((((a:ℚ).den:ZMod p)⁻¹*((a:ℚ).den:ZMod p))*(((b:ℚ).den:ZMod p)⁻¹*((b:ℚ).den:ZMod p))):=by rw[hai,hbi];ring
      _=_:=by ring
 map_add' a b:=by
  have ha:=v32 p a
  have hb:=v32 p b
  have hab:=v32 p (a+b)
  have hq:((a+b:IntLoc p):ℚ).num*((a:ℚ).den*(b:ℚ).den:ℤ) =
    ((a:ℚ).num*(b:ℚ).den+(b:ℚ).num*(a:ℚ).den)*((a+b:IntLoc p):ℚ).den:=by
   have ha':((a:ℚ).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (a:ℚ).den_nz
   have hb':((b:ℚ).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (b:ℚ).den_nz
   have hab':(((a+b:IntLoc p):ℚ).den:ℚ)≠0:=Nat.cast_ne_zero.mpr ((a+b:IntLoc p):ℚ).den_nz
   have hrat:(((a+b:IntLoc p):ℚ).num:ℚ) / (((a+b:IntLoc p):ℚ).den:ℚ) =
     ((a:ℚ).num:ℚ) / ((a:ℚ).den:ℚ)+((b:ℚ).num:ℚ) / ((b:ℚ).den:ℚ):=by
    rw[Rat.num_div_den,Rat.num_div_den,Rat.num_div_den];rfl
   have hmul:(((a+b:IntLoc p):ℚ).num:ℚ)*(((a:ℚ).den:ℚ)*((b:ℚ).den:ℚ)) =
     (((a:ℚ).num:ℚ)*((b:ℚ).den:ℚ)+((b:ℚ).num:ℚ)*((a:ℚ).den:ℚ))*(((a+b:IntLoc p):ℚ).den:ℚ):=by
    field_simp at hrat;linarith
   exact_mod_cast hmul
  have hZ:(((a+b:IntLoc p):ℚ).num:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p)) =
    (((a:ℚ).num:ZMod p)*((b:ℚ).den:ZMod p)+((b:ℚ).num:ZMod p)*((a:ℚ).den:ZMod p))*(((a+b:IntLoc p):ℚ).den:ZMod p):=by
   have:=congrArg (Int.cast (R:=ZMod p)) hq
   simpa using this
  apply mul_right_cancel₀ (mul_ne_zero hab (mul_ne_zero ha hb))
  have hai:=inv_mul_cancel₀ ha
  have hbi:=inv_mul_cancel₀ hb
  have habi:=inv_mul_cancel₀ hab
  calc
   ((((a+b:IntLoc p):ℚ).num:ZMod p)*(((a+b:IntLoc p):ℚ).den:ZMod p)⁻¹)*((((a+b:IntLoc p):ℚ).den:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p)))
    = (((a+b:IntLoc p):ℚ).num:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p))*((((a+b:IntLoc p):ℚ).den:ZMod p)⁻¹*(((a+b:IntLoc p):ℚ).den:ZMod p)):=by ring
   _=(((a:ℚ).num:ZMod p)*((b:ℚ).den:ZMod p)+((b:ℚ).num:ZMod p)*((a:ℚ).den:ZMod p))*(((a+b:IntLoc p):ℚ).den:ZMod p):=by rw[habi,mul_one,hZ]
   _=(((a:ℚ).num:ZMod p)*((a:ℚ).den:ZMod p)⁻¹+((b:ℚ).num:ZMod p)*((b:ℚ).den:ZMod p)⁻¹)*((((a+b:IntLoc p):ℚ).den:ZMod p)*(((a:ℚ).den:ZMod p)*((b:ℚ).den:ZMod p))):=by
     calc
      (((a:ℚ).num:ZMod p)*((b:ℚ).den:ZMod p)+((b:ℚ).num:ZMod p)*((a:ℚ).den:ZMod p))*(((a+b:IntLoc p):ℚ).den:ZMod p)
       = (((a:ℚ).num:ZMod p)*((b:ℚ).den:ZMod p)*(((a:ℚ).den:ZMod p)⁻¹*((a:ℚ).den:ZMod p))+((b:ℚ).num:ZMod p)*((a:ℚ).den:ZMod p)*(((b:ℚ).den:ZMod p)⁻¹*((b:ℚ).den:ZMod p)))*(((a+b:IntLoc p):ℚ).den:ZMod p):=by rw[hai,hbi];ring
      _=_:=by ring
lemma v143 {p:ℕ} [Fact p.Prime] {n:ℕ} (hn : ¬ p∣n) :
  ((n:ℚ)⁻¹)∈IntLoc p:=by
 change ¬ p∣((n:ℚ)⁻¹).den
 have hn0:n≠0:=fun h=>hn (by simp[h])
 have hden:((n:ℚ)⁻¹).den∣n :=
  v95 (a:=1) hn0 (by simp[div_eq_mul_inv])
 intro hd;exact hn (dvd_trans hd hden)
lemma intLoc_div_p {p:ℕ} [Fact p.Prime] {q:IntLoc p}
  (hq:v92 p q=0) :
  ∃ r:IntLoc p,q=(p:IntLoc p)*r:=by
 have hd:=v32 p q
 have hnum0:((q:ℚ).num:ZMod p)=0 :=
  (mul_eq_zero.mp hq).resolve_right (inv_ne_zero hd)
 obtain ⟨k,hk⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum0
 have hmem:((k:ℚ) / ((q:ℚ).den:ℚ))∈IntLoc p:=by
  change ¬ p∣((k:ℚ) / ((q:ℚ).den:ℚ)).den
  have hden:=v95 (q:ℚ).den_nz (rfl:(k:ℚ) / ((q:ℚ).den:ℚ)=_)
  intro hdiv;exact q.2 (dvd_trans hdiv hden)
 refine ⟨⟨(k:ℚ) / ((q:ℚ).den:ℚ),hmem⟩,?_⟩
 apply Subtype.ext
 change (q:ℚ)=(p:ℚ)*((k:ℚ) / ((q:ℚ).den:ℚ))
 conv_lhs=>rw[← Rat.num_div_den (q:ℚ),hk]
 push_cast;ring
structure Q4 (R:Type) where
 a:R
 b:R
 c:R
 d:R
 deriving DecidableEq
namespace Q4
lemma ext' {R:Type} {x y:Q4 R} (ha:x.a=y.a) (hb:x.b=y.b) (hc:x.c=y.c) (hd:x.d=y.d):x=y:=by
 cases x;cases y;congr
def add {R:Type} [Add R] (x y:Q4 R):Q4 R :=
 ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def neg {R:Type} [Neg R] (x:Q4 R):Q4 R :=
 ⟨-x.a,-x.b,-x.c,-x.d⟩
def sub {R:Type} [Sub R] (x y:Q4 R):Q4 R :=
 ⟨x.a - y.a,x.b - y.b,x.c - y.c,x.d - y.d⟩
def zero {R:Type} [Zero R]:Q4 R:=⟨0,0,0,0⟩
def one {R:Type} [Zero R] [One R]:Q4 R:=⟨1,0,0,0⟩
def mul {R:Type} [CommRing R] (x y:Q4 R):Q4 R :=
 ⟨x.a*y.a+5*x.b*y.b - 5*x.c*y.c - 25*x.d*y.d,x.a*y.b+x.b*y.a - 5*x.c*y.d - 5*x.d*y.c,x.a*y.c+x.c*y.a+5*x.b*y.d+5*x.d*y.b,x.a*y.d+x.d*y.a+x.b*y.c+x.c*y.b⟩
instance instZero {R:Type} [Zero R]:Zero (Q4 R):=⟨⟨0,0,0,0⟩⟩
instance instOne {R:Type} [Zero R] [One R]:One (Q4 R):=⟨⟨1,0,0,0⟩⟩
instance instAdd {R:Type} [Add R]:Add (Q4 R):=⟨add⟩
instance instNeg {R:Type} [Neg R]:Neg (Q4 R):=⟨neg⟩
instance instSub {R:Type} [Sub R]:Sub (Q4 R):=⟨sub⟩
instance instMul {R:Type} [CommRing R]:Mul (Q4 R):=⟨mul⟩
@[simp] lemma zero_a {R:Type} [Zero R]:(0:Q4 R).a=0:=rfl
@[simp] lemma zero_b {R:Type} [Zero R]:(0:Q4 R).b=0:=rfl
@[simp] lemma zero_c {R:Type} [Zero R]:(0:Q4 R).c=0:=rfl
@[simp] lemma zero_d {R:Type} [Zero R]:(0:Q4 R).d=0:=rfl
@[simp] lemma one_a {R:Type} [Zero R] [One R]:(1:Q4 R).a=1:=rfl
@[simp] lemma one_b {R:Type} [Zero R] [One R]:(1:Q4 R).b=0:=rfl
@[simp] lemma one_c {R:Type} [Zero R] [One R]:(1:Q4 R).c=0:=rfl
@[simp] lemma one_d {R:Type} [Zero R] [One R]:(1:Q4 R).d=0:=rfl
@[simp] lemma add_a {R:Type} [Add R] (x y:Q4 R):(x+y).a=x.a+y.a:=rfl
@[simp] lemma add_b {R:Type} [Add R] (x y:Q4 R):(x+y).b=x.b+y.b:=rfl
@[simp] lemma add_c {R:Type} [Add R] (x y:Q4 R):(x+y).c=x.c+y.c:=rfl
@[simp] lemma add_d {R:Type} [Add R] (x y:Q4 R):(x+y).d=x.d+y.d:=rfl
@[simp] lemma neg_a {R:Type} [Neg R] (x:Q4 R):(-x).a=-x.a:=rfl
@[simp] lemma neg_b {R:Type} [Neg R] (x:Q4 R):(-x).b=-x.b:=rfl
@[simp] lemma neg_c {R:Type} [Neg R] (x:Q4 R):(-x).c=-x.c:=rfl
@[simp] lemma neg_d {R:Type} [Neg R] (x:Q4 R):(-x).d=-x.d:=rfl
@[simp] lemma sub_a {R:Type} [Sub R] (x y:Q4 R):(x - y).a=x.a - y.a:=rfl
@[simp] lemma sub_b {R:Type} [Sub R] (x y:Q4 R):(x - y).b=x.b - y.b:=rfl
@[simp] lemma sub_c {R:Type} [Sub R] (x y:Q4 R):(x - y).c=x.c - y.c:=rfl
@[simp] lemma sub_d {R:Type} [Sub R] (x y:Q4 R):(x - y).d=x.d - y.d:=rfl
@[simp] lemma mul_a {R:Type} [CommRing R] (x y:Q4 R) :
  (x*y).a=x.a*y.a+5*x.b*y.b - 5*x.c*y.c - 25*x.d*y.d:=rfl
@[simp] lemma mul_b {R:Type} [CommRing R] (x y:Q4 R) :
  (x*y).b=x.a*y.b+x.b*y.a - 5*x.c*y.d - 5*x.d*y.c:=rfl
@[simp] lemma mul_c {R:Type} [CommRing R] (x y:Q4 R) :
  (x*y).c=x.a*y.c+x.c*y.a+5*x.b*y.d+5*x.d*y.b:=rfl
@[simp] lemma mul_d {R:Type} [CommRing R] (x y:Q4 R) :
  (x*y).d=x.a*y.d+x.d*y.a+x.b*y.c+x.c*y.b:=rfl
instance instNatCast {R:Type} [CommRing R]:NatCast (Q4 R):=⟨fun n=>⟨n,0,0,0⟩⟩
instance instIntCast {R:Type} [CommRing R]:IntCast (Q4 R):=⟨fun n=>⟨n,0,0,0⟩⟩
@[simp] lemma natCast_a {R:Type} [CommRing R] (n:ℕ):(n:Q4 R).a=n:=rfl
@[simp] lemma natCast_b {R:Type} [CommRing R] (n:ℕ):(n:Q4 R).b=0:=rfl
@[simp] lemma natCast_c {R:Type} [CommRing R] (n:ℕ):(n:Q4 R).c=0:=rfl
@[simp] lemma natCast_d {R:Type} [CommRing R] (n:ℕ):(n:Q4 R).d=0:=rfl
@[simp] lemma intCast_a {R:Type} [CommRing R] (n:ℤ):(n:Q4 R).a=n:=rfl
@[simp] lemma intCast_b {R:Type} [CommRing R] (n:ℤ):(n:Q4 R).b=0:=rfl
@[simp] lemma intCast_c {R:Type} [CommRing R] (n:ℤ):(n:Q4 R).c=0:=rfl
@[simp] lemma intCast_d {R:Type} [CommRing R] (n:ℤ):(n:Q4 R).d=0:=rfl
instance instCommRing {R:Type} [CommRing R]:CommRing (Q4 R) where
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 npow:=npowRec
 natCast:=Nat.cast
 intCast:=Int.cast
 add_assoc x y z:=by apply ext'<;>simp<;>ring
 zero_add x:=by apply ext'<;>simp
 add_zero x:=by apply ext'<;>simp
 add_comm x y:=by apply ext'<;>simp<;>ring
 neg_add_cancel x:=by apply ext'<;>simp
 sub_eq_add_neg x y:=by apply ext'<;>simp[sub_eq_add_neg]
 mul_assoc x y z:=by apply ext'<;>simp<;>ring
 one_mul x:=by apply ext'<;>simp
 mul_one x:=by apply ext'<;>simp
 left_distrib x y z:=by apply ext'<;>simp<;>ring
 right_distrib x y z:=by apply ext'<;>simp<;>ring
 zero_mul x:=by apply ext'<;>simp
 mul_zero x:=by apply ext'<;>simp
 mul_comm x y:=by apply ext'<;>simp<;>ring
 natCast_zero:=by apply ext'<;>simp
 natCast_succ n:=by apply ext'<;>simp
 intCast_ofNat n:=by apply ext'<;>simp
 intCast_negSucc n:=by apply ext'<;>simp[Int.negSucc_eq]
@[simp] lemma ofNat_a {R:Type} [CommRing R] (n:ℕ) [n.AtLeastTwo] :
  (OfNat.ofNat n:Q4 R).a=OfNat.ofNat n:=rfl
@[simp] lemma ofNat_b {R:Type} [CommRing R] (n:ℕ) [n.AtLeastTwo] :
  (OfNat.ofNat n:Q4 R).b=0:=rfl
@[simp] lemma ofNat_c {R:Type} [CommRing R] (n:ℕ) [n.AtLeastTwo] :
  (OfNat.ofNat n:Q4 R).c=0:=rfl
@[simp] lemma ofNat_d {R:Type} [CommRing R] (n:ℕ) [n.AtLeastTwo] :
  (OfNat.ofNat n:Q4 R).d=0:=rfl
def ofBase {R:Type} [CommRing R]:R →+* Q4 R where
 toFun x:=⟨x,0,0,0⟩
 map_one':=rfl
 map_mul' x y:=by apply ext'<;>simp
 map_zero':=rfl
 map_add' x y:=by apply ext'<;>simp
def map {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S):Q4 R →+* Q4 S where
 toFun x:=⟨φ x.a,φ x.b,φ x.c,φ x.d⟩
 map_one':=by apply ext'<;>simp
 map_mul' x y:=by
  apply ext'<;>simp only[mul_a,mul_b,mul_c,mul_d,map_add,map_sub,map_mul,map_ofNat]
 map_zero':=by apply ext'<;>simp
 map_add' x y:=by apply ext'<;>simp
lemma map_injective {R S:Type} [CommRing R] [CommRing S] {φ:R →+* S}
  (hφ:Function.Injective φ):Function.Injective (Q4.map φ):=by
 intro x y h
 apply ext'
 ·exact hφ (congrArg Q4.a h)
 ·exact hφ (congrArg Q4.b h)
 ·exact hφ (congrArg Q4.c h)
 ·exact hφ (congrArg Q4.d h)
def sEl {R:Type} [CommRing R]:Q4 R:=⟨0,1,0,0⟩
def rEl {R:Type} [CommRing R]:Q4 R:=⟨0,0,1,0⟩
def BEl {R:Type} [CommRing R]:Q4 R:=⟨2,-1,0,0⟩
lemma sEl_sq {R:Type} [CommRing R]:(sEl:Q4 R)^2=5:=by
 rw[sq,← Nat.cast_ofNat (n:=5)]
 apply ext'<;>simp only[mul_a,mul_b,mul_c,mul_d,sEl,natCast_a,natCast_b,natCast_c,natCast_d]<;>norm_num
lemma rEl_sq {R:Type} [CommRing R]:(rEl:Q4 R)^2=-5:=by
 rw[sq,← Nat.cast_ofNat (n:=5)]
 apply ext'<;>simp only[mul_a,mul_b,mul_c,mul_d,neg_a,neg_b,neg_c,neg_d,rEl,natCast_a,natCast_b,natCast_c,natCast_d]<;>norm_num
def evalRing {R K:Type} [CommRing R] [CommRing K] (φ:R →+* K)
  (s r:K) (hs:s^2=5) (hr:r^2=-5):Q4 R →+* K where
 toFun x:=φ x.a+φ x.b*s+φ x.c*r+φ x.d*s*r
 map_one':=by simp
 map_zero':=by simp
 map_add' x y:=by simp only[add_a,add_b,add_c,add_d,map_add];ring
 map_mul' x y:=by
  simp only[mul_a,mul_b,mul_c,mul_d,map_add,map_sub,map_mul,map_ofNat]
  linear_combination
   -(φ x.b*φ y.b+φ x.d*φ y.d*r^2+(φ x.b*φ y.d+φ x.d*φ y.b)*r)*hs -
   (φ x.c*φ y.c+5*φ x.d*φ y.d+(φ x.c*φ y.d+φ x.d*φ y.c)*s)*hr
lemma rat_sq_ne_five_mul_sq {a b:ℚ} (h:a^2=5*b^2):a=0∧b=0:=by
 by_cases hb:b=0
 ·subst hb;simp at h;exact ⟨h,rfl⟩
 ·exfalso
  have hq:(a / b)^2=5:=by rw[div_pow,h];field_simp
  set q:=a / b
  have hnum:(q.num:ℚ)^2=5*(q.den:ℚ)^2:=by
   have hd:(q.den:ℚ)≠0:=Nat.cast_ne_zero.mpr q.den_nz
   have h1:((q.num:ℚ) / (q.den:ℚ))^2=5:=by rwa [Rat.num_div_den]
   field_simp at h1;linarith
  have hint:q.num.natAbs^2=5*q.den^2:=by
   have hZ:q.num^2=5*(q.den:ℤ)^2:=by exact_mod_cast hnum
   have hZ':(q.num.natAbs:ℤ)^2=5*(q.den:ℤ)^2:=by rw[Int.natAbs_sq];exact hZ
   exact_mod_cast hZ'
  have h5p:Nat.Prime 5:=by decide
  have h5n : 5∣q.num.natAbs:=h5p.dvd_of_dvd_pow ⟨q.den^2,hint⟩
  have ⟨k,hk⟩:=h5n
  have h5d : 5∣q.den:=h5p.dvd_of_dvd_pow (n:=2) ⟨k^2,by nlinarith⟩
  have h51 : 5∣1:=q.reduced ▸ Nat.dvd_gcd h5n h5d
  omega
def normRat (x:Q4 ℚ):ℚ :=
 (x.a^2+5*x.b^2+5*x.c^2+25*x.d^2)^2 -
  5*(2*x.a*x.b+10*x.c*x.d)^2
lemma normRat_eq_zero_iff (x:Q4 ℚ):normRat x=0↔x=0:=by
 constructor
 ·intro h
  have hsos:normRat x=(x.a^2 - 5*x.b^2)^2+25*(x.c^2 - 5*x.d^2)^2+10*(x.a*x.c - 5*x.b*x.d)^2+50*(x.a*x.d - x.b*x.c)^2:=by
   dsimp[normRat];ring
  rw[h] at hsos
  have h1:(x.a^2 - 5*x.b^2)^2=0:=by
   nlinarith [sq_nonneg (x.c^2 - 5*x.d^2),sq_nonneg (x.a*x.c - 5*x.b*x.d),sq_nonneg (x.a*x.d - x.b*x.c)]
  have h2:(x.c^2 - 5*x.d^2)^2=0:=by
   nlinarith [sq_nonneg (x.a^2 - 5*x.b^2),sq_nonneg (x.a*x.c - 5*x.b*x.d),sq_nonneg (x.a*x.d - x.b*x.c)]
  have ⟨ha,hb⟩:=rat_sq_ne_five_mul_sq (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
  have ⟨hc,hd⟩:=rat_sq_ne_five_mul_sq (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))
  apply ext'<;>simp[ha,hb,hc,hd]
 ·rintro rfl;dsimp[normRat];norm_num
def invRat (x:Q4 ℚ):Q4 ℚ :=
 let n:=normRat x
 let u0:=x.a^2+5*x.b^2+5*x.c^2+25*x.d^2
 let u1:=2*x.a*x.b+10*x.c*x.d
 Q4.mul ⟨u0 / n,-u1 / n,0,0⟩ ⟨x.a,x.b,-x.c,-x.d⟩
instance instFieldRat:Field (Q4 ℚ) where
 inv:=invRat
 inv_zero:=by
  apply ext'<;>dsimp[invRat,normRat,Q4.mul]<;>norm_num
 mul_inv_cancel x hx:=by
  have hn:normRat x≠0:=fun h=>hx ((normRat_eq_zero_iff x).mp h)
  have hinv_n:(normRat x)⁻¹*normRat x=1:=inv_mul_cancel₀ hn
  have hmul_a:(x*invRat x).a*normRat x=normRat x:=by
   simp only[mul_a,invRat,Q4.mul]
   set N:=normRat x
   have h2:(x.a*((x.a^2+5*x.b^2+5*x.c^2+25*x.d^2) / N*x.a+5*(-(2*x.a*x.b+10*x.c*x.d) / N)*x.b)+5*x.b*((x.a^2+5*x.b^2+5*x.c^2+25*x.d^2) / N*x.b+(-(2*x.a*x.b+10*x.c*x.d) / N)*x.a) -
     5*x.c*((x.a^2+5*x.b^2+5*x.c^2+25*x.d^2) / N*(-x.c)+5*(-(2*x.a*x.b+10*x.c*x.d) / N)*(-x.d)) -
     25*x.d*((x.a^2+5*x.b^2+5*x.c^2+25*x.d^2) / N*(-x.d)+(-(2*x.a*x.b+10*x.c*x.d) / N)*(-x.c)))*N =
     (x.a^2+5*x.b^2+5*x.c^2+25*x.d^2)^2 -
      5*(2*x.a*x.b+10*x.c*x.d)^2:=by
    field_simp[hn];ring
   simpa [normRat,N] using h2
  have hmul_b:(x*invRat x).b*normRat x=0:=by
   simp only[mul_b,invRat,Q4.mul];field_simp[hn];ring
  have hmul_c:(x*invRat x).c*normRat x=0:=by
   simp only[mul_c,invRat,Q4.mul];field_simp[hn];ring
  have hmul_d:(x*invRat x).d*normRat x=0:=by
   simp only[mul_d,invRat,Q4.mul];field_simp[hn];ring
  apply ext'
  ·exact mul_right_cancel₀ hn (by simpa using hmul_a)
  ·exact mul_right_cancel₀ hn (by simpa using hmul_b)
  ·exact mul_right_cancel₀ hn (by simpa using hmul_c)
  ·exact mul_right_cancel₀ hn (by simpa using hmul_d)
 exists_pair_ne:=⟨0,1,fun h=>zero_ne_one (congrArg Q4.a h)⟩
 nnqsmul:=_
 qsmul:=_
instance instCharZeroRat:CharZero (Q4 ℚ) where
 cast_injective a b h:=by
  have ha:=congrArg Q4.a h
  simp only[natCast_a] at ha
  exact Nat.cast_injective ha
end Q4
end Rings
section FormalGroup
@[simp] lemma subst_C' {R:Type} [CommRing R] (a:PS R) (r:R) :
  subst a (C r)=C r:=PowerSeries.subst_C r
lemma map_subst' {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) {g:PS R}
  (hg:constantCoeff g=0) (f:PS R) :
  PowerSeries.map φ (subst g f) =
   subst (PowerSeries.map φ g) (PowerSeries.map φ f) :=
 PowerSeries.map_subst (hsZ0 hg) f
lemma constantCoeff_map' {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (f:PS R) :
  constantCoeff (PowerSeries.map φ f)=φ (constantCoeff f):=by
 rw[← czZ0,coeff_map,czZ0]
lemma v3 {R:Type} [CommRing R] {g f:PS R}
  (hg:constantCoeff g=0) (hf:constantCoeff f=0) :
  constantCoeff (subst g f)=0 :=
 constantCoeff_subst_eq_zero hg f hf
lemma v21 {R:Type} [CommRing R] {g f:PS R}
  (hg:constantCoeff g=0) :
  constantCoeff (subst g f)=constantCoeff f:=by
 have hhs:HasSubst g:=hsZ0 hg
 have hC:substAlgHom hhs (C (constantCoeff f)) =
   C (constantCoeff f):=(substAlgHom hhs).commutes _
 have h:subst g f=C (constantCoeff f) +
   subst g (f - C (constantCoeff f)):=by
  rw[← csZ0 hhs,map_sub,hC];ring
 rw[h,map_add,constantCoeff_C,v3 hg (by simp),add_zero]
def v18 {R:Type} [CommRing R] (B:R):ℕ→ R
 | 0=>0
 | 1=>0
 | 2=>0
 | 3=>1
 | n+4=>4*v18 B (n+2)+B*∑ i:Fin (n+4),v18 B i.1*v18 B (n+3 - i.1)
def wSer {R:Type} [CommRing R] (B:R):PS R :=
 PowerSeries.mk (v18 B)
lemma v19 {R:Type} [CommRing R] (B:R) (n:ℕ) :
  coeff n (wSer B)=v18 B n:=coeff_mk n _
lemma v84 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R) :
  ∀ n:ℕ,φ (v18 B n)=v18 (φ B) n
 | 0=>by simp[v18]
 | 1=>by simp[v18]
 | 2=>by simp[v18]
 | 3=>by simp[v18]
 | n+4=>by
  simp only[v18,map_add,map_mul,map_ofNat,map_sum]
  rw[v84 φ B (n+2)]
  congr 2;apply sum_congr rfl;intro i _
  rw[v84 φ B i.1,v84 φ B (n+3 - i.1)]
lemma v123 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R) :
  PowerSeries.map φ (wSer B)=wSer (φ B):=by
 ext n;rw[coeff_map,v19,v19,v84]
lemma v31 {R:Type} [CommRing R] (B:R) :
  constantCoeff (wSer B)=0:=by
 rw[← czZ0,v19];simp[v18]
lemma v116 {R:Type} [CommRing R] (B:R) :
  wSer B=X^3+4*X^2*wSer B+C B*X*(wSer B)^2:=by
 ext n
 have h4:(4:PS R)*X^2*wSer B =
   C 4*(X^2*wSer B):=by rw[map_ofNat];ring
 have hB:C B*X*(wSer B)^2 =
   C B*(X^1*(wSer B*wSer B)):=by rw[pow_one,sq];ring
 rw[map_add,map_add,h4,hB,coeff_X_pow,coeff_C_mul,PowerSeries.coeff_X_pow_mul',coeff_C_mul,PowerSeries.coeff_X_pow_mul']
 match n with
 | 0=>simp[v19,v18]
 | 1=>simp[v19,v18,coeff_mul]
 | 2=>simp[v19,v18,coeff_mul,Finset.Nat.antidiagonal_succ]
 | 3 =>
  simp[v19,v18,coeff_mul,Finset.Nat.antidiagonal_succ]
 | k+4 =>
  rw[if_neg (by omega),zero_add,if_pos (by omega),if_pos (by omega),show k+4 - 2=k+2 by omega,show k+4 - 1=k+3 by omega,v19,v19,v18,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 2
  rw[Fin.sum_univ_eq_sum_range (fun i=>v18 B i*v18 B (k+3 - i))]
  apply sum_congr rfl;intro i _;rw[v19,v19]
lemma v71 {R:Type} [CommRing R] (B:R):∀ k:ℕ,v18 B (2*k)=0
 | 0=>by simp[v18]
 | 1=>by simp[v18]
 | k+2=>by
  have heq : 2*(k+2)=(2*k)+4:=by omega
  rw[heq,v18,show 2*k+2=2*(k+1) by omega,v71 B (k+1),mul_zero,zero_add]
  have hsum : ∑ i:Fin (2*k+4),v18 B i.1*v18 B (2*k+3 - i.1)=0:=by
   apply sum_eq_zero;intro i _
   by_cases hi:Even i.1
   ·obtain ⟨r,hr⟩:=hi
    rw[show i.1=2*r by omega,v71 B r,zero_mul]
   ·have hodd:Even (2*k+3 - i.1):=by
     rw[Nat.not_even_iff_odd] at hi;obtain ⟨r,hr⟩:=hi
     exact ⟨k+1 - r,by omega⟩
    obtain ⟨r,hr⟩:=hodd
    rw[show 2*k+3 - i.1=2*r by omega,v71 B r,mul_zero]
  rw[hsum,mul_zero]
lemma v130 {R:Type} [CommRing R] (B:R) :
  subst (-X) (wSer B)=-wSer B:=by
 have hsub:HasSubst (-X:PS R) :=
  hsZ0 (by simp)
 ext n
 rw[PowerSeries.coeff_subst' hsub,map_neg]
 have hsupp:Function.support (fun d:ℕ=>coeff d (wSer B) •
   coeff n ((-X:PS R)^d)) ⊆ ↑({n}:Finset ℕ):=by
  intro d hd
  simp only[Function.mem_support,ne_eq,Finset.coe_singleton,Set.mem_singleton_iff] at hd ⊢
  by_contra hne
  apply hd
  rw[neg_eq_neg_one_mul,mul_pow,show (-1:PS R)^d=C ((-1:R)^d) by simp,coeff_C_mul,coeff_X_pow,if_neg (Ne.symm hne),mul_zero,smul_zero]
 rw[finsum_eq_sum_of_support_subset _ hsupp,Finset.sum_singleton]
 rw[neg_eq_neg_one_mul,mul_pow,show (-1:PS R)^n=C ((-1:R)^n) by simp,coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one,smul_eq_mul,v19]
 rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
 ·rw[show k+k=2*k by omega,v71];simp
 ·rw[pow_add,pow_mul];norm_num
lemma v133 {R:Type} [CommRing R] (B:R) {g W:PS R}
  (hg:constantCoeff g=0) (hW0:constantCoeff W=0)
  (hWeq:W=g^3+4*g^2*W+C B*g*W^2) :
  W=subst g (wSer B):=by
 have hgs:HasSubst g:=hsZ0 hg
 set W2:PS R:=subst g (wSer B)
 have hW20:constantCoeff W2=0 :=
  v3 hg (v31 B)
 have hW2eq:W2=g^3+4*g^2*W2+C B*g*W2^2:=by
  have:=congrArg (substAlgHom hgs) (v116 B)
  simp only[map_add,map_mul,map_pow,map_ofNat,substAlgHom_X,csZ0 hgs,subst_C'] at this
  exact this
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  cases n with
  | zero =>
   rw[czZ0,hW0,hW20]
  | succ k =>
   have hdiff:W - W2=g*(4*g*(W - W2)+C B*(W+W2)*(W - W2)):=by
    linear_combination hWeq - hW2eq
   have h0:coeff (k+1) (W - W2)=0:=by
    rw[hdiff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_eq_zero;intro a ha
    rw[mem_range] at ha
    by_cases ha0:a=0
    ·subst ha0;rw[czZ0,hg,zero_mul]
    ·have hb:k+1 - a≤ k:=by omega
     have hsub0:∀ j≤ k,coeff j (W - W2)=0:=by
      intro j hj;rw[map_sub,ih j (by omega),sub_self]
     have hright0:coeff (k+1 - a) ((4*g+C B*(W+W2))*(W - W2))=0:=by
      rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_eq_zero;intro c hc
      rw[mem_range] at hc
      rw[hsub0 (k+1 - a - c) (by omega),mul_zero]
     have hfac : 4*g*(W - W2)+C B*(W+W2)*(W - W2) =
       (4*g+C B*(W+W2))*(W - W2):=by ring
     rw[hfac,hright0,mul_zero]
   rw[map_sub] at h0;exact sub_eq_zero.mp h0
def v15 {R:Type} [CommRing R] (B:R):PS R :=
 1 - 4*X^2 - C (2*B)*X*wSer B
lemma v69 {R:Type} [CommRing R] (B:R) :
  constantCoeff (v15 B)=1:=by
 simp[v15,v31]
lemma v106 {R:Type} [CommRing R] (B:R):IsUnit (v15 B) :=
 isUnit_iff_constantCoeff.mpr (by rw[v69];exact isUnit_one)
def v1 {R:Type} [CommRing R] (B:R):PS R :=
 ((v106 B).unit⁻¹:(PS R)ˣ)
lemma v26 {R:Type} [CommRing R] (B:R) :
  v1 B*v15 B=1:=(v106 B).val_inv_mul
lemma v16 {R:Type} [CommRing R] (B:R) :
  constantCoeff (v1 B)=1:=by
 have h:=congrArg constantCoeff (v26 B)
 simp[v69] at h;exact h
lemma v168 {R:Type} [CommRing R] (B:R):IsUnit (v1 B) :=
 isUnit_iff_constantCoeff.mpr (by rw[v16];exact isUnit_one)
lemma v44 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R) :
  PowerSeries.map φ (v1 B)=v1 (φ B):=by
 have hden:PowerSeries.map φ (v15 B)=v15 (φ B):=by
  simp[v15,v123,map_ofNat]
 have h1:PowerSeries.map φ (v1 B)*v15 (φ B)=1:=by
  rw[← hden,← map_mul,v26,map_one]
 calc
  PowerSeries.map φ (v1 B)
   = PowerSeries.map φ (v1 B)*(v15 (φ B)*v1 (φ B)):=by
    rw[mul_comm (v15 _),v26,mul_one]
  _=(PowerSeries.map φ (v1 B)*v15 (φ B))*v1 (φ B):=by ring
  _=v1 (φ B):=by rw[h1,one_mul]
lemma v98 {R:Type} [CommRing R] (B:R) :
  subst (-X) (v1 B)=v1 B:=by
 have hsub:HasSubst (-X:PS R) :=
  hsZ0 (by simp)
 have hden:subst (-X) (v15 B)=v15 B:=by
  rw[← csZ0 hsub]
  simp only[v15,map_sub,map_one,map_mul,map_pow,map_ofNat,substAlgHom_X,csZ0 hsub,subst_C',v130]
  ring
 have h1:subst (-X) (v1 B)*v15 B=1:=by
  rw[← hden,← PowerSeries.subst_mul hsub,v26,← csZ0 hsub,map_one]
 calc
  subst (-X) (v1 B)
   = subst (-X) (v1 B)*(v15 B*v1 B):=by
    rw[mul_comm (v15 _),v26,mul_one]
  _=(subst (-X) (v1 B)*v15 B)*v1 B:=by ring
  _=v1 B:=by rw[h1,one_mul]
lemma v152 {R:Type} [CommRing R] (B:R) :
  (X*derivative R (wSer B) - wSer B)*v15 B=2*wSer B:=by
 have hweq:=v116 B
 have hd:=congrArg (derivative R) hweq
 have hd4:derivative R (4:PS R)=0:=by
  rw[show (4:PS R)=C 4 from (map_ofNat C 4).symm,derivative_C]
 simp only[map_add,Derivation.leibniz,derivative_pow,derivative_X,derivative_C,hd4] at hd
 have h2B:C (2*B)=2*C B:=by
  rw[map_mul,map_ofNat]
 have hd':derivative R (wSer B)*v15 B =
   3*X^2+8*X*wSer B+C B*(wSer B)^2:=by
  dsimp[v15];rw[h2B];linear_combination hd
 have hX3:X^3=wSer B - 4*X^2*wSer B -
   C B*X*(wSer B)^2:=by linear_combination -hweq
 dsimp[v15] at hd' ⊢;rw[h2B] at hd' ⊢
 linear_combination X*hd'+3*hX3
lemma v125 {F:Type} [Field F] [CharZero F] (B:F) (m:ℕ) :
  coeff (2*m) (v1 B) =
   ((Polynomial.X^2+4*Polynomial.X+Polynomial.C B)^m).coeff m:=by
 let V:PS F:=PowerSeries.mk fun n=>v18 B (2*n+3)
 let U:PS F:=X*V
 let ωE:PS F:=PowerSeries.mk fun n=>coeff (2*n) (v1 B)
 have hV0:constantCoeff V=1:=by
  rw[← czZ0,coeff_mk];simp[v18]
 have hVu:IsUnit V:=isUnit_iff_constantCoeff.mpr (by rw[hV0];exact isUnit_one)
 let Vi:PS F:=((hVu.unit⁻¹:(PS F)ˣ):PS F)
 have hVVi:V*Vi=1:=hVu.mul_val_inv
 have hVeq:V=1+4*U+C B*U^2:=by
  ext n
  rw[coeff_mk]
  cases n with
  | zero =>
   simp[U,V,v18]
  | succ k =>
   have h4:(4:PS F)*U=C 4*(X^1*V):=by
    dsimp[U];rw[pow_one,map_ofNat]
   have hB:C B*U^2=C B*(X^2*(V*V)):=by
    dsimp[U];ring
   rw[map_add,map_add,h4,hB,PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero k),zero_add,coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_pos (by omega),coeff_C_mul,PowerSeries.coeff_X_pow_mul']
   simp only[show k+1 - 1=k by omega]
   have hwk : 2*(k+1)+3=(2*k+1)+4:=by omega
   rw[hwk,v18,show 2*k+1+2=2*k+3 by omega]
   congr 1
   ·rw[coeff_mk]
   ·cases k with
    | zero =>
     rw[if_neg (by omega),mul_zero]
     have hsum : ∑ i:Fin 5,v18 B i.1*v18 B (4 - i.1)=0:=by
      apply sum_eq_zero;intro i _
      have:i.1 < 3∨4 - i.1 < 3:=by omega
      rcases this with h | h
      ·interval_cases i.1<;>simp[v18]
      ·interval_cases h' : 4 - i.1<;>simp[v18]
     rw[hsum,mul_zero]
    | succ r =>
     rw[if_pos (by omega),show r+1+1 - 2=r by omega,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
     congr 1
     rw[Fin.sum_univ_eq_sum_range (fun i=>v18 B i*v18 B (2*(r+1)+4 - i))]
     have hsub:(range (r+1)).image (fun j=>2*j+3) ⊆ range (2*(r+1)+5):=by
      intro a ha;rcases mem_image.mp ha with ⟨j,hj,rfl⟩
      rw[mem_range] at hj ⊢;omega
     rw[← Finset.sum_subset hsub]
     ·rw[sum_image (fun a _ b _ h=>by omega)]
      apply sum_congr rfl;intro j hj
      rw[mem_range] at hj
      rw[coeff_mk,coeff_mk,show 2*(r+1)+4 - (2*j+3)=2*(r - j)+3 by omega]
     ·intro i hi hnot
      rw[mem_range] at hi
      rcases Nat.even_or_odd i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      ·rw[show j+j=2*j by omega,v71,zero_mul]
      ·by_cases hj0:j=0
       ·subst hj0;simp[v18]
       ·by_cases hbig:r+1 < j
        ·have hlt : 2*(r+1)+4 - (2*j+1) < 3:=by omega
         have h2 : 2*(r+1)+4 - (2*j+1)=0∨2*(r+1)+4 - (2*j+1)=1 ∨
           2*(r+1)+4 - (2*j+1)=2:=by omega
         rcases h2 with h | h | h<;>rw[h]<;>simp[v18]
        ·exfalso;apply hnot
         exact mem_image.mpr ⟨j - 1,mem_range.mpr (by omega),by omega⟩
 have hωE_eq : ωE=derivative F U*Vi:=by
  have hdenE : ωE*(1 - 4*X - C (2*B)*X*U)=1:=by
   ext n
   have h2n:=congrArg (coeff (2*n)) (v26 B)
   rw[PowerSeries.coeff_one,if_congr (by omega : 2*n=0↔n=0) rfl rfl] at h2n
   rw[PowerSeries.coeff_one,← h2n,coeff_mul,coeff_mul]
   have hodd_ω:∀ k:ℕ,coeff (2*k+1) (v1 B)=0:=by
    intro k
    have h:=congrArg (coeff (2*k+1)) (v98 B)
    have hsub:HasSubst (-X:PS F) :=
     hsZ0 (by simp)
    rw[PowerSeries.coeff_subst' hsub] at h
    have hsupp:Function.support (fun d:ℕ=>coeff d (v1 B) •
      coeff (2*k+1) ((-X:PS F)^d)) ⊆
      ↑({2*k+1}:Finset ℕ):=by
     intro d hd
     simp only[Function.mem_support,ne_eq,Finset.coe_singleton,Set.mem_singleton_iff] at hd ⊢
     by_contra hne;apply hd
     rw[neg_eq_neg_one_mul,mul_pow,show (-1:PS F)^d=C ((-1:F)^d) by simp,coeff_C_mul,coeff_X_pow,if_neg (Ne.symm hne),mul_zero,smul_zero]
    rw[finsum_eq_sum_of_support_subset _ hsupp,Finset.sum_singleton,neg_eq_neg_one_mul,mul_pow,show (-1:PS F)^(2*k+1)=C ((-1:F)^(2*k+1)) by simp,coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one,smul_eq_mul,pow_add,pow_mul] at h
    norm_num at h
    have:(2:F)*coeff (2*k+1) (v1 B)=0:=by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
   have hden_ev:∀ j:ℕ,coeff j (1 - 4*X - C (2*B)*X*U) =
     coeff (2*j) (v15 B):=by
    intro j
    dsimp[v15]
    have h4a:(4:PS F)*X=C 4*(X^1*1):=by
     rw[map_ofNat];ring
    have h4b:(4:PS F)*X^2=C 4*(X^2*1):=by
     rw[map_ofNat];ring
    have hBa:C (2*B)*X*U=C (2*B)*(X^2*V):=by
     dsimp[U];ring
    have hBb:C (2*B)*X*wSer B=C (2*B)*(X^1*wSer B):=by
     ring
    rw[h4a,h4b,hBa,hBb]
    simp only[map_sub,PowerSeries.coeff_one,coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_congr (by omega:j=0↔2*j=0) rfl rfl]
    cases j with
    | zero=>simp
    | succ r =>
     cases r with
     | zero=>simp[v19,v18]
     | succ s =>
      simp only[if_pos (by omega : 1≤ s+2),if_pos (by omega : 2≤ 2*(s+2)),if_pos (by omega : 2≤ s+2),if_pos (by omega : 1≤ 2*(s+2)),show s+2 - 1=s+1 by omega,show 2*(s+2) - 2=2*(s+1) by omega,show s+2 - 2=s by omega,show 2*(s+2) - 1=2*s+3 by omega,if_neg (by omega:s+1≠0),if_neg (by omega : 2*(s+1)≠0),v19]
      dsimp[V];rw[coeff_mk]
   rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   have hsub:(range (n+1)).image (fun i=>2*i) ⊆ range (2*n+1):=by
    intro a ha;rcases mem_image.mp ha with ⟨i,hi,rfl⟩
    rw[mem_range] at hi ⊢;omega
   symm
   rw[← Finset.sum_subset hsub]
   ·rw[sum_image (fun a _ b _ h=>by omega)]
    apply sum_congr rfl;intro i hi
    rw[mem_range] at hi
    rw[coeff_mk,hden_ev,show 2*n - 2*i=2*(n - i) by omega]
   ·intro a ha hnot
    rw[mem_range] at ha
    rcases Nat.even_or_odd a with ⟨i,rfl⟩ | ⟨i,rfl⟩
    ·exfalso;exact hnot (mem_image.mpr ⟨i,mem_range.mpr (by omega),by omega⟩)
    ·rw[hodd_ω i,zero_mul]
  have hdU:derivative F U*(1 - 4*X - C (2*B)*X*U)=V:=by
   have hUeq:U=X*(1+4*U+C B*U^2):=by
    dsimp[U];rw[← hVeq]
   have hd:=congrArg (derivative F) hUeq
   have hd4:derivative F (4:PS F)=0:=by
    rw[show (4:PS F)=C 4 from (map_ofNat C 4).symm,derivative_C]
   simp only[map_add,Derivation.leibniz,derivative_X,PowerSeries.derivative_one,derivative_C,derivative_pow,hd4] at hd
   have h2B:C (2*B)=2*C B:=by rw[map_mul,map_ofNat]
   rw[h2B]
   linear_combination hd - hVeq
  calc
   ωE=ωE*((derivative F U*(1 - 4*X - C (2*B)*X*U))*Vi):=by
      rw[hdU,hVVi,mul_one]
   _=(ωE*(1 - 4*X - C (2*B)*X*U))*(derivative F U*Vi):=by ring
   _=derivative F U*Vi:=by rw[hdenE,one_mul]
 have hlag_zero:∀ j:ℕ,1≤ j →
   coeff j (derivative F U*Vi^(j+1))=0:=by
  intro j hj
  have hdVi:derivative F (Vi^j)*V=-(j:F) • (Vi^j*derivative F V):=by
   have h1:derivative F (V*Vi)=0:=by rw[hVVi,PowerSeries.derivative_one]
   rw[Derivation.leibniz] at h1
   have hVi':V*derivative F Vi=-(Vi*derivative F V):=by
    linear_combination h1
   rw[derivative_pow,Algebra.smul_def]
   calc
    (j:PS F)*Vi^(j - 1)*derivative F Vi*V
     = (j:PS F)*Vi^(j - 1)*(V*derivative F Vi):=by ring
    _=(j:PS F)*Vi^(j - 1)*(-(Vi*derivative F V)):=by rw[hVi']
    _=-(j:PS F)*(Vi^(j - 1)*Vi*derivative F V):=by ring
    _=C (-(j:F))*(Vi^j*derivative F V):=by
     rw[← pow_succ,Nat.sub_add_cancel hj,map_neg,map_natCast]
  have hid:derivative F U*Vi^(j+1) =
    Vi^j - C ((j:F)⁻¹)*(X*derivative F (Vi^j)):=by
   have hjne:(j:F)≠0:=Nat.cast_ne_zero.mpr (by omega)
   have hji:(j:F)⁻¹*(j:F)=1:=inv_mul_cancel₀ hjne
   have hdU':derivative F U=V+X*derivative F V:=by
    dsimp[U];rw[Derivation.leibniz,derivative_X];ring
   apply mul_right_cancel₀ (b:=V) (by intro h;have:=congrArg constantCoeff h;rw[hV0,map_zero] at this;exact one_ne_zero this)
   calc
    derivative F U*Vi^(j+1)*V
     = (V+X*derivative F V)*Vi^j*(V*Vi):=by
      rw[hdU',pow_succ];ring
    _=Vi^j*V+X*(Vi^j*derivative F V):=by rw[hVVi];ring
    _=(Vi^j - C ((j:F)⁻¹)*(X*derivative F (Vi^j)))*V:=by
      rw[sub_mul,mul_assoc (C _),mul_assoc X,hdVi]
      simp only[Algebra.smul_def]
      change Vi^j*V+X*(Vi^j*derivative F V) =
       Vi^j*V - C ((j:F)⁻¹)*(X*(C (-(j:F))*(Vi^j*derivative F V)))
      have hC:C ((j:F)⁻¹)*C (-(j:F))=-1:=by
       rw[← map_mul,mul_neg,hji,map_neg,map_one]
      linear_combination X*(Vi^j*derivative F V)*hC
  rw[hid,map_sub,coeff_C_mul]
  have hX:coeff j (X*derivative F (Vi^j)) =
    (j:F)*coeff j (Vi^j):=by
   rw[show X*derivative F (Vi^j) =
     X^1*derivative F (Vi^j) by rw[pow_one],
    PowerSeries.coeff_X_pow_mul',if_pos hj,coeff_derivative,Nat.sub_add_cancel hj]
   rw[show ((j - 1:ℕ):F)+1=(j:F) by rw[← Nat.cast_add_one,Nat.sub_add_cancel hj]]
   ring
  rw[hX,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),one_mul,sub_self]
 let φ:Pl F:=Polynomial.C 1+Polynomial.C 4*Polynomial.X+Polynomial.C B*Polynomial.X^2
 have hφ_rev:(φ^m).coeff m=((Polynomial.X^2+4*Polynomial.X+Polynomial.C B)^m).coeff m:=by
  have hexp:∀ (a b:F),((Polynomial.C a+Polynomial.C 4*Polynomial.X+Polynomial.C b*Polynomial.X^2)^m).coeff m =
    ∑ j∈range (m / 2+1),(m.choose (2*j):F)*((2*j).choose j:F)*(a*b)^j*(4:F)^(m - 2*j):=by
   intro a b
   rw[show Polynomial.C a+Polynomial.C 4*Polynomial.X+Polynomial.C b*Polynomial.X^2 =
     (Polynomial.C a+Polynomial.C b*Polynomial.X^2)+Polynomial.C 4*Polynomial.X by ring,
    add_pow,Polynomial.finsetSum_coeff]
   have hinner:∀ r∈range (m+1),((Polynomial.C a+Polynomial.C b*Polynomial.X^2)^r*(Polynomial.C 4*Polynomial.X)^(m - r)*(m.choose r:Pl F)).coeff m =
     if 2∣r then (m.choose r:F)*(r.choose (r / 2):F)*(a*b)^(r / 2)*(4:F)^(m - r)
     else 0:=by
    intro r hr;rw[mem_range] at hr
    rw[add_pow,sum_mul,sum_mul,Polynomial.finsetSum_coeff]
    have hterm:∀ j∈range (r+1),((Polynomial.C a)^j*(Polynomial.C b*Polynomial.X^2)^(r - j)*(r.choose j:Pl F)*(Polynomial.C 4*Polynomial.X)^(m - r)*(m.choose r:Pl F)).coeff m =
      if 2*(r - j)+(m - r)=m then
       (m.choose r:F)*(r.choose j:F)*a^j*b^(r - j)*(4:F)^(m - r)
      else 0:=by
     intro j _
     have heq:(Polynomial.C a)^j*(Polynomial.C b*Polynomial.X^2)^(r - j)*(r.choose j:Pl F)*(Polynomial.C 4*Polynomial.X)^(m - r)*(m.choose r:Pl F) =
       Polynomial.C ((m.choose r:F)*(r.choose j:F)*a^j*b^(r - j)*(4:F)^(m - r))*Polynomial.X^(2*(r - j)+(m - r)):=by
      rw[mul_pow,← pow_mul,mul_pow,pow_add,← Polynomial.C_pow,← Polynomial.C_pow,← Polynomial.C_pow,show (r.choose j:Pl F)=Polynomial.C (r.choose j:F) by rw[map_natCast],show (m.choose r:Pl F)=Polynomial.C (m.choose r:F) by rw[map_natCast]]
      simp only[map_mul];ring
     rw[heq,Polynomial.coeff_C_mul_X_pow]
     split_ifs with h1 h2<;>first | rfl | omega
    rw[sum_congr rfl hterm]
    by_cases h2r : 2∣r
    ·rw[if_pos h2r,sum_eq_single (r / 2)]
     ·have h1 : 2*(r - r / 2)+(m - r)=m:=by omega
      have h2:r - r / 2=r / 2:=by omega
      rw[if_pos h1,h2,mul_pow];ring
     ·intro j hj hne;rw[mem_range] at hj;rw[if_neg (by omega)]
     ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
    ·rw[if_neg h2r];apply sum_eq_zero;intro j hj;rw[mem_range] at hj;rw[if_neg (by omega)]
   rw[sum_congr rfl hinner]
   have hsub:(range (m / 2+1)).image (fun j=>2*j) ⊆ range (m+1):=by
    intro r hr;rcases mem_image.mp hr with ⟨j,hj,rfl⟩;rw[mem_range] at hj ⊢;omega
   rw[← Finset.sum_subset hsub]
   ·rw[sum_image (fun a _ b _ h=>by omega)]
    apply sum_congr rfl;intro j _
    rw[if_pos ⟨j,rfl⟩,Nat.mul_div_cancel_left j (by norm_num)]
   ·intro r hr hnot;rw[mem_range] at hr;rw[if_neg]
    rintro ⟨j,rfl⟩;exact hnot (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  have h1:=hexp 1 B
  have h2:=hexp B 1
  rw[mul_comm B 1] at h2
  have hφ2:Polynomial.C B+Polynomial.C 4*Polynomial.X+Polynomial.C 1*Polynomial.X^2 =
    Polynomial.X^2+4*Polynomial.X+Polynomial.C B:=by simp only[map_one,map_ofNat];ring
  rw[hφ2] at h2
  exact h1.trans h2.symm
 have hVm:V^m=∑ r∈range (2*m+1),C ((φ^m).coeff r)*U^r:=by
  have hdeg:(φ^m).natDegree≤ 2*m:=by
   calc
    (φ^m).natDegree≤ m*φ.natDegree:=Polynomial.natDegree_pow_le
    _≤ m*2:=Nat.mul_le_mul_left m (by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>?_
      simp only[φ,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow,if_neg (by omega:n≠0),if_neg (by omega : 1≠n),if_neg (by omega:n≠2)]
      ring)
    _=2*m:=by ring
  have haev:Polynomial.aeval U (φ^m)=V^m:=by
   rw[map_pow]
   congr 1
   simp only[φ,map_add,map_mul,map_pow,map_one,Polynomial.aeval_C,Polynomial.aeval_X]
   change C 1+C 4*U+C B*U^2=V
   rw[map_one,map_ofNat,← hVeq]
  rw[← haev,Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  apply sum_congr rfl;intro r _
  rw[Algebra.smul_def];rfl
 have hωm:coeff (2*m) (v1 B)=coeff m ωE:=by
  dsimp[ωE];rw[coeff_mk]
 rw[hωm,← hφ_rev,hωE_eq]
 have h1:derivative F U*Vi=derivative F U*Vi*(V^m*Vi^m):=by
  rw[← mul_pow,hVVi,one_pow,mul_one]
 rw[h1,hVm,sum_mul,mul_sum,map_sum]
 rw[sum_eq_single m]
 ·have hterm:derivative F U*Vi*(C ((φ^m).coeff m)*U^m*Vi^m) =
    C ((φ^m).coeff m)*(X^m*(derivative F U*Vi)):=by
   have hUm:U^m*Vi^m=X^m:=by
    dsimp[U];rw[mul_pow,mul_assoc,← mul_pow,hVVi,one_pow,mul_one]
   calc
    derivative F U*Vi*(C ((φ^m).coeff m)*U^m*Vi^m)
     = C ((φ^m).coeff m)*((U^m*Vi^m)*(derivative F U*Vi)):=by ring
    _=_:=by rw[hUm]
  rw[hterm,coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_pos (le_refl m),Nat.sub_self,czZ0,map_mul]
  have hU'0:constantCoeff (derivative F U)=1:=by
   rw[← czZ0,coeff_derivative]
   simp[U,hV0]
  have hVi0:constantCoeff Vi=1:=by
   have h:=congrArg constantCoeff hVVi;simp[hV0] at h;exact h
  rw[hU'0,hVi0];ring
 ·intro r hr hne
  rw[mem_range] at hr
  by_cases hgt:m < r
  ·have hterm:derivative F U*Vi*(C ((φ^m).coeff r)*U^r*Vi^m) =
     X^r*(C ((φ^m).coeff r)*derivative F U*Vi*V^r*Vi^m):=by
    dsimp[U];rw[mul_pow];ring
   rw[hterm,PowerSeries.coeff_X_pow_mul',if_neg (by omega)]
  ·have hlt:r < m:=by omega
   have hterm:derivative F U*Vi*(C ((φ^m).coeff r)*U^r*Vi^m) =
     C ((φ^m).coeff r)*(X^r*(derivative F U*Vi^(m - r+1))):=by
    have hUr:U^r*Vi^m=X^r*Vi^(m - r):=by
     dsimp[U]
     have hm_eq:r+(m - r)=m:=by omega
     calc
      (X*V)^r*Vi^m
       = X^r*V^r*(Vi^r*Vi^(m - r)):=by
        rw[mul_pow,← pow_add,hm_eq]
      _=X^r*(V*Vi)^r*Vi^(m - r):=by rw[mul_pow];ring
      _=X^r*Vi^(m - r):=by rw[hVVi,one_pow,mul_one]
    calc
     derivative F U*Vi*(C ((φ^m).coeff r)*U^r*Vi^m)
      = C ((φ^m).coeff r)*((U^r*Vi^m)*(derivative F U*Vi)):=by ring
     _=C ((φ^m).coeff r)*(X^r*(derivative F U*(Vi^(m - r)*Vi))):=by
       rw[hUr];ring
     _=_:=by rw[← pow_succ]
   rw[hterm,coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_pos (by omega),hlag_zero (m - r) (by omega),mul_zero]
 ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
lemma v28 {R:Type} [CommRing R] {g:PS R}
  (hg:constantCoeff g=0) :
  ∀ {d n:ℕ},n < d→ coeff n (g^d)=0
 | 0,_,h=>by omega
 | d+1,n,h=>by
  rw[pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_eq_zero;intro i hi
  rw[mem_range] at hi
  by_cases hin:i=n
  ·subst hin;rw[Nat.sub_self,czZ0,hg,mul_zero]
  ·rw[v28 hg (by omega),zero_mul]
lemma v70 {R:Type} [CommRing R] {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0)
  {a b n:ℕ} (hn:n < a+b) :
  coeff n (g^a*h^b)=0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply sum_eq_zero;intro i hi
 rw[mem_range] at hi
 by_cases hia:i < a
 ·rw[v28 hg hia,zero_mul]
 ·rw[v28 hh (by omega),mul_zero]
lemma v5 {R:Type} [CommRing R] (f:PS R) {g:PS R}
  (hg:constantCoeff g=0) {k M:ℕ} (hM:k+1≤ M) :
  coeff k (subst g f) =
   ∑ d∈range M,coeff d f*coeff k (g^d):=by
 have hgs:HasSubst g:=hsZ0 hg
 rw[PowerSeries.coeff_subst' hgs]
 have hsupp:Function.support (fun d:ℕ=>coeff d f • coeff k (g^d)) ⊆
   ↑(range M):=by
  intro d hd
  simp only[Function.mem_support,ne_eq,Finset.mem_coe,mem_range] at hd ⊢
  by_contra hge
  apply hd
  rw[v28 hg (by omega),smul_zero]
 rw[finsum_eq_sum_of_support_subset _ hsupp]
 apply sum_congr rfl;intro d _;exact smul_eq_mul _ _
def v34 {R:Type} [CommRing R] (B:R) (g h:PS R):PS R :=
 PowerSeries.mk fun k=>∑ d∈range (k+2),v18 B d*∑ i∈range d,coeff k (g^i*h^(d - 1 - i))
lemma v46 {R:Type} [CommRing R] (B:R) {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0)
  {k M:ℕ} (hM:k+2≤ M) :
  coeff k (v34 B g h) =
   ∑ d∈range M,v18 B d*∑ i∈range d,coeff k (g^i*h^(d - 1 - i)):=by
 dsimp[v34];rw[coeff_mk]
 refine Finset.sum_subset (Finset.range_mono hM) fun d hd hnot=>?_
 rw[mem_range] at hd hnot
 have hzero : ∑ i∈range d,coeff k (g^i*h^(d - 1 - i))=0:=by
  apply sum_eq_zero;intro i hi;rw[mem_range] at hi
  exact v70 hg hh (by omega)
 rw[hzero,mul_zero]
lemma v59 {R:Type} [CommRing R] (B:R) (g h:PS R) :
  constantCoeff (v34 B g h)=0:=by
 rw[← czZ0]
 dsimp[v34];rw[coeff_mk,sum_range_succ,Finset.sum_range_one]
 simp[v18]
lemma v103 {R:Type} [CommRing R] (B:R) (g h:PS R) :
  v34 B g h=v34 B h g:=by
 ext k;dsimp[v34];rw[coeff_mk,coeff_mk]
 apply sum_congr rfl;intro d _
 congr 1
 cases d with
 | zero=>simp
 | succ m =>
  simp only[Nat.add_sub_cancel]
  rw[← Finset.sum_range_reflect (fun i=>coeff k (h^i*g^(m - i))) (m+1)]
  apply sum_congr rfl;intro i hi
  rw[mem_range] at hi
  simp only[show m+1 - 1 - i=m - i by omega,show m - (m - i)=i by omega,mul_comm]
lemma v113 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R)
  (g h:PS R) :
  PowerSeries.map φ (v34 B g h)=v34 (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h):=by
 ext k
 rw[coeff_map]
 dsimp[v34];rw[coeff_mk,coeff_mk,map_sum]
 apply sum_congr rfl;intro d _
 rw[map_mul,v84,map_sum]
 congr 1;apply sum_congr rfl;intro i _
 rw[← coeff_map,map_mul,map_pow,map_pow]
lemma v30 {R:Type} [CommRing R] (B:R) {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  (h - g)*v34 B g h=subst h (wSer B) - subst g (wSer B):=by
 ext k
 have hL:coeff k ((h - g)*v34 B g h) =
   coeff k ((h - g)*∑ d∈range (k+2),C (v18 B d)*∑ i∈range d,g^i*h^(d - 1 - i)):=by
  rw[coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl;intro a ha
  rw[mem_range] at ha
  congr 1
  rw[v46 B hg hh (show k - a+2≤ k+2 by omega)]
  rw[map_sum];apply sum_congr rfl;intro d _
  rw[coeff_C_mul,map_sum]
 rw[hL]
 have htel:(h - g)*∑ d∈range (k+2),C (v18 B d)*∑ i∈range d,g^i*h^(d - 1 - i) =
   ∑ d∈range (k+2),C (v18 B d)*(h^d - g^d):=by
  rw[mul_sum];apply sum_congr rfl;intro d _
  have hgeom:(h - g)*∑ i∈range d,g^i*h^(d - 1 - i)=h^d - g^d:=by
   cases d with
   | zero=>simp
   | succ m =>
    have : ∑ i∈range (m+1),g^i*h^(m+1 - 1 - i) =
      ∑ i∈range (m+1),h^i*g^(m+1 - 1 - i):=by
     simp only[Nat.add_sub_cancel]
     rw[← Finset.sum_range_reflect (fun i=>h^i*g^(m - i)) (m+1)]
     apply sum_congr rfl;intro i hi;rw[mem_range] at hi
     rw[show m+1 - 1 - i=m - i by omega,show m - (m - i)=i by omega,mul_comm]
    rw[this,mul_comm (h - g),geom_sum₂_mul h g (m+1)]
  calc
   (h - g)*(C (v18 B d)*∑ i∈range d,g^i*h^(d - 1 - i))
    = C (v18 B d)*((h - g)*∑ i∈range d,g^i*h^(d - 1 - i)):=by ring
   _=C (v18 B d)*(h^d - g^d):=by rw[hgeom]
 rw[htel,map_sum,map_sub,v5 (wSer B) hh (by omega:k+1≤ k+2),v5 (wSer B) hg (by omega:k+1≤ k+2),← sum_sub_distrib]
 apply sum_congr rfl;intro d _
 rw[coeff_C_mul,map_sub,v19];ring
lemma v154 {R:Type} [CommRing R] (B:R) {g:PS R}
  (hg:constantCoeff g=0) :
  v34 B g g=subst g (derivative R (wSer B)):=by
 ext k
 rw[v46 B hg hg (le_refl _),v5 (derivative R (wSer B)) hg (by omega:k+1≤ k+1)]
 rw[sum_range_succ']
 simp only[v18,zero_mul,add_zero]
 apply sum_congr rfl;intro d _
 rw[coeff_derivative,v19]
 have hsum : ∑ i∈range (d+1),coeff k (g^i*g^(d+1 - 1 - i)) =
   ((d:R)+1)*coeff k (g^d):=by
  have hterm:∀ i∈range (d+1),coeff k (g^i*g^(d+1 - 1 - i)) =
    coeff k (g^d):=by
   intro i hi;rw[mem_range] at hi
   rw[← pow_add,show i+(d+1 - 1 - i)=d by omega]
  rw[sum_congr rfl hterm,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
 rw[hsum];ring
lemma v137 {R:Type} [CommRing R] (B:R) {g:PS R}
  (hg:constantCoeff g=0) :
  v34 B g (-g)*g=subst g (wSer B):=by
 have hng:constantCoeff (-g)=0:=by rw[map_neg,hg,neg_zero]
 ext k
 have hL:coeff k (v34 B g (-g)*g) =
   coeff k ((∑ d∈range (k+2),C (v18 B d)*∑ i∈range d,g^i*(-g)^(d - 1 - i))*g):=by
  rw[coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl;intro a ha
  rw[mem_range] at ha
  congr 1
  rw[v46 B hg hng (show a+2≤ k+2 by omega),map_sum]
  apply sum_congr rfl;intro d _
  rw[coeff_C_mul,map_sum]
 rw[hL,sum_mul,map_sum,v5 (wSer B) hg (by omega:k+1≤ k+2)]
 apply sum_congr rfl;intro d _
 rw[v19]
 rcases Nat.even_or_odd d with ⟨r,rfl⟩ | ⟨r,rfl⟩
 ·rw[show r+r=2*r by omega,v71];simp
 ·have hsum:(∑ i∈range (2*r+1),g^i*(-g)^(2*r+1 - 1 - i))*g=g^(2*r+1):=by
   have hterm:∀ i∈range (2*r+1),g^i*(-g)^(2*r+1 - 1 - i) =
     ((-1:PS R)^(2*r - i))*g^(2*r):=by
    intro i hi;rw[mem_range] at hi
    rw[show 2*r+1 - 1 - i=2*r - i by omega,neg_eq_neg_one_mul,mul_pow]
    calc
     g^i*((-1:PS R)^(2*r - i)*g^(2*r - i))
      = (-1:PS R)^(2*r - i)*(g^i*g^(2*r - i)):=by ring
     _=(-1:PS R)^(2*r - i)*g^(2*r):=by
       rw[← pow_add,show i+(2*r - i)=2*r by omega]
   rw[sum_congr rfl hterm,← sum_mul]
   have h1:∀ m:ℕ,∑ i∈range (2*m+1),(-1:PS R)^(2*m - i)=1:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
     rw[show 2*(m+1)+1=(2*m+1)+2 by omega,sum_range_succ,sum_range_succ]
     have hshift : ∑ i∈range (2*m+1),(-1:PS R)^(2*(m+1) - i) =
       ∑ i∈range (2*m+1),(-1:PS R)^(2*m - i):=by
      apply sum_congr rfl;intro i hi;rw[mem_range] at hi
      rw[show 2*(m+1) - i=(2*m - i)+2 by omega,pow_add];norm_num
     rw[hshift,ih,show 2*(m+1) - (2*m+1)=1 by omega,show 2*(m+1) - (2*m+1+1)=0 by omega]
     norm_num
   rw[h1 r,one_mul,← pow_succ]
  rw[mul_assoc,hsum,coeff_C_mul]
lemma v112 {R:Type} [CommRing R] (B:R) {u g h:PS R}
  (hu:constantCoeff u=0) (hg:constantCoeff g=0)
  (hh:constantCoeff h=0) :
  subst u (v34 B g h)=v34 B (subst u g) (subst u h):=by
 have hus:HasSubst u:=hsZ0 hu
 have hgu:constantCoeff (subst u g)=0 :=
  v3 hu hg
 have hhu:constantCoeff (subst u h)=0 :=
  v3 hu hh
 ext k
 set P:PS R:=∑ d∈range (k+2),C (v18 B d)*∑ i∈range d,g^i*h^(d - 1 - i)
 have hL:coeff k (subst u (v34 B g h)) =
   coeff k (subst u P):=by
  rw[v5 _ hu (le_refl _),v5 _ hu (le_refl _)]
  apply sum_congr rfl;intro r hr;rw[mem_range] at hr
  congr 1
  rw[v46 B hg hh (by omega:r+2≤ k+2),map_sum]
  apply sum_congr rfl;intro d _
  rw[coeff_C_mul,map_sum]
 have hPu:subst u P=∑ d∈range (k+2),C (v18 B d)*∑ i∈range d,(subst u g)^i*(subst u h)^(d - 1 - i):=by
  rw[← csZ0 hus]
  simp only[P,map_sum,map_mul,map_pow,csZ0 hus,subst_C']
 rw[hL,hPu,v46 B hgu hhu (le_refl _),map_sum]
 apply sum_congr rfl;intro d _
 rw[coeff_C_mul,map_sum]
def v56 {R:Type} [CommRing R] (B:R) (g h:PS R):PS R :=
 subst g (wSer B) - v34 B g h*g
def v9 {R:Type} [CommRing R] (B:R) (g h:PS R):PS R :=
 1+4*v34 B g h+C B*(v34 B g h)^2
lemma v66 {R:Type} [CommRing R] (B:R) (g h:PS R) :
  constantCoeff (v9 B g h)=1:=by
 simp[v9,v59]
lemma v6 {R:Type} [CommRing R] (B:R) (g h:PS R) :
  IsUnit (v9 B g h) :=
 isUnit_iff_constantCoeff.mpr (by rw[v66];exact isUnit_one)
def fadd {R:Type} [CommRing R] (B:R) (g h:PS R):PS R :=
 g+h+(4+2*C B*v34 B g h)*v56 B g h*((v6 B g h).unit⁻¹:(PS R)ˣ)
lemma v43 {R:Type} [CommRing R] (B:R) (g h:PS R) :
  (fadd B g h - g - h)*v9 B g h=(4+2*C B*v34 B g h)*v56 B g h:=by
 dsimp[fadd]
 have hinv:((v6 B g h).unit⁻¹:(PS R)ˣ)*v9 B g h=1 :=
  (v6 B g h).val_inv_mul
 calc
  (g+h+(4+2*C B*v34 B g h)*v56 B g h*((v6 B g h).unit⁻¹:(PS R)ˣ) - g - h)*v9 B g h
   = (4+2*C B*v34 B g h)*v56 B g h*(((v6 B g h).unit⁻¹:(PS R)ˣ)*v9 B g h):=by ring
  _=_:=by rw[hinv,mul_one]
lemma v162 {R:Type} [CommRing R] (B:R) {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  v56 B g h=v56 B h g:=by
 dsimp[v56]
 rw[v103 B g h]
 have h1:=v30 B hg hh
 rw[v103 B g h] at h1
 linear_combination h1
lemma v164 {R:Type} [CommRing R] (B:R) {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  fadd B g h=fadd B h g:=by
 have hden:v9 B g h=v9 B h g:=by dsimp[v9];rw[v103]
 have heq:(fadd B g h - fadd B h g)*v9 B g h=0:=by
  have h1:=v43 B g h
  have h2:=v43 B h g
  rw[← hden,v103 B h g,← v162 B hg hh] at h2
  linear_combination h1 - h2
 have hinv:=(v6 B g h).mul_val_inv
 have h3:(fadd B g h - fadd B h g)*(v9 B g h*((v6 B g h).unit⁻¹:(PS R)ˣ))=0:=by
  rw[← mul_assoc,heq,zero_mul]
 rw[hinv,mul_one] at h3;exact sub_eq_zero.mp h3
lemma v7 {R:Type} [CommRing R] (B:R) {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  constantCoeff (fadd B g h)=0:=by
 have hnu:constantCoeff (v56 B g h)=0:=by
  simp[v56,v3 hg (v31 B),hg]
 simp[fadd,hg,hh,hnu]
lemma v67 {R:Type} [CommRing R] (B:R) {g:PS R}
  (hg:constantCoeff g=0) :
  fadd B g 0=g:=by
 have hnu:v56 B g 0=0:=by
  dsimp[v56]
  have h1:=v30 B hg (map_zero _)
  rw[subst_zero_of_constantCoeff_zero (v31 B)] at h1
  linear_combination h1
 simp[fadd,hnu]
lemma v142 {R:Type} [CommRing R] (B:R) {h:PS R}
  (hh:constantCoeff h=0) :
  fadd B 0 h=h:=by
 rw[v164 B (map_zero _) hh,v67 B hh]
lemma v174 {R:Type} [CommRing R] (B:R) {g:PS R}
  (hg:constantCoeff g=0) :
  fadd B g (-g)=0:=by
 have hnu:v56 B g (-g)=0:=by
  dsimp[v56];rw[v137 B hg,sub_self]
 simp[fadd,hnu]
lemma v55 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R)
  {g h:PS R} (hg:constantCoeff g=0) :
  PowerSeries.map φ (fadd B g h)=fadd (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h):=by
 have hden:PowerSeries.map φ (v9 B g h)=v9 (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h):=by
  simp[v9,v113,map_ofNat]
 have hnu:PowerSeries.map φ (v56 B g h)=v56 (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h):=by
  simp[v56,map_subst' φ hg,v123,v113]
 have h1:=congrArg (PowerSeries.map φ) (v43 B g h)
 simp only[map_mul,map_sub,map_add,map_ofNat,map_C,hden,hnu,v113] at h1
 have h2:=v43 (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h)
 have h3:(PowerSeries.map φ (fadd B g h) - fadd (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h))*v9 (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h)=0:=by
  linear_combination h1 - h2
 have hinv:=(v6 (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h)).mul_val_inv
 have h4:=congrArg (fun x:PS S =>
  x*(((v6 (φ B) (PowerSeries.map φ g) (PowerSeries.map φ h)).unit⁻¹:(PS S)ˣ):PS S)) h3
 rw[mul_assoc,hinv,mul_one,zero_mul] at h4
 exact sub_eq_zero.mp h4
lemma v147 {R:Type} [CommRing R] (B:R) {u g h:PS R}
  (hu:constantCoeff u=0) (hg:constantCoeff g=0)
  (hh:constantCoeff h=0) :
  subst u (fadd B g h)=fadd B (subst u g) (subst u h):=by
 have hus:HasSubst u:=hsZ0 hu
 have hgs:HasSubst g:=hsZ0 hg
 have hden:subst u (v9 B g h) =
   v9 B (subst u g) (subst u h):=by
  rw[← csZ0 hus]
  simp only[v9,map_add,map_one,map_mul,map_pow,map_ofNat,csZ0 hus,subst_C',v112 B hu hg hh]
 have hnu:subst u (v56 B g h) =
   v56 B (subst u g) (subst u h):=by
  rw[← csZ0 hus]
  simp only[v56,map_sub,map_mul,csZ0 hus,v112 B hu hg hh,subst_comp_subst_apply hgs hus]
 have h1:=congrArg (substAlgHom hus) (v43 B g h)
 simp only[map_mul,map_sub,map_add,map_ofNat,csZ0 hus,subst_C',hden,hnu,v112 B hu hg hh] at h1
 have h2:=v43 B (subst u g) (subst u h)
 have h3:(subst u (fadd B g h) - fadd B (subst u g) (subst u h))*v9 B (subst u g) (subst u h)=0:=by
  linear_combination h1 - h2
 have hinv:=(v6 B (subst u g) (subst u h)).mul_val_inv
 have h4:=congrArg (fun x:PS R =>
  x*(((v6 B (subst u g) (subst u h)).unit⁻¹:(PS R)ˣ):PS R)) h3
 rw[mul_assoc,hinv,mul_one,zero_mul] at h4
 exact sub_eq_zero.mp h4
def fmul {R:Type} [CommRing R] (B:R):ℕ→ PS R
 | 0=>0
 | n+1=>fadd B (fmul B n) X
lemma v0 {R:Type} [CommRing R] (B:R) :
  ∀ n:ℕ,constantCoeff (fmul B n)=0
 | 0=>map_zero _
 | n+1=>v7 B (v0 B n) (by simp)
lemma v37 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R) :
  ∀ n:ℕ,PowerSeries.map φ (fmul B n)=fmul (φ B) n
 | 0=>map_zero _
 | n+1=>by
  simp only[fmul,v55 φ B (v0 B n),v37 φ B n,map_X]
lemma v82 {R:Type} [CommRing R] [IsDomain R] (B:R) {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  let lam:=v34 B g h
  let nu:=v56 B g h
  let c3:=v9 B g h
  let s:=-fadd B g h
  (c3*(g+h+s)=-((4+2*C B*lam)*nu)) ∧
  (c3*(g*h+h*s+s*g)=C B*nu^2 - lam) ∧
  (c3*(g*h*s)=nu):=by
 intro lam nu c3 s
 have hc2:c3*(g+h+s)=-((4+2*C B*lam)*nu):=by
  have h1:=v43 B g h
  linear_combination -h1
 have hwg:subst g (wSer B)=lam*g+nu:=by
  dsimp[nu,v56];ring
 have hwh:subst h (wSer B)=lam*h+nu:=by
  have h1:=v30 B hg hh
  linear_combination hwg - h1
 have hgs:HasSubst g:=hsZ0 hg
 have hhs:HasSubst h:=hsZ0 hh
 have hPg:c3*g^3+(4+2*C B*lam)*nu*g^2+(C B*nu^2 - lam)*g - nu=0:=by
  have hweq:=congrArg (substAlgHom hgs) (v116 B)
  simp only[map_add,map_mul,map_pow,map_ofNat,substAlgHom_X,csZ0 hgs,subst_C',hwg] at hweq
  dsimp[c3,v9];linear_combination -hweq
 set alpha:PS R:=(C B*nu^2 - lam) - c3*(g*h+h*s+s*g)
 set beta:PS R:=-nu+c3*(g*h*s)
 have hlin:∀ T:PS R,(c3*T^3+(4+2*C B*lam)*nu*T^2+(C B*nu^2 - lam)*T - nu) -
   c3*(T - g)*(T - h)*(T - s)=alpha*T+beta:=by
  intro T;dsimp[alpha,beta];linear_combination T^2*hc2
 have hlin_g:alpha*g+beta=0:=by
  have:=hlin g;rw[hPg] at this;linear_combination -this
 have halpha:alpha=0:=by
  by_cases hgh:g=h
  ·subst hgh
   have hlam:lam=subst g (derivative R (wSer B)):=v154 B hg
   have hweq:=v116 B
   have hd:=congrArg (derivative R) hweq
   have hd4:derivative R (4:PS R)=0:=by
    rw[show (4:PS R)=C 4 from (map_ofNat C 4).symm,derivative_C]
   simp only[map_add,Derivation.leibniz,derivative_pow,derivative_X,derivative_C,hd4,smul_eq_mul] at hd
   have hdg:=congrArg (substAlgHom hgs) hd
   simp only[map_add,map_mul,map_pow,map_ofNat,map_natCast,map_one,map_zero,substAlgHom_X,csZ0 hgs,subst_C',← hlam,hwg] at hdg
   have hP'g : 3*c3*g^2+2*(4+2*C B*lam)*nu*g+(C B*nu^2 - lam)=0:=by
    dsimp[c3,v9]
    linear_combination -hdg
   dsimp[alpha];linear_combination hP'g - 2*g*hc2
  ·have hPh:c3*h^3+(4+2*C B*lam)*nu*h^2+(C B*nu^2 - lam)*h - nu=0:=by
    have hweq:=congrArg (substAlgHom hhs) (v116 B)
    simp only[map_add,map_mul,map_pow,map_ofNat,substAlgHom_X,csZ0 hhs,subst_C',hwh] at hweq
    dsimp[c3,v9];linear_combination -hweq
   have hlin_h:alpha*h+beta=0:=by
    have:=hlin h;rw[hPh] at this;linear_combination -this
   have hmul:alpha*(g - h)=0:=by linear_combination hlin_g - hlin_h
   exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hgh)
 have hbeta:beta=0:=by rw[halpha,zero_mul,zero_add] at hlin_g;exact hlin_g
 refine ⟨hc2,?_,?_⟩
 ·dsimp[alpha] at halpha;linear_combination -halpha
 ·dsimp[beta] at hbeta;linear_combination hbeta
lemma v153 {R:Type} [CommRing R] [IsDomain R] (B:R) {g h:PS R}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  subst (fadd B g h) (wSer B) =
   v34 B g h*fadd B g h - v56 B g h:=by
 set s:=-fadd B g h
 have hs0:constantCoeff s=0:=by
  dsimp[s];rw[map_neg,v7 B hg hh,neg_zero]
 set lam:=v34 B g h
 set nu:=v56 B g h
 set W:PS R:=lam*s+nu
 have hW0:constantCoeff W=0:=by
  have hnu:constantCoeff nu=0:=by
   simp[nu,v56,v3 hg (v31 B),hg]
  simp[W,lam,v59,hnu]
 have ⟨hc2,hc1,hc0⟩:=v82 B hg hh
 have hWeq:W=s^3+4*s^2*W+C B*s*W^2:=by
  dsimp[W,s,lam,nu,v9] at hc2 hc1 hc0 ⊢
  linear_combination -(s^2*hc2 - s*hc1+hc0)
 have hws:W=subst s (wSer B):=v133 B hs0 hW0 hWeq
 have hfs:HasSubst (fadd B g h) :=
  hsZ0 (v7 B hg hh)
 have hneg:HasSubst (-X:PS R) :=
  hsZ0 (by simp)
 have hs_eq:subst s (wSer B)=-subst (fadd B g h) (wSer B):=by
  have h1:s=subst (fadd B g h) (-X:PS R):=by
   dsimp[s];rw[← csZ0 hfs,map_neg,substAlgHom_X]
  rw[h1,← subst_comp_subst_apply hneg hfs,v130,← csZ0 hfs,map_neg,csZ0 hfs]
 rw[hs_eq] at hws
 dsimp[W,s,lam,nu] at hws
 linear_combination hws
def LSer {F:Type} [Field F] (B:F):PS F :=
 PowerSeries.mk fun n=>if n=0 then 0 else (n:F)⁻¹*coeff (n - 1) (v1 B)
lemma v10 {F:Type} [Field F] (B:F) :
  constantCoeff (LSer B)=0:=by
 rw[← czZ0];dsimp[LSer];rw[coeff_mk];simp
lemma v24 {F:Type} [Field F] [CharZero F] (B:F) :
  derivative F (LSer B)=v1 B:=by
 ext n
 rw[coeff_derivative]
 dsimp[LSer];rw[coeff_mk,if_neg (Nat.succ_ne_zero n),Nat.add_sub_cancel]
 have hne:((n+1:ℕ):F)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
 rw[show ((n:F)+1)=((n+1:ℕ):F) by push_cast;ring,mul_comm _ ((n+1:ℕ):F),← mul_assoc,mul_inv_cancel₀ hne,one_mul]
lemma v159 {F:Type} [Field F] [CharZero F] (B:F) :
  subst (-X) (LSer B)=-LSer B:=by
 have hsub:HasSubst (-X:PS F) :=
  hsZ0 (by simp)
 ext n
 induction n with
 | zero =>
  rw[czZ0,v3 (by simp) (v10 B),map_neg,v10,neg_zero]
 | succ k =>
  have hd:derivative F (subst (-X) (LSer B)) =
    derivative F (-LSer B):=by
   rw[derivative_subst hsub,v24,v98,map_neg,derivative_X,map_neg,v24];ring
  have hc:=congrArg (coeff k) hd
  rw[coeff_derivative,coeff_derivative] at hc
  have hne:((k:F)+1)≠0:=by
   rw[show (k:F)+1=((k+1:ℕ):F) by push_cast;ring]
   exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  exact mul_right_cancel₀ hne hc
lemma v88 {F:Type} [Field F] [CharZero F] {f g:PS F}
  (h0:constantCoeff f=constantCoeff g)
  (hd:derivative F f=derivative F g):f=g:=by
 ext n
 cases n with
 | zero=>rw[czZ0];exact h0
 | succ k =>
  have hc:=congrArg (coeff k) hd
  rw[coeff_derivative,coeff_derivative] at hc
  have hne:((k:F)+1)≠0:=by
   rw[show (k:F)+1=((k+1:ℕ):F) by push_cast;ring]
   exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  exact mul_right_cancel₀ hne hc
lemma v121 {F:Type} [Field F] [CharZero F] (B:F) {g h:PS F}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0)
  (hL:subst g (LSer B)=subst h (LSer B)):g=h:=by
 have hL1:coeff 1 (LSer B)=1:=by
  dsimp[LSer];rw[coeff_mk,if_neg one_ne_zero,Nat.sub_self,czZ0,v16];simp
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  cases n with
  | zero=>rw[czZ0,hg,hh]
  | succ k =>
   have hc:=congrArg (coeff (k+1)) hL
   rw[v5 _ hg (le_refl _),v5 _ hh (le_refl _)] at hc
   simp only[sum_range_succ',Nat.zero_add,pow_one,czZ0,v10,zero_mul,add_zero,hL1,one_mul] at hc
   have htail:∀ d∈range k,coeff (d+1+1) (LSer B)*coeff (k+1) (g^(d+1+1)) =
     coeff (d+1+1) (LSer B)*coeff (k+1) (h^(d+1+1)):=by
    intro d _
    congr 1
    have hpow_eq:∀ m:ℕ,2≤ m→ ∀ r≤ k+1,coeff r (g^m)=coeff r (h^m):=by
     intro m hm
     induction m with
     | zero=>omega
     | succ m ihm =>
      intro r hr
      rw[pow_succ,pow_succ,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl;intro i hi;rw[mem_range] at hi
      by_cases hir:i=r
      ·subst hir;rw[Nat.sub_self,czZ0,hg,hh,mul_zero,mul_zero]
      ·by_cases hi0:i=0
       ·subst hi0;rw[czZ0,map_pow,map_pow,hg,hh,zero_pow (by omega),zero_mul,zero_mul]
       ·have h1:coeff (r - i) g=coeff (r - i) h:=ih (r - i) (by omega)
        have h2:coeff i (g^m)=coeff i (h^m):=by
         by_cases hm1:m=1
         ·subst hm1;rw[pow_one,pow_one];exact ih i (by omega)
         ·exact ihm (by omega) i (by omega)
        rw[h1,h2]
    exact hpow_eq (d+1+1) (by omega) (k+1) (le_refl _)
   rw[sum_congr rfl htail] at hc
   exact add_left_cancel hc
lemma v87 {F:Type} [Field F] [CharZero F] (B:F) {g h:PS F}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  subst (fadd B g h) (LSer B) =
   subst g (LSer B)+subst h (LSer B):=by
 classical
 by_cases hg0:g=0
 ·subst hg0
  rw[v142 B hh,subst_zero_of_constantCoeff_zero (v10 B),zero_add]
 by_cases hh0:h=0
 ·subst hh0
  rw[v67 B hg,subst_zero_of_constantCoeff_zero (v10 B),add_zero]
 set s:=-fadd B g h
 have hs0:constantCoeff s=0:=by
  dsimp[s];rw[map_neg,v7 B hg hh,neg_zero]
 have hgs:HasSubst g:=hsZ0 hg
 have hhs:HasSubst h:=hsZ0 hh
 have hfs:HasSubst (fadd B g h) :=
  hsZ0 (v7 B hg hh)
 suffices hsum:subst g (v1 B)*derivative F g +
   subst h (v1 B)*derivative F h +
   subst s (v1 B)*derivative F s=0 by
  apply v88
  ·rw[v3 (v7 B hg hh) (v10 B),map_add,v3 hg (v10 B),v3 hh (v10 B),add_zero]
  ·rw[derivative_subst hfs,map_add,derivative_subst hgs,derivative_subst hhs,v24]
   have hωs:subst s (v1 B)=subst (fadd B g h) (v1 B):=by
    have hneg:HasSubst (-X:PS F) :=
     hsZ0 (by simp)
    have h1:s=subst (fadd B g h) (-X:PS F):=by
     dsimp[s];rw[← csZ0 hfs,map_neg,substAlgHom_X]
    rw[h1,← subst_comp_subst_apply hneg hfs,v98]
   have hs':derivative F s=-derivative F (fadd B g h):=by
    dsimp[s];rw[map_neg]
   rw[hωs,hs'] at hsum
   linear_combination -hsum
 set lam:=v34 B g h
 set nu:=v56 B g h
 set c3:=v9 B g h
 have ⟨hc2,hc1,hc0⟩:=v82 B hg hh
 have hwg:subst g (wSer B)=lam*g+nu:=by dsimp[nu,v56];ring
 have hwh:subst h (wSer B)=lam*h+nu:=by
  have h1:=v30 B hg hh;linear_combination hwg - h1
 have hws:subst s (wSer B)=lam*s+nu:=by
  have hf:=v153 B hg hh
  have hneg:HasSubst (-X:PS F) :=
   hsZ0 (by simp)
  have h1:s=subst (fadd B g h) (-X:PS F):=by
   dsimp[s];rw[← csZ0 hfs,map_neg,substAlgHom_X]
  calc
   subst s (wSer B)
    = subst (subst (fadd B g h) (-X:PS F)) (wSer B):=by rw[h1]
   _=subst (fadd B g h) (subst (-X:PS F) (wSer B)):=by
     rw[← subst_comp_subst_apply hneg hfs]
   _=-subst (fadd B g h) (wSer B):=by
     rw[v130,← csZ0 hfs,map_neg,csZ0 hfs]
   _=lam*s+nu:=by rw[hf];dsimp[s,lam,nu];ring
 have hd4:derivative F (4:PS F)=0:=by
  rw[show (4:PS F)=C 4 from (map_ofNat C 4).symm,derivative_C]
 have hd2:derivative F (2:PS F)=0:=by
  rw[show (2:PS F)=C 2 from (map_ofNat C 2).symm,derivative_C]
 have hdc3:derivative F c3=(4+2*C B*lam)*derivative F lam:=by
  have h0:c3=1+4*lam+C B*lam^2:=rfl
  have hd:=congrArg (derivative F) h0
  simp only[map_add,Derivation.leibniz,PowerSeries.derivative_one,derivative_C,derivative_pow,hd4,smul_eq_mul] at hd
  linear_combination hd
 have hsd:derivative F s=-derivative F (fadd B g h):=by
  dsimp[s];rw[map_neg]
 have hdc2:derivative F c3*(g+h+s)+c3*(derivative F g+derivative F h+derivative F s) =
   -(2*C B*derivative F lam*nu+(4+2*C B*lam)*derivative F nu):=by
  have hd:=congrArg (derivative F) hc2
  simp only[map_neg,map_add,Derivation.leibniz,derivative_C,hd4,hd2,smul_eq_mul] at hd
  linear_combination hd+c3*hsd
 have hdc1:derivative F c3*(g*h+h*s+s*g)+c3*(derivative F g*(h+s)+derivative F h*(s+g)+derivative F s*(g+h)) =
   2*C B*nu*derivative F nu - derivative F lam:=by
  have hd:=congrArg (derivative F) hc1
  simp only[map_sub,map_add,map_neg,Derivation.leibniz,derivative_C,derivative_pow,smul_eq_mul] at hd
  linear_combination hd+c3*(g+h)*hsd
 have hdc0:derivative F c3*(g*h*s)+c3*(derivative F g*h*s+g*derivative F h*s+g*h*derivative F s)=derivative F nu:=by
  have hd:=congrArg (derivative F) hc0
  simp only[map_neg,Derivation.leibniz,smul_eq_mul] at hd
  linear_combination hd+c3*g*h*hsd
 have hmaster:∀ T:PS F,c3*(derivative F g*(T - h)*(T - s)+derivative F h*(T - g)*(T - s)+derivative F s*(T - g)*(T - h)) -
   derivative F c3*(T - g)*(T - h)*(T - s) =
   (1 - 4*T^2 - 2*C B*T*(lam*T+nu))*(derivative F lam*T+derivative F nu):=by
  intro T
  linear_combination -(T^3*hdc3 - T^2*hdc2+T*hdc1 - hdc0)
 have hden_eq:∀ {r:PS F} (hr:constantCoeff r=0),
   subst r (wSer B)=lam*r+nu →
   subst r (v15 B)=1 - 4*r^2 - 2*C B*r*(lam*r+nu):=by
  intro r hr hwr
  have hrs:HasSubst r:=hsZ0 hr
  rw[← csZ0 hrs]
  simp only[v15,map_sub,map_one,map_mul,map_pow,map_ofNat,substAlgHom_X,csZ0 hrs,subst_C',hwr]
 have hω_mul:∀ {r:PS F} (hr:constantCoeff r=0),
   subst r (v1 B)*subst r (v15 B)=1:=by
  intro r hr
  have hrs:HasSubst r:=hsZ0 hr
  rw[← PowerSeries.subst_mul hrs,v26,← csZ0 hrs,map_one]
 have hmg:c3*derivative F g*(g - h)*(g - s) =
   subst g (v15 B)*(derivative F lam*g+derivative F nu):=by
  have:=hmaster g;rw[hden_eq hg hwg];linear_combination this
 have hmh:c3*derivative F h*(h - g)*(h - s) =
   subst h (v15 B)*(derivative F lam*h+derivative F nu):=by
  have:=hmaster h;rw[hden_eq hh hwh];linear_combination this
 have hms:c3*derivative F s*(s - g)*(s - h) =
   subst s (v15 B)*(derivative F lam*s+derivative F nu):=by
  have:=hmaster s;rw[hden_eq hs0 hws];linear_combination this
 have hωg:c3*(subst g (v1 B)*derivative F g)*(g - h)*(g - s) =
   derivative F lam*g+derivative F nu:=by
  have h1:=congrArg (subst g (v1 B)*·) hmg
  have h2:subst g (v1 B)*(subst g (v15 B)*(derivative F lam*g+derivative F nu)) =
    derivative F lam*g+derivative F nu:=by
   rw[← mul_assoc,hω_mul hg,one_mul]
  rw[h2] at h1;linear_combination h1
 have hωh:c3*(subst h (v1 B)*derivative F h)*(h - g)*(h - s) =
   derivative F lam*h+derivative F nu:=by
  have h1:=congrArg (subst h (v1 B)*·) hmh
  have h2:subst h (v1 B)*(subst h (v15 B)*(derivative F lam*h+derivative F nu)) =
    derivative F lam*h+derivative F nu:=by
   rw[← mul_assoc,hω_mul hh,one_mul]
  rw[h2] at h1;linear_combination h1
 have hωs:c3*(subst s (v1 B)*derivative F s)*(s - g)*(s - h) =
   derivative F lam*s+derivative F nu:=by
  have h1:=congrArg (subst s (v1 B)*·) hms
  have h2:subst s (v1 B)*(subst s (v15 B)*(derivative F lam*s+derivative F nu)) =
    derivative F lam*s+derivative F nu:=by
   rw[← mul_assoc,hω_mul hs0,one_mul]
  rw[h2] at h1;linear_combination h1
 have hdouble:∀ {a c:PS F} (ha:constantCoeff a=0)
   (hc:constantCoeff c=0) (hac:a≠c),
   subst a (wSer B)=lam*a+nu →
   subst c (wSer B)=lam*c+nu →
   (c3*(a+a+c)=-((4+2*C B*lam)*nu)) →
   (c3*(a*a+a*c+c*a)=C B*nu^2 - lam) →
   (c3*(a*a*c)=nu) →
   2*(subst a (v1 B)*derivative F a) +
    subst c (v1 B)*derivative F c=0:=by
  intro a c ha hc hac hwa hwc hd2' hd1' hd0'
  have hda2:derivative F c3*(2*a+c)+c3*(2*derivative F a+derivative F c) =
    -(2*C B*derivative F lam*nu+(4+2*C B*lam)*derivative F nu):=by
   have hd:=congrArg (derivative F) hd2'
   simp only[map_neg,map_add,Derivation.leibniz,derivative_C,hd4,hd2,smul_eq_mul] at hd
   linear_combination hd
  have hda1:derivative F c3*(a^2+2*a*c)+c3*(2*a*derivative F a+2*derivative F a*c+2*a*derivative F c) =
    2*C B*nu*derivative F nu - derivative F lam:=by
   have hd:=congrArg (derivative F) hd1'
   simp only[map_sub,map_add,Derivation.leibniz,derivative_C,derivative_pow,smul_eq_mul] at hd
   linear_combination hd
  have hda0:derivative F c3*(a^2*c)+c3*(2*a*derivative F a*c+a^2*derivative F c) =
    derivative F nu:=by
   have hd:=congrArg (derivative F) hd0'
   simp only[Derivation.leibniz,smul_eq_mul] at hd
   linear_combination hd
  have hma:(1 - 4*a^2 - 2*C B*a*(lam*a+nu))*(derivative F lam*a+derivative F nu)=0:=by
   linear_combination a^3*hdc3 - a^2*hda2+a*hda1 - hda0
  have hln0:derivative F lam*a+derivative F nu=0:=by
   rw[← hden_eq ha hwa] at hma
   have h1:=congrArg (subst a (v1 B)*·) hma
   rw[← mul_assoc,hω_mul ha,one_mul,mul_zero] at h1;exact h1
  have hmc:c3*derivative F c*(c - a)^2 =
    subst c (v15 B)*(derivative F lam*c+derivative F nu):=by
   rw[hden_eq hc hwc]
   linear_combination -(c^3*hdc3 - c^2*hda2+c*hda1 - hda0)
  have hωc_eq:c3*(subst c (v1 B)*derivative F c)*(c - a)^2 =
    derivative F lam*(c - a):=by
   have h1:=congrArg (subst c (v1 B)*·) hmc
   have h2:subst c (v1 B)*(subst c (v15 B)*(derivative F lam*c+derivative F nu)) =
     derivative F lam*c+derivative F nu:=by
    rw[← mul_assoc,hω_mul hc,one_mul]
   rw[h2] at h1;linear_combination h1+hln0
  have hωc:c3*(subst c (v1 B)*derivative F c)*(c - a) =
    derivative F lam:=by
   have h1:(c3*(subst c (v1 B)*derivative F c)*(c - a) -
     derivative F lam)*(c - a)=0:=by
    linear_combination hωc_eq
   exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hac.symm))
  have hTa : 2*c3*derivative F a*(c - a) =
    -(subst a (v15 B))*derivative F lam:=by
   rw[hden_eq ha hwa]
   linear_combination (3*a^2*hdc3 - 2*a*hda2+hda1)+(8*a+2*C B*(2*lam*a+nu))*hln0
  have hωa : 2*c3*(subst a (v1 B)*derivative F a)*(c - a) =
    -derivative F lam:=by
   have h1:=congrArg (subst a (v1 B)*·) hTa
   have h2:subst a (v1 B)*(-(subst a (v15 B))*derivative F lam) =
     -derivative F lam:=by
    rw[neg_mul,mul_neg,← mul_assoc,hω_mul ha,one_mul]
   rw[h2] at h1;linear_combination h1
  have htot:c3*(c - a)*(2*(subst a (v1 B)*derivative F a) +
    subst c (v1 B)*derivative F c)=0:=by
   linear_combination hωa+hωc
  have hc3_ne:c3≠0:=(v6 B g h).ne_zero
  exact (mul_eq_zero.mp htot).resolve_left (mul_ne_zero hc3_ne (sub_ne_zero.mpr hac.symm))
 have hc3_ne:c3≠0:=(v6 B g h).ne_zero
 by_cases hgh:g=h
 ·subst hgh
  have hgs_ne:g≠s:=by
   intro heq
   have hmin:∃ k:ℕ,coeff k g≠0∧∀ j < k,coeff j g=0:=by
    have hex:∃ k:ℕ,coeff k g≠0:=by
     by_contra hall;push Not at hall;exact hg0 (PowerSeries.ext hall)
    exact ⟨Nat.find hex,Nat.find_spec hex,fun j hj=>not_not.mp (Nat.find_min hex hj)⟩
   obtain ⟨k,hgk,hlt⟩:=hmin
   have hk1 : 1≤ k:=by
    by_contra h;have hk0:k=0:=by omega
    subst hk0;exact hgk (by rw[czZ0];exact hg)
   have hmul_zero:∀ {a b:PS F},(∀ j < k,coeff j a=0)→ constantCoeff b=0 →
     coeff k (a*b)=0:=by
    intro a b ha hb
    rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_eq_zero;intro i hi;rw[mem_range] at hi
    by_cases hik:i=k
    ·subst hik;rw[Nat.sub_self,czZ0,hb,mul_zero]
    ·rw[ha i (by omega),zero_mul]
   have hnu_k:coeff k nu=0:=by
    dsimp[nu,v56];rw[map_sub]
    have hlg:coeff k (v34 B g g*g)=0:=by
     rw[mul_comm];exact hmul_zero hlt (v59 B g g)
    rw[hlg,sub_zero,v5 _ hg (le_refl _)]
    apply sum_eq_zero;intro d hd
    cases d with
    | zero=>simp[v19,v18]
    | succ d =>
     cases d with
     | zero=>simp[v19,v18]
     | succ d =>
      rw[pow_succ,hmul_zero (a:=g^(d+1)) (b:=g) (fun j hj=>by
       cases d with
       | zero=>rw[pow_one];exact hlt j hj
       | succ r =>
        have:∀ m,1≤ m→ ∀ j < k,coeff j (g^m)=0:=by
         intro m hm
         induction m with
         | zero=>omega
         | succ m ihm =>
          intro j hj
          rw[pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          apply sum_eq_zero;intro i hi;rw[mem_range] at hi
          exact by rw[hlt (j - i) (by omega),mul_zero]
        exact this (r+2) (by omega) j hj) hg,mul_zero]
   have hnu_lt:∀ j < k,coeff j nu=0:=by
    intro j hj
    dsimp[nu,v56];rw[map_sub]
    have h1:coeff j (subst g (wSer B))=0:=by
     rw[v5 _ hg (le_refl _)]
     apply sum_eq_zero;intro d _
     cases d with
     | zero=>simp[v19,v18]
     | succ d =>
      rw[pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have : ∑ i∈range (j+1),coeff i (g^d)*coeff (j - i) g=0:=by
       apply sum_eq_zero;intro i hi;rw[mem_range] at hi
       rw[hlt (j - i) (by omega),mul_zero]
      rw[this,mul_zero]
    have h2:coeff j (lam*g)=0:=by
     rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
     apply sum_eq_zero;intro i hi;rw[mem_range] at hi
     rw[hlt (j - i) (by omega),mul_zero]
    rw[h1,h2,sub_zero]
   have h3g:c3*(3*g)=-((4+2*C B*lam)*nu):=by
    have hs_eq : -fadd B g g=g:=heq.symm
    linear_combination hc2 - c3*hs_eq
   have hc3k:=congrArg (coeff k) h3g
   have hL:coeff k (c3*(3*g))=3*coeff k g:=by
    rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_eq_single 0]
    ·rw[Nat.sub_zero,czZ0,v66,one_mul,show (3:PS F)*g=C 3*g by rw[map_ofNat],coeff_C_mul]
    ·intro i hi hi0;rw[mem_range] at hi
     rw[show (3:PS F)*g=C 3*g by rw[map_ofNat],coeff_C_mul,hlt (k - i) (by omega),mul_zero,mul_zero]
    ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
   have hR:coeff k (-((4+2*C B*lam)*nu))=0:=by
    rw[map_neg,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : ∑ i∈range (k+1),coeff i (4+2*C B*lam)*coeff (k - i) nu=0:=by
     apply sum_eq_zero;intro i hi;rw[mem_range] at hi
     by_cases hi0:i=0
     ·subst hi0;rw[Nat.sub_zero,hnu_k,mul_zero]
     ·rw[hnu_lt (k - i) (by omega),mul_zero]
    rw[this,neg_zero]
   rw[hL,hR] at hc3k
   exact hgk ((mul_eq_zero.mp hc3k).resolve_left (by norm_num))
  have h2:=hdouble hg hs0 hgs_ne hwg hws hc2 hc1 hc0
  linear_combination h2
 ·by_cases hgs_eq:g=s
  ·have hs_eq : -fadd B g h=g:=hgs_eq.symm
   have h2:=hdouble hg hh hgh hwg hwh
    (by linear_combination hc2 - c3*hs_eq)
    (by linear_combination hc1 - c3*(h+g)*hs_eq)
    (by linear_combination hc0 - c3*g*h*hs_eq)
   rw[← hgs_eq];linear_combination h2
  ·by_cases hhs_eq:h=s
   ·have hs_eq : -fadd B g h=h:=hhs_eq.symm
    have h2:=hdouble hh hg (Ne.symm hgh) hwh hwg
     (by linear_combination hc2 - c3*hs_eq)
     (by linear_combination hc1 - c3*(h+g)*hs_eq)
     (by linear_combination hc0 - c3*g*h*hs_eq)
    rw[← hhs_eq];linear_combination h2
   ·have htot : -(c3*(g - h)*(h - s)*(s - g))*(subst g (v1 B)*derivative F g +
       subst h (v1 B)*derivative F h +
       subst s (v1 B)*derivative F s)=0:=by
     linear_combination (h - s)*hωg+(s - g)*hωh+(g - h)*hωs
    have hne : -(c3*(g - h)*(h - s)*(s - g))≠0:=by
     rw[neg_ne_zero]
     exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc3_ne (sub_ne_zero.mpr hgh))
      (sub_ne_zero.mpr hhs_eq)) (sub_ne_zero.mpr (Ne.symm hgs_eq))
    exact (mul_eq_zero.mp htot).resolve_left hne
lemma v64 {F:Type} [Field F] [CharZero F] (B:F) (n:ℕ) :
  subst (fmul B n) (LSer B)=(n:PS F)*LSer B:=by
 induction n with
 | zero =>
  simp[fmul,subst_zero_of_constantCoeff_zero (v10 B)]
 | succ n ih =>
  have hX:subst (X:PS F) (LSer B)=LSer B:=by
   ext k
   rw[v5 _ (by simp) (le_refl _),sum_eq_single k]
   ·rw[coeff_X_pow,if_pos rfl,mul_one]
   ·intro d _ hne;rw[coeff_X_pow,if_neg (Ne.symm hne),mul_zero]
   ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
  rw[fmul,v87 B (v0 B n) (by simp),ih,hX,Nat.cast_succ];ring
lemma fmul_subst {F:Type} [Field F] [CharZero F] (B:F) (n:ℕ) {g:PS F}
  (hg:constantCoeff g=0) :
  subst g (fmul B n) =
   Nat.rec 0 (fun _ acc=>fadd B acc g) n:=by
 induction n with
 | zero =>
  have hgs:HasSubst g:=hsZ0 hg
  rw[fmul,← csZ0 hgs,map_zero];rfl
 | succ n ih =>
  have hgs:HasSubst g:=hsZ0 hg
  rw[fmul,v147 B hg (v0 B n) (by simp),ih,subst_X hgs]
lemma v167 {F:Type} [Field F] [CharZero F] (B:F) (m n:ℕ) :
  subst (fmul B n) (fmul B m)=fmul B (m*n):=by
 have hns:HasSubst (fmul B n) :=
  hsZ0 (v0 B n)
 have hms:HasSubst (fmul B m) :=
  hsZ0 (v0 B m)
 apply v121 B (v3 (v0 B n) (v0 B m))
  (v0 B (m*n))
 rw[← subst_comp_subst_apply hms hns,v64,← csZ0 hns,map_mul,map_natCast,csZ0 hns,v64,v64,Nat.cast_mul];ring
end FormalGroup
section CMAndFrobenius
instance Q4.instDecidableEq {R:Type} [DecidableEq R]:DecidableEq (Q4 R)
 | ⟨a1,b1,c1,d1⟩,⟨a2,b2,c2,d2⟩ =>
  if h1:a1=a2 then if h2:b1=b2 then if h3:c1=c2 then if h4:d1=d2 then
   isTrue (by subst h1 h2 h3 h4;rfl)
  else isFalse (by intro h;cases h;exact h4 rfl)
  else isFalse (by intro h;cases h;exact h3 rfl)
  else isFalse (by intro h;cases h;exact h2 rfl)
  else isFalse (by intro h;cases h;exact h1 rfl)
abbrev v22:=List (Q4 ℤ)
def qAdd:v22→ v22→ v22
 | [],q=>q
 | p,[]=>p
 | a :: as,b :: bs=>(a+b) :: qAdd as bs
def qNeg (p:v22):v22:=p.map (-·)
def qSub (p q:v22):v22:=qAdd p (qNeg q)
def v76 (c:Q4 ℤ) (p:v22):v22:=p.map (c*·)
def qMul:v22→ v22→ v22
 | [],_=>[]
 | a :: as,q=>qAdd (v76 a q) (0 :: qMul as q)
def v63 (k:ℕ):v22→ v22
 | []=>[]
 | a :: as=>((k:Q4 ℤ)*a) :: v63 (k+1) as
def v81:v22→ v22
 | []=>[]
 | _ :: as=>v63 1 as
def v163 (p:v22):v22:=(p.reverse.dropWhile (· == 0)).reverse
def qEq (p q:v22):Bool:=v163 p == v163 q
def v4 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R):v22→ Pl R
 | []=>0
 | a :: as=>Polynomial.C (φ a)+Polynomial.X*v4 φ as
lemma v60 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p q:v22) :
  v4 φ (qAdd p q)=v4 φ p+v4 φ q:=by
 induction p generalizing q with
 | nil=>simp[qAdd,v4]
 | cons a as ih =>
  cases q with
  | nil=>simp[qAdd,v4]
  | cons b bs =>
   simp only[qAdd,v4,map_add,ih bs];ring
lemma v96 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p:v22) :
  v4 φ (qNeg p)=-v4 φ p:=by
 induction p with
 | nil=>simp[qNeg,v4]
 | cons a as ih =>
  simp only[qNeg,List.map_cons,v4,map_neg]
  change -Polynomial.C (φ a)+Polynomial.X*v4 φ (qNeg as)=_
  rw[ih];ring
lemma v146 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p q:v22) :
  v4 φ (qSub p q)=v4 φ p - v4 φ q:=by
 rw[qSub,v60,v96,sub_eq_add_neg]
lemma v77 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (c:Q4 ℤ) (p:v22) :
  v4 φ (v76 c p)=Polynomial.C (φ c)*v4 φ p:=by
 induction p with
 | nil=>simp[v76,v4]
 | cons a as ih =>
  simp only[v76,List.map_cons,v4,map_mul]
  change Polynomial.C (φ c)*Polynomial.C (φ a)+Polynomial.X*v4 φ (v76 c as)=_
  rw[ih];ring
lemma v40 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p q:v22) :
  v4 φ (qMul p q)=v4 φ p*v4 φ q:=by
 induction p with
 | nil=>simp[qMul,v4]
 | cons a as ih =>
  simp only[qMul,v60,v77,v4,map_zero,zero_add,ih];ring
lemma v140 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (k:ℕ) (hk : 1≤ k) (p:v22) :
  Polynomial.X^(k - 1)*v4 φ (v63 k p) =
   Polynomial.derivative (Polynomial.X^k*v4 φ p):=by
 induction p generalizing k with
 | nil=>simp[v63,v4]
 | cons a as ih =>
  obtain ⟨m,rfl⟩:∃ m,k=m+1:=⟨k - 1,by omega⟩
  simp only[v63,v4,Nat.add_sub_cancel,map_mul,map_natCast,mul_add]
  have h1:=ih (m+2) (by omega)
  rw[show m+2 - 1=m+1 by omega] at h1
  rw[Polynomial.derivative_add,show Polynomial.X^(m+1)*(Polynomial.X*v4 φ as) =
    Polynomial.X^(m+2)*v4 φ as by ring,
   ← h1,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,Polynomial.derivative_X_pow]
  simp only[Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_add,map_natCast,map_one];ring
lemma v108 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p:v22) :
  v4 φ (v81 p)=Polynomial.derivative (v4 φ p):=by
 cases p with
 | nil=>simp[v81,v4]
 | cons a as =>
  have h:=v140 φ 1 (le_refl 1) as
  simp only[Nat.sub_self,pow_zero,one_mul,pow_one] at h
  simp only[v81,v4,Polynomial.derivative_add,Polynomial.derivative_C,zero_add,h]
lemma v107 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p:v22) :
  v4 φ (p.dropWhile (· == 0)).reverse=v4 φ p.reverse:=by
 induction p with
 | nil=>rfl
 | cons a as ih =>
  by_cases ha:a=0
  ·subst ha
   have h1:((0:Q4 ℤ) :: as).dropWhile (· == 0)=as.dropWhile (· == 0):=by
    simp[List.dropWhile]
   rw[h1,ih,List.reverse_cons]
   have happ:∀ l:v22,v4 φ (l ++ [0])=v4 φ l:=by
    intro l;induction l with
    | nil=>simp[v4]
    | cons x xs ihx=>simp[v4,ihx]
   exact (happ as.reverse).symm
  ·have hbeq:(a == (0:Q4 ℤ))=false:=beq_false_of_ne ha
   have h1:(a :: as).dropWhile (· == 0)=a :: as:=by
    simp[List.dropWhile,hbeq]
   rw[h1]
lemma v132 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p:v22) :
  v4 φ (v163 p)=v4 φ p:=by
 dsimp[v163]
 rw[v107,List.reverse_reverse]
lemma v41 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) {p q:v22}
  (h:qEq p q=true):v4 φ p=v4 φ q:=by
 have h1:v163 p=v163 q:=beq_iff_eq.mp h
 rw[← v132 φ p,← v132 φ q,h1]
def v33:v22:=[⟨5,-2,0,0⟩,⟨5,-1,0,0⟩,⟨1,0,0,0⟩]
def v12:v22:=[⟨-2,1,0,0⟩,⟨-5,1,0,0⟩,⟨0,1,0,0⟩]
def v57:v22:=[⟨-190,85,0,0⟩,⟨-255,115,0,0⟩,⟨-150,69,0,0⟩,⟨-90,26,0,0⟩,
 ⟨-60,5,0,0⟩,⟨-15,3,0,0⟩,⟨0,1,0,0⟩]
def X_L:v22:=[0,1]
def N0_L:v22:=qNeg (qMul X_L (qMul v33 v33))
def D0_L:v22:=qMul v12 v12
def v134:v22:=[0,Q4.BEl,4,1]
def v157:v22:=[-Q4.BEl,0,1]
def v171:v22:=[⟨15,3,0,0⟩,⟨-5,-5,0,0⟩]
def v177:v22:=[⟨17,1,0,0⟩,⟨5,1,0,0⟩]
def v166:v22:=[0,⟨8,-4,0,0⟩,⟨0,-8,0,0⟩,⟨4,0,0,0⟩]
def N1_L:v22:=[⟨-380,170,-190,85⟩,⟨-1950,870,-390,174⟩,⟨-2910,1320,-195,84⟩,
 ⟨-2020,900,-20,36⟩,⟨-780,270,-30,27⟩,⟨-150,30,-30,6⟩,⟨-10,0,-5,0⟩]
def D1_L:v22:=[0,⟨810,-360,0,0⟩,⟨1500,-660,-60,12⟩,⟨920,-540,-80,0⟩,
 ⟨300,-180,60,36⟩,⟨90,0,0,0⟩]
def v155:v22:=[⟨194560,87040,-97280,-43520⟩,⟨-1408140,-628320,-1705140,-763464⟩,
 ⟨-16782890,-7503820,218320,96470⟩,⟨4054840,1814200,7118200,3182824⟩,⟨3804400,1701530,-1059350,-473836⟩]
def v156:v22:=[⟨191880,87650,9540,4154⟩,⟨-1440405,-639620,707310,314941⟩,
 ⟨-3062070,-1365540,-2742930,-1228668⟩,⟨5797220,2594470,-3362470,-1504640⟩,⟨4501760,2013740,-271420,-121504⟩,⟨716975,320680,93650,41881⟩]
def v165:v22:=[⟨17050,-7625,-68200,30500⟩,⟨230100,-102900,-199500,89220⟩,
 ⟨503075,-225000,-230300,102960⟩,⟨467400,-210600,-136200,61560⟩,⟨214700,-83450,-48800,16280⟩,0,⟨12150,47800,-16200,-16240⟩,⟨5400,25800,-5400,-9240⟩,⟨-8150,2275,200,-2620⟩,⟨-2100,-300,300,-420⟩,⟨-25,0,100,0⟩]
lemma v122 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R):v4 φ X_L=Polynomial.X:=by
 simp[X_L,v4]
lemma v90 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  v4 φ v134=Polynomial.X^3+4*Polynomial.X^2+Polynomial.C (φ Q4.BEl)*Polynomial.X:=by
 simp only[v134,v4,map_zero,map_one,map_ofNat];ring
lemma v141 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  v4 φ v157=Polynomial.X^2 - Polynomial.C (φ Q4.BEl):=by
 simp only[v157,v4,map_neg,map_zero,map_one];ring
lemma v178 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  let N0:=v4 φ N0_L
  let D0:=v4 φ D0_L
  let R05:=v4 φ v57
  25*(N0^3+4*N0^2*D0+Polynomial.C (φ Q4.BEl)*N0*D0^2) =
   -5*(Polynomial.X^3+4*Polynomial.X^2+Polynomial.C (φ Q4.BEl)*Polynomial.X)*R05^2:=by
 have h:=v41 φ (p:=v76 25 (qAdd (qAdd (qMul N0_L (qMul N0_L N0_L))
  (v76 4 (qMul N0_L (qMul N0_L D0_L)))) (v76 Q4.BEl (qMul N0_L (qMul D0_L D0_L)))))
  (q:=v76 (-5) (qMul v134 (qMul v57 v57))) (by decide)
 simp only[v77,v60,v40,v90,map_neg,map_ofNat] at h
 linear_combination h
lemma v175 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  Polynomial.derivative (v4 φ N0_L)*v4 φ v12 -
   2*v4 φ N0_L*Polynomial.derivative (v4 φ v12)=-v4 φ v57:=by
 have h:=v41 φ (p:=qSub (qMul (v81 N0_L) v12)
  (v76 2 (qMul N0_L (v81 v12)))) (q:=qNeg v57) (by decide)
 simp only[v146,v40,v108,v77,v96,map_ofNat] at h
 linear_combination h
lemma v169 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  v4 φ v171*v4 φ v33+v4 φ v177*v4 φ v12=16:=by
 have h:=v41 φ (p:=qAdd (qMul v171 v33) (qMul v177 v12))
  (q:=[16]) (by decide)
 simp only[v60,v40,v4,map_ofNat] at h
 linear_combination h
lemma v172 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  v4 φ N0_L+Polynomial.X*v4 φ D0_L =
   (Polynomial.X^2 - Polynomial.C (φ Q4.BEl))*v4 φ v166:=by
 have h:=v41 φ (p:=qAdd N0_L (qMul X_L D0_L)) (q:=qMul v157 v166) (by decide)
 simp only[v60,v40,v122,v141] at h
 exact h
lemma v173 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  let N0:=v4 φ N0_L
  let D0:=v4 φ D0_L
  let Q3:=D0*v4 φ v12
  let numLam:=Polynomial.C (φ Q4.rEl)*v4 φ v57 - 5*Q3
  let diffX:=N0 - Polynomial.X*D0
  let E:=Polynomial.X^3+4*Polynomial.X^2+Polynomial.C (φ Q4.BEl)*Polynomial.X
  (E*numLam^2 - 25*(4*D0+Polynomial.X*D0+N0)*diffX^2)*v4 φ D1_L =
   25*D0*diffX^2*v4 φ N1_L:=by
 let Q3_L:=qMul D0_L v12
 let numLam_L:=qSub (v76 Q4.rEl v57) (v76 5 Q3_L)
 let diffX_L:=qSub N0_L (qMul X_L D0_L)
 let num1_L:=qSub (qMul v134 (qMul numLam_L numLam_L))
  (v76 25 (qMul (qAdd (qAdd (v76 4 D0_L) (qMul X_L D0_L)) N0_L) (qMul diffX_L diffX_L)))
 let den1_L:=v76 25 (qMul D0_L (qMul diffX_L diffX_L))
 have h:=v41 φ (p:=qMul num1_L D1_L) (q:=qMul den1_L N1_L) (by decide)
 simp only[num1_L,den1_L,numLam_L,diffX_L,Q3_L,v40,v146,v60,v77,v122,v90,map_ofNat] at h
 linear_combination h
lemma v170 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  v4 φ v155*v4 φ N1_L+v4 φ v156*v4 φ D1_L=115200:=by
 have h:=v41 φ (p:=qAdd (qMul v155 N1_L) (qMul v156 D1_L))
  (q:=[115200]) (by decide)
 simp only[v60,v40,v4,map_ofNat] at h
 linear_combination h
lemma v176 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) :
  (v4 φ N1_L)^2+4*v4 φ N1_L*v4 φ D1_L+Polynomial.C (φ Q4.BEl)*(v4 φ D1_L)^2 =
   (Polynomial.X^2 - Polynomial.C (φ Q4.BEl))*v4 φ v165:=by
 have h:=v41 φ (p:=qAdd (qAdd (qMul N1_L N1_L) (v76 4 (qMul N1_L D1_L)))
  (v76 Q4.BEl (qMul D1_L D1_L))) (q:=qMul v157 v165) (by decide)
 simp only[v60,v40,v77,v141,map_ofNat] at h
 linear_combination h
def uSer {R:Type} [CommRing R] (B:R):PS R :=
 PowerSeries.mk fun n=>v18 B (n+3)
lemma v25 {R:Type} [CommRing R] (B:R) :
  wSer B=X^3*uSer B:=by
 ext n
 rw[PowerSeries.coeff_X_pow_mul']
 by_cases h : 3≤ n
 ·rw[if_pos h,v19,uSer,coeff_mk,Nat.sub_add_cancel h]
 ·rw[if_neg h,v19];interval_cases n<;>simp[v18]
lemma v29 {R:Type} [CommRing R] (B:R) :
  constantCoeff (uSer B)=1:=by
 rw[← czZ0,uSer,coeff_mk];simp[v18]
lemma v158 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R) :
  PowerSeries.map φ (uSer B)=uSer (φ B):=by
 ext n;rw[coeff_map,uSer,uSer,coeff_mk,coeff_mk,v84]
lemma uSer_eq {R:Type} [CommRing R] (B:R) :
  uSer B=1+4*X^2*uSer B+C B*X^4*(uSer B)^2:=by
 ext n
 have hw:=congrArg (coeff (n+3)) (v116 B)
 rw[v25] at hw
 have hL:coeff (n+3) (X^3*uSer B)=coeff n (uSer B):=by
  rw[PowerSeries.coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel]
 have hR:coeff (n+3) (X^3+4*X^2*(X^3*uSer B)+C B*X*(X^3*uSer B)^2) =
   coeff n (1+4*X^2*uSer B+C B*X^4*(uSer B)^2):=by
  have h1:X^3+4*X^2*(X^3*uSer B)+C B*X*(X^3*uSer B)^2 =
    X^3*(1+4*X^2*uSer B+C B*X^4*(uSer B)^2):=by ring
  rw[h1,PowerSeries.coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel]
 rw[← hL,← hR];exact hw
def v14 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p:v22) (d:ℕ)
  (z:PS R):PS R :=
 ∑ i∈range (d+1),C (φ (p.getD i 0))*z^(d - i)
lemma v79 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p:v22) (d:ℕ)
  {z:PS R} (hz:constantCoeff z=0) :
  constantCoeff (v14 φ p d z)=φ (p.getD d 0):=by
 dsimp[v14]
 rw[map_sum,sum_eq_single d]
 ·simp
 ·intro i hi hne;rw[mem_range] at hi
  rw[map_mul,map_pow,hz,zero_pow (by omega),mul_zero]
 ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
lemma v101 {R S:Type} [CommRing R] [CommRing S] (φ:Q4 ℤ →+* R) (ψ:R →+* S)
  (p:v22) (d:ℕ) (z:PS R) :
  PowerSeries.map ψ (v14 φ p d z)=v14 (ψ.comp φ) p d (PowerSeries.map ψ z):=by
 dsimp[v14]
 rw[map_sum];apply sum_congr rfl;intro i _
 rw[map_mul,map_pow,map_C]
lemma v149 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (p:v22) :
  v4 φ p=∑ i∈range p.length,Polynomial.C (φ (p.getD i 0))*Polynomial.X^i:=by
 induction p with
 | nil=>simp[v4]
 | cons a as ih =>
  simp only[List.length_cons,sum_range_succ',v4,ih,List.getD_cons_zero,List.getD_cons_succ,pow_zero,mul_one,mul_sum]
  rw[add_comm];congr 1
  apply sum_congr rfl;intro i _
  rw[pow_succ];ring
lemma v20 {F:Type} [Field F] (φ:Q4 ℤ →+* F) (p:v22) (d:ℕ)
  (hlen:p.length≤ d+1) (z:PS F) (hz:z≠0) :
  let L:=FractionRing (PS F)
  let ι:PS F →+* L:=algebraMap (PS F) L
  let x:L:=(ι z)⁻¹
  ι (v14 φ p d z)=(ι z)^d*Polynomial.aeval x (v4 φ p):=by
 intro L ι x
 have hiz : ι z≠0:=by
  intro h;exact hz (IsFractionRing.injective (PS F) L (by rwa [map_zero]))
 rw[v149,map_sum,mul_sum]
 dsimp[v14];rw[map_sum]
 have hsub:range p.length ⊆ range (d+1):=Finset.range_mono hlen
 rw[← Finset.sum_subset hsub]
 ·apply sum_congr rfl;intro i hi;rw[mem_range] at hi
  rw[map_mul,map_pow,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
  have hC : ι (C (φ (p.getD i 0)))=algebraMap F L (φ (p.getD i 0)):=rfl
  have hinv:(ι z)^i*x^i=1:=by
   dsimp[x];rw[← mul_pow,mul_inv_cancel₀ hiz,one_pow]
  have hd_eq:(d - i)+i=d:=by omega
  rw[hC]
  calc
   algebraMap F L (φ (p.getD i 0))*(ι z)^(d - i)
    = (ι z)^(d - i)*((ι z)^i*x^i)*algebraMap F L (φ (p.getD i 0)):=by
      rw[hinv,mul_one,mul_comm]
   _=(ι z)^((d - i)+i)*(algebraMap F L (φ (p.getD i 0))*x^i):=by rw[pow_add];ring
   _=(ι z)^d*(algebraMap F L (φ (p.getD i 0))*x^i):=by rw[hd_eq]
 ·intro i hi hnot;rw[mem_range] at hi hnot
  have hget:p.getD i 0=0:=by
   simp[List.getD,List.getElem?_eq_none (by omega:p.length≤ i)]
  rw[hget,map_zero,map_zero,zero_mul,map_zero]
lemma v93 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) :
  IsUnit (φ Q4.sEl):=by
 have hsq : φ Q4.sEl*φ Q4.sEl=φ 5:=by rw[← map_mul,← sq,Q4.sEl_sq]
 exact isUnit_of_mul_isUnit_left (hsq.symm ▸ h5)
lemma v120 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) :
  IsUnit (φ Q4.rEl):=by
 have hsq : φ Q4.rEl*(-φ Q4.rEl)=φ 5:=by
  rw[mul_neg,← map_mul,← sq,Q4.rEl_sq,map_neg,neg_neg]
 exact isUnit_of_mul_isUnit_left (hsq.symm ▸ h5)
def zSer {R:Type} [CommRing R] (B:R):PS R :=
 X^2*uSer B
lemma v38 {R:Type} [CommRing R] (B:R) :
  constantCoeff (zSer B)=0:=by simp[zSer]
lemma v131 {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (B:R) :
  PowerSeries.map φ (zSer B)=zSer (φ B):=by simp[zSer,v158]
def αDen {R:Type} [CommRing R] (φ:Q4 ℤ →+* R):PS R :=
 C (φ Q4.rEl)*v14 φ v57 6 (zSer (φ Q4.BEl))
lemma v45 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) :
  IsUnit (αDen φ):=by
 rw[isUnit_iff_constantCoeff]
 dsimp[αDen]
 rw[map_mul,constantCoeff_C,v79 φ v57 6 (v38 _)]
 have hget:v57.getD 6 0=Q4.sEl:=by decide
 rw[hget]
 exact (v120 φ h5).mul (v93 φ h5)
def αSer {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)):PS R :=
 -X*C (φ 5)*(v14 φ v33 2 (zSer (φ Q4.BEl)))^2*v14 φ v12 2 (zSer (φ Q4.BEl))*(((v45 φ h5).unit⁻¹:(PS R)ˣ):PS R)
def v85 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)):PS R :=
 X^3*uSer (φ Q4.BEl)*C (φ 5)*(v14 φ v12 2 (zSer (φ Q4.BEl)))^3*(((v45 φ h5).unit⁻¹:(PS R)ˣ):PS R)
lemma v74 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) :
  αSer φ h5*αDen φ=-X*C (φ 5)*(v14 φ v33 2 (zSer (φ Q4.BEl)))^2*v14 φ v12 2 (zSer (φ Q4.BEl)):=by
 dsimp[αSer]
 rw[mul_assoc,(v45 φ h5).val_inv_mul,mul_one]
lemma v50 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) :
  v85 φ h5*αDen φ=X^3*uSer (φ Q4.BEl)*C (φ 5)*(v14 φ v12 2 (zSer (φ Q4.BEl)))^3:=by
 dsimp[v85]
 rw[mul_assoc,(v45 φ h5).val_inv_mul,mul_one]
lemma v8 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) :
  constantCoeff (αSer φ h5)=0:=by simp[αSer]
lemma v118 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) :
  constantCoeff (v85 φ h5)=0:=by simp[v85]
lemma v129 {R S:Type} [CommRing R] [CommRing S] (φ:Q4 ℤ →+* R) (ψ:R →+* S)
  (h5:IsUnit (φ 5)) (h5':IsUnit ((ψ.comp φ) 5)) :
  PowerSeries.map ψ (αSer φ h5)=αSer (ψ.comp φ) h5':=by
 have hden:PowerSeries.map ψ (αDen φ)=αDen (ψ.comp φ):=by
  dsimp[αDen];rw[map_mul,map_C,v101,v131]
 have h1:=congrArg (PowerSeries.map ψ) (v74 φ h5)
 simp only[map_mul,map_neg,map_pow,map_X,map_C,v101,v131,hden] at h1
 have h2:=v74 (ψ.comp φ) h5'
 have h3:(PowerSeries.map ψ (αSer φ h5) - αSer (ψ.comp φ) h5')*αDen (ψ.comp φ)=0:=by
  change PowerSeries.map ψ (αSer φ h5)*αDen (ψ.comp φ)=_ at h1
  linear_combination h1 - h2
 have h4:=congrArg (fun x:PS S =>
  x*(((v45 (ψ.comp φ) h5').unit⁻¹:(PS S)ˣ):PS S)) h3
 rw[mul_assoc,(v45 (ψ.comp φ) h5').mul_val_inv,mul_one,zero_mul] at h4
 exact sub_eq_zero.mp h4
lemma v151 {R S:Type} [CommRing R] [CommRing S] (φ:Q4 ℤ →+* R) (ψ:R →+* S)
  (h5:IsUnit (φ 5)) (h5':IsUnit ((ψ.comp φ) 5)) :
  PowerSeries.map ψ (v85 φ h5)=v85 (ψ.comp φ) h5':=by
 have hden:PowerSeries.map ψ (αDen φ)=αDen (ψ.comp φ):=by
  dsimp[αDen];rw[map_mul,map_C,v101,v131]
 have h1:=congrArg (PowerSeries.map ψ) (v50 φ h5)
 simp only[map_mul,map_pow,map_X,map_C,v101,v158,v131,hden] at h1
 have h2:=v50 (ψ.comp φ) h5'
 have h3:(PowerSeries.map ψ (v85 φ h5) - v85 (ψ.comp φ) h5')*αDen (ψ.comp φ)=0:=by
  change PowerSeries.map ψ (v85 φ h5)*αDen (ψ.comp φ)=_ at h1
  linear_combination h1 - h2
 have h4:=congrArg (fun x:PS S =>
  x*(((v45 (ψ.comp φ) h5').unit⁻¹:(PS S)ˣ):PS S)) h3
 rw[mul_assoc,(v45 (ψ.comp φ) h5').mul_val_inv,mul_one,zero_mul] at h4
 exact sub_eq_zero.mp h4
lemma v109 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) :
  subst (αSer φ h5) (wSer (φ Q4.BEl))=v85 φ h5:=by
 symm
 apply v133 (φ Q4.BEl) (v8 φ h5) (v118 φ h5)
 set B:=φ Q4.BEl
 set z:=zSer B
 set α:=αSer φ h5
 set Wα:=v85 φ h5
 set L:=FractionRing (PS F)
 let ι:PS F →+* L:=algebraMap (PS F) L
 apply IsFractionRing.injective (PS F) L
 have hz_ne:z≠0:=by
  intro h
  have hc:=congrArg (coeff 2) h
  simp only[z,zSer,PowerSeries.coeff_X_pow_mul',le_refl,↓reduceIte,Nat.sub_self,czZ0,v29,map_zero] at hc
  exact one_ne_zero hc
 have hiz_ne : ι z≠0:=fun h=>hz_ne (IsFractionRing.injective (PS F) L (by rwa [map_zero]))
 have hαDen_ne : ι (αDen φ)≠0:=fun h=>(v45 φ h5).ne_zero
  (IsFractionRing.injective (PS F) L (by rwa [map_zero]))
 set x:L:=(ι z)⁻¹
 have hPu : ι (v14 φ v33 2 z)=(ι z)^2*Polynomial.aeval x (v4 φ v33) :=
  v20 φ v33 2 (by decide) z hz_ne
 have hQu : ι (v14 φ v12 2 z)=(ι z)^2*Polynomial.aeval x (v4 φ v12) :=
  v20 φ v12 2 (by decide) z hz_ne
 have hRu : ι (v14 φ v57 6 z)=(ι z)^6*Polynomial.aeval x (v4 φ v57) :=
  v20 φ v57 6 (by decide) z hz_ne
 have hB_eq : ι (C B)=algebraMap F L B:=rfl
 have hUeq : ι (uSer B)=1+4*ι X^2*ι (uSer B)+algebraMap F L B*ι X^4*ι (uSer B)^2:=by
  have h:=congrArg ι (uSer_eq B)
  simpa [map_add,map_mul,map_pow,map_one,map_ofNat,hB_eq] using h
 have hE_eq:Polynomial.aeval x (v4 φ v134)=ι (uSer B)*x^3:=by
  rw[v90]
  simp only[map_add,map_mul,map_pow,map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X]
  have hzx : ι z*x=1:=mul_inv_cancel₀ hiz_ne
  have hz_def : ι z=ι X^2*ι (uSer B):=by dsimp[z,zSer];rw[map_mul,map_pow]
  have h1:(1+4*ι z+algebraMap F L B*ι z^2)*x^3 =
    x^3+4*x^2+algebraMap F L B*x:=by
   have : ι z*x=1:=hzx
   linear_combination (4*x^2+algebraMap F L B*x+algebraMap F L B*ι z*x^2)*this
  rw[← h1];congr 1
  rw[hz_def];linear_combination -hUeq
 have hN0_eq:Polynomial.aeval x (v4 φ N0_L)=-x*(Polynomial.aeval x (v4 φ v33))^2:=by
  simp only[N0_L,v96,v40,v122,map_neg,map_mul,Polynomial.aeval_X];ring
 have hD0_eq:Polynomial.aeval x (v4 φ D0_L)=(Polynomial.aeval x (v4 φ v12))^2:=by
  simp only[D0_L,v40,map_mul];ring
 have hid1:=congrArg (Polynomial.aeval x) (v178 φ)
 simp only[map_mul,map_add,map_pow,map_neg,map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X] at hid1
 have hr2:(algebraMap F L (φ Q4.rEl))^2=-5:=by
  have h:=congrArg (algebraMap F L ∘ φ) (Q4.rEl_sq (R:=ℤ))
  simpa [map_pow,map_neg,map_ofNat] using h
 have h5_eq : ι (C (φ 5))=5:=by
  change algebraMap F L (φ 5)=5;rw[map_ofNat,map_ofNat]
 have hr_eq : ι (C (φ Q4.rEl))=algebraMap F L (φ Q4.rEl):=rfl
 have hαm:=congrArg ι (v74 φ h5)
 have hWm:=congrArg ι (v50 φ h5)
 have hz_eq:zSer (φ Q4.BEl)=z:=rfl
 simp only[hz_eq,map_mul,map_neg,map_pow,h5_eq,hPu,hQu] at hαm hWm
 have hden_eq : ι (αDen φ)=algebraMap F L (φ Q4.rEl)*((ι z)^6*Polynomial.aeval x (v4 φ v57)):=by
  dsimp[αDen];rw[hz_eq,map_mul,hr_eq,hRu]
 change ι Wα=ι (α^3+4*α^2*Wα+C B*α*Wα^2)
 apply mul_right_cancel₀ (pow_ne_zero 3 hαDen_ne)
 simp only[map_add,map_mul,map_pow,map_ofNat,hB_eq]
 have hlhs : ι Wα*ι (αDen φ)^3=(ι Wα*ι (αDen φ))*ι (αDen φ)^2:=by ring
 have hrhs:(ι α^3+4*ι α^2*ι Wα+algebraMap F L B*ι α*ι Wα^2)*ι (αDen φ)^3 =
   (ι α*ι (αDen φ))^3+4*(ι α*ι (αDen φ))^2*(ι Wα*ι (αDen φ))+algebraMap F L B*(ι α*ι (αDen φ))*(ι Wα*ι (αDen φ))^2:=by ring
 rw[hlhs,hrhs,hαm,hWm,hden_eq]
 have hzx : ι z*x=1:=mul_inv_cancel₀ hiz_ne
 have hz_def : ι z=ι X^2*ι (uSer B):=by dsimp[z,zSer];rw[map_mul,map_pow]
 set P:=Polynomial.aeval x (v4 φ v33)
 set Q:=Polynomial.aeval x (v4 φ v12)
 set R5:=Polynomial.aeval x (v4 φ v57)
 have hE2:x^3+4*x^2+algebraMap F L B*x=ι (uSer B)*x^3:=by
  rw[← hE_eq,v90]
  simp only[map_add,map_mul,map_pow,map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X];rfl
 rw[hN0_eq,hD0_eq] at hid1
 change 25*((-x*P^2)^3+4*(-x*P^2)^2*Q^2+algebraMap F L B*(-x*P^2)*(Q^2)^2) =
   -5*(x^3+4*x^2+algebraMap F L B*x)*R5^2 at hid1
 rw[hE2] at hid1
 have hzx15:(ι z)^15*x^3=(ι z)^12:=by
  have:(ι z)^15*x^3=(ι z)^12*(ι z*x)^3:=by ring
  rw[this,hzx,one_pow,mul_one]
 have hzx14:(ι z)^15*x^2=(ι z)^13:=by
  have:(ι z)^15*x^2=(ι z)^13*(ι z*x)^2:=by ring
  rw[this,hzx,one_pow,mul_one]
 have hzx13:(ι z)^15*x=(ι z)^14:=by
  have:(ι z)^15*x=(ι z)^14*(ι z*x):=by ring
  rw[this,hzx,mul_one]
 have hscaled : 25*(-(ι z)^12*P^6+4*(ι z)^13*P^4*Q^2 -
   algebraMap F L B*(ι z)^14*P^2*Q^4)=-5*ι (uSer B)*(ι z)^12*R5^2:=by
  have h0:=congrArg ((ι z)^15*·) hid1
  calc
   25*(-(ι z)^12*P^6+4*(ι z)^13*P^4*Q^2 -
      algebraMap F L B*(ι z)^14*P^2*Q^4)
    = (ι z)^15*(25*((-x*P^2)^3+4*(-x*P^2)^2*Q^2+algebraMap F L B*(-x*P^2)*(Q^2)^2)):=by
      rw[← hzx15,← hzx14,← hzx13];ring
   _=(ι z)^15*(-5*(ι (uSer B)*x^3)*R5^2):=h0
   _=-5*ι (uSer B)*(ι z)^12*R5^2:=by rw[← hzx15];ring
 linear_combination 5*ι X^3*(ι z)^6*Q^3*(ι (uSer B)*(ι z)^12*R5^2*hr2 - hscaled)+(500*ι X^3*(ι z)^18*P^4*Q^5 -
   125*algebraMap F L B*ι X^3*(ι z)^18*P^2*Q^7*(ι z+ι X^2*ι (uSer B)))*hz_def
lemma v111 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) :
  subst (αSer φ h5) (LSer (φ Q4.BEl)) =
   C (φ Q4.rEl)*LSer (φ Q4.BEl):=by
 set B:=φ Q4.BEl
 set z:=zSer B
 set α:=αSer φ h5
 set Wα:=v85 φ h5
 have hαs:HasSubst α:=hsZ0 (v8 φ h5)
 apply v88
 ·rw[v3 (v8 φ h5) (v10 B),map_mul,v10,mul_zero]
 ·rw[derivative_subst hαs,v24,Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,v24]
  set L:=FractionRing (PS F)
  let ι:PS F →+* L:=algebraMap (PS F) L
  haveI:CharZero L:=⟨fun a b h=>by
   have h1:(a:PS F)=(b:PS F) :=
    IsFractionRing.injective (PS F) L (by simpa using h)
   have h2:=congrArg constantCoeff h1
   simp only[map_natCast] at h2;exact Nat.cast_injective h2⟩
  apply IsFractionRing.injective (PS F) L
  have hz_ne:z≠0:=by
   intro h;have hc:=congrArg (coeff 2) h
   simp only[z,zSer,PowerSeries.coeff_X_pow_mul',le_refl,↓reduceIte,Nat.sub_self,czZ0,v29,map_zero] at hc
   exact one_ne_zero hc
  have hiz_ne : ι z≠0:=fun h=>hz_ne (IsFractionRing.injective (PS F) L (by rwa [map_zero]))
  have hX_ne : ι (X:PS F)≠0:=fun h=>by
   have:(X:PS F)=0:=IsFractionRing.injective (PS F) L (by rwa [map_zero])
   have hc:=congrArg (coeff 1) this;simp at hc
  have hU_ne : ι (uSer B)≠0:=fun h=>by
   have h0:uSer B=0:=IsFractionRing.injective (PS F) L (by rwa [map_zero])
   have hc:=congrArg constantCoeff h0;rw[v29,map_zero] at hc
   exact one_ne_zero hc
  have hQ_ne:v14 φ v12 2 z≠0:=by
   intro h;have hc:=congrArg constantCoeff h
   rw[v79 φ v12 2 (v38 B),map_zero] at hc
   have hget:v12.getD 2 0=Q4.sEl:=by decide
   rw[hget] at hc;exact (v93 φ h5).ne_zero hc
  have hiQ_ne : ι (v14 φ v12 2 z)≠0:=fun h =>
   hQ_ne (IsFractionRing.injective (PS F) L (by rwa [map_zero]))
  have hWα_ne : ι Wα≠0:=by
   intro h
   have h1:=congrArg ι (v50 φ h5)
   rw[map_mul,h,zero_mul] at h1
   have h5_ne : ι (C (φ 5))≠0:=by
    change algebraMap F L (φ 5)≠0;rw[map_ofNat];norm_num
   simp only[map_mul,map_pow] at h1
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hX_ne) hU_ne) h5_ne)
    (pow_ne_zero 3 hiQ_ne) h1.symm
  set P_u:=v14 φ v33 2 z
  set Q_u:=v14 φ v12 2 z
  set R_u:=v14 φ v57 6 z
  have hαW_rel : α*z*Q_u^2=-Wα*P_u^2:=by
   apply mul_right_cancel₀ (v45 φ h5).ne_zero
   have h1:=v74 φ h5
   have h2:=v50 φ h5
   have hz_eq:z=X^2*uSer B:=rfl
   calc
    α*z*Q_u^2*αDen φ
     = (α*αDen φ)*z*Q_u^2:=by ring
    _=(-X*C (φ 5)*P_u^2*Q_u)*(X^2*uSer B)*Q_u^2:=by
      rw[h1,hz_eq]
    _=-(X^3*uSer B*C (φ 5)*Q_u^3)*P_u^2:=by ring
    _=-(Wα*αDen φ)*P_u^2:=by rw[h2]
    _=-Wα*P_u^2*αDen φ:=by ring
  have hD_rev:∀ (p:v22) (d:ℕ),p.length≤ d+1→ 1≤ d →
    z*derivative F (v14 φ p d z) =
     derivative F z*((d:PS F)*v14 φ p d z - v14 φ (v81 p) (d - 1) z):=by
   intro p d hlen hd1
   have hterm:∀ i∈range (d+1),z*derivative F (C (φ (p.getD i 0))*z^(d - i)) =
     derivative F z*(C (φ (p.getD i 0))*((d - i:ℕ):PS F)*z^(d - i)):=by
    intro i hi;rw[mem_range] at hi
    rw[Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,derivative_pow]
    by_cases hid:i=d
    ·subst hid;simp
    ·have hpos : 1≤ d - i:=by omega
     calc
      z*(C (φ (p.getD i 0))*(((d - i:ℕ):PS F)*z^(d - i - 1)*derivative F z))
       = derivative F z*(C (φ (p.getD i 0))*((d - i:ℕ):PS F)*(z^(d - i - 1)*z)):=by ring
      _=_:=by rw[← pow_succ,Nat.sub_add_cancel hpos]
   dsimp[v14]
   rw[map_sum,mul_sum,sum_congr rfl hterm,← mul_sum]
   congr 1
   have hqD:∀ j:ℕ,(v81 p).getD j 0=((j+1:ℕ):Q4 ℤ)*p.getD (j+1) 0:=by
    intro j
    cases p with
    | nil=>simp[v81]
    | cons a as =>
     simp only[v81,List.getD_cons_succ]
     have haux:∀ (k:ℕ) (l:v22) (j:ℕ),(v63 k l).getD j 0=((k+j:ℕ):Q4 ℤ)*l.getD j 0:=by
      intro k l;induction l generalizing k with
      | nil=>intro j;simp[v63]
      | cons b bs ih =>
       intro j;cases j with
       | zero=>simp[v63]
       | succ r =>
        simp only[v63,List.getD_cons_succ,ih (k+1) r,show k+1+r=k+(r+1) by omega]
     simpa [Nat.add_comm] using haux 1 as j
   obtain ⟨m,rfl⟩:∃ m,d=m+1:=⟨d - 1,by omega⟩
   simp only[Nat.add_sub_cancel]
   rw[mul_sum]
   have hL1:=sum_range_succ'
    (fun i=>C (φ (p.getD i 0))*((m+1 - i:ℕ):PS F)*z^(m+1 - i)) (m+1)
   have hR1:=sum_range_succ'
    (fun i=>((m+1:ℕ):PS F)*(C (φ (p.getD i 0))*z^(m+1 - i))) (m+1)
   rw[hL1,hR1]
   simp only[Nat.sub_zero,Nat.add_sub_add_right]
   have h0:C (φ (p.getD 0 0))*((m+1:ℕ):PS F)*z^(m+1) =
     ((m+1:ℕ):PS F)*(C (φ (p.getD 0 0))*z^(m+1)):=by ring
   rw[h0,add_sub_right_comm,← sum_sub_distrib]
   congr 1
   apply sum_congr rfl;intro j hj;rw[mem_range] at hj
   rw[hqD j,map_mul,map_natCast,map_mul,map_natCast]
   have hsub:((m - j:ℕ):PS F)=((m+1:ℕ):PS F) - ((j+1:ℕ):PS F):=by
    rw[← Nat.cast_sub (by omega:j+1≤ m+1),Nat.add_sub_add_right]
   rw[hsub];ring
  have hDP:z*derivative F P_u =
    derivative F z*(2*P_u - v14 φ (v81 v33) 1 z):=by
   simpa [P_u] using hD_rev v33 2 (by decide) (by omega)
  have hDQ:z*derivative F Q_u =
    derivative F z*(2*Q_u - v14 φ (v81 v12) 1 z):=by
   simpa [Q_u] using hD_rev v12 2 (by decide) (by omega)
  have hDw:(X*derivative F (wSer B) - wSer B)=2*wSer B*v1 B:=by
   have h1:=v152 B
   have h2:=congrArg (·*v1 B) h1
   rw[mul_assoc,mul_comm (v15 B),v26,mul_one] at h2;exact h2
  have hXz:wSer B=X*z:=by dsimp[z,zSer];rw[v25];ring
  have hDz:X^2*derivative F z=2*wSer B*v1 B:=by
   have h1:=congrArg (derivative F) hXz
   rw[Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,mul_one] at h1
   linear_combination hDw - X*h1+hXz
  have hDWα : α*derivative F Wα - Wα*derivative F α =
    2*Wα*subst α (v1 B)*derivative F α:=by
   have hW_eq:Wα=subst α (wSer B):=(v109 φ h5).symm
   have h1:=congrArg (substAlgHom hαs) hDw
   simp only[map_sub,map_mul,map_ofNat,substAlgHom_X,csZ0 hαs,← hW_eq] at h1
   have h2:derivative F Wα =
     subst α (derivative F (wSer B))*derivative F α:=by
    rw[hW_eq,derivative_subst hαs]
   linear_combination derivative F α*h1+α*h2
  have hd_rel:=congrArg (derivative F) hαW_rel
  simp only[map_neg,Derivation.leibniz,derivative_pow,smul_eq_mul,Nat.cast_ofNat,show (2:ℕ) - 1=1 by rfl,pow_one] at hd_rel
  have hid2:=congrArg (Polynomial.aeval (ι z)⁻¹) (v175 φ)
  simp only[N0_L,v96,v40,v122,v108,map_neg,map_sub,map_add,map_mul,map_ofNat,Polynomial.derivative_neg,Polynomial.derivative_mul,Polynomial.derivative_X,Polynomial.aeval_X,one_mul] at hid2
  set x:L:=(ι z)⁻¹
  have hzx : ι z*x=1:=mul_inv_cancel₀ hiz_ne
  have hPu:=v20 φ v33 2 (by decide) z hz_ne
  have hQu:=v20 φ v12 2 (by decide) z hz_ne
  have hRu:=v20 φ v57 6 (by decide) z hz_ne
  have hP'u:=v20 φ (v81 v33) 1 (by decide) z hz_ne
  have hQ'u:=v20 φ (v81 v12) 1 (by decide) z hz_ne
  rw[v108] at hP'u hQ'u
  have hid2_hom : ι P_u^2*ι Q_u+2*ι P_u*ι (v14 φ (v81 v33) 1 z)*ι Q_u -
    2*ι P_u^2*ι (v14 φ (v81 v12) 1 z)=ι R_u:=by
   rw[hPu,hQu,hRu,hP'u,hQ'u]
   have h0:=congrArg ((ι z)^6*·) hid2
   set P:=Polynomial.aeval x (v4 φ v33)
   set Q:=Polynomial.aeval x (v4 φ v12)
   set P':=Polynomial.aeval x (Polynomial.derivative (v4 φ v33))
   set Q':=Polynomial.aeval x (Polynomial.derivative (v4 φ v12))
   set R5:=Polynomial.aeval x (v4 φ v57)
   have hzx6:(ι z)^6*x=(ι z)^5:=by
    have:(ι z)^6*x=(ι z)^5*(ι z*x):=by ring
    rw[this,hzx,mul_one]
   have hLHS:(ι z)^6*(-(P*P+x*(P'*P+P*P'))*Q - 2*-(x*(P*P))*Q') =
     -((ι z)^6*P^2*Q+2*(ι z)^5*P*P'*Q - 2*(ι z)^5*P^2*Q'):=by
    rw[← hzx6];ring
   rw[hLHS] at h0
   linear_combination -h0
  have h1L:=congrArg ι hαW_rel
  have h2L:=congrArg ι hd_rel
  have h3L:=congrArg ι hDP
  have h4L:=congrArg ι hDQ
  have h5L:=congrArg ι hDz
  have h6L:=congrArg ι hDWα
  have h7L:=congrArg ι (v50 φ h5)
  have h8L:=congrArg ι hXz
  simp only[map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast] at h1L h2L h3L h4L h5L h6L h7L h8L
  have hr2:(algebraMap F L (φ Q4.rEl))^2=-5:=by
   have h:=congrArg (algebraMap F L ∘ φ) (Q4.rEl_sq (R:=ℤ))
   simpa [map_pow,map_neg,map_ofNat] using h
  have hr_eq : ι (C (φ Q4.rEl))=algebraMap F L (φ Q4.rEl):=rfl
  have hden_eq : ι (αDen φ)=algebraMap F L (φ Q4.rEl)*ι R_u:=by
   dsimp[αDen];rw[map_mul,hr_eq]
  rw[hden_eq] at h7L
  have hz_def : ι z=ι X^2*ι (uSer B):=by dsimp[z,zSer];rw[map_mul,map_pow]
  have hWR : ι Wα*ι R_u=-algebraMap F L (φ Q4.rEl)*ι X*ι z*ι Q_u^3:=by
   have hmul : 5*(ι Wα*ι R_u+algebraMap F L (φ Q4.rEl)*ι X*ι z*ι Q_u^3)=0:=by
    linear_combination -algebraMap F L (φ Q4.rEl)*h7L+ι Wα*ι R_u*hr2+5*algebraMap F L (φ Q4.rEl)*ι X*ι Q_u^3*hz_def
   linear_combination (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hstep : -(2*ι Wα*ι X^2*ι z^2*ι Q_u^3)*(ι (subst α (v1 B))*ι (derivative F α) -
     algebraMap F L (φ Q4.rEl)*ι (v1 B))=0:=by
   linear_combination
    ι X^2*ι z^2*ι Q_u^3*h6L+ι X^2*ι z*ι Wα*ι Q_u*h2L -
    ι X^2*ι z*ι Q_u*ι (derivative F Wα)*h1L -
    5*ι X^2*ι Wα*ι Q_u*ι (derivative F z)*h1L -
    2*ι X^2*ι Wα*ι α*ι z*ι Q_u^2*h4L+2*ι X^2*ι Wα*ι (v14 φ (v81 v12) 1 z)*ι (derivative F z)*h1L -
    2*ι X^2*ι Wα^2*ι P_u*ι Q_u*h3L+ι X^2*ι Wα^2*ι (derivative F z)*hid2_hom+ι Wα^2*ι R_u*h5L+2*ι Wα^2*ι R_u*ι (v1 B)*h8L+2*ι Wα*ι X*ι z*ι (v1 B)*hWR
  have hne1 : -(2*ι Wα*ι X^2*ι z^2*ι Q_u^3)≠0:=by
   rw[neg_ne_zero]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hWα_ne)
    (pow_ne_zero 2 hX_ne)) (pow_ne_zero 2 hiz_ne)) (pow_ne_zero 3 hiQ_ne)
  have h0:=(mul_eq_zero.mp hstep).resolve_left hne1
  rw[map_mul,map_mul,hr_eq]
  exact sub_eq_zero.mp h0
def γSer {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) (n:ℕ):PS R :=
 fadd (φ Q4.BEl) (αSer φ h5) (fmul (φ Q4.BEl) n)
def v35 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) (a:ℕ):PS R :=
 fadd (φ Q4.BEl) (-αSer φ h5) (fmul (φ Q4.BEl) a)
lemma v2 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) (n:ℕ) :
  constantCoeff (γSer φ h5 n)=0 :=
 v7 _ (v8 φ h5) (v0 _ n)
lemma v27 {R:Type} [CommRing R] (φ:Q4 ℤ →+* R) (h5:IsUnit (φ 5)) (a:ℕ) :
  constantCoeff (v35 φ h5 a)=0 :=
 v7 _ (by rw[map_neg,v8,neg_zero]) (v0 _ a)
lemma v54 {R S:Type} [CommRing R] [CommRing S] (φ:Q4 ℤ →+* R) (ψ:R →+* S)
  (h5:IsUnit (φ 5)) (h5':IsUnit ((ψ.comp φ) 5)) (n:ℕ) :
  PowerSeries.map ψ (γSer φ h5 n)=γSer (ψ.comp φ) h5' n:=by
 dsimp[γSer];rw[v55 ψ _ (v8 φ h5),v129 φ ψ h5 h5',v37]
lemma v102 {R S:Type} [CommRing R] [CommRing S] (φ:Q4 ℤ →+* R) (ψ:R →+* S)
  (h5:IsUnit (φ 5)) (h5':IsUnit ((ψ.comp φ) 5)) (a:ℕ) :
  PowerSeries.map ψ (v35 φ h5 a)=v35 (ψ.comp φ) h5' a:=by
 dsimp[v35]
 rw[v55 ψ _ (by rw[map_neg,v8,neg_zero]),map_neg,v129 φ ψ h5 h5',v37]
lemma v39 {R:Type} [CommRing R] {φ₁ φ₂:Q4 ℤ →+* R} (h : φ₁=φ₂)
  (h5₁:IsUnit (φ₁ 5)) (h5₂:IsUnit (φ₂ 5)) (n:ℕ) :
  γSer φ₁ h5₁ n=γSer φ₂ h5₂ n:=by subst h;rfl
lemma v83 {R:Type} [CommRing R] {φ₁ φ₂:Q4 ℤ →+* R} (h : φ₁=φ₂)
  (h5₁:IsUnit (φ₁ 5)) (h5₂:IsUnit (φ₂ 5)) (a:ℕ) :
  v35 φ₁ h5₁ a=v35 φ₂ h5₂ a:=by subst h;rfl
lemma v58 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) (n:ℕ) :
  subst (γSer φ h5 n) (LSer (φ Q4.BEl)) =
   C (φ Q4.rEl+(n:F))*LSer (φ Q4.BEl):=by
 dsimp[γSer]
 rw[v87 _ (v8 φ h5) (v0 _ n),v111,v64,map_add,map_natCast];ring
lemma v110 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) (a:ℕ) :
  subst (v35 φ h5 a) (LSer (φ Q4.BEl)) =
   C ((a:F) - φ Q4.rEl)*LSer (φ Q4.BEl):=by
 have hneg:HasSubst (-X:PS F) :=
  hsZ0 (by simp)
 have hαs:HasSubst (αSer φ h5) :=
  hsZ0 (v8 φ h5)
 have hLneg:subst (-αSer φ h5) (LSer (φ Q4.BEl)) =
   -C (φ Q4.rEl)*LSer (φ Q4.BEl):=by
  have h1 : -αSer φ h5=subst (αSer φ h5) (-X:PS F):=by
   rw[← csZ0 hαs,map_neg,substAlgHom_X]
  rw[h1,← subst_comp_subst_apply hneg hαs,v159,← csZ0 hαs,map_neg,csZ0 hαs,v111];ring
 dsimp[v35]
 rw[v87 _ (by rw[map_neg,v8,neg_zero]) (v0 _ a),hLneg,v64,map_sub,map_natCast];ring
lemma v135 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) (n:ℕ) :
  γSer φ h5 (n+1)=fadd (φ Q4.BEl) (γSer φ h5 n) X:=by
 apply v121 _ (v2 φ h5 (n+1)) (v7 _ (v2 φ h5 n) (by simp))
 have hX:subst (X:PS F) (LSer (φ Q4.BEl))=LSer (φ Q4.BEl):=by
  ext k;rw[v5 _ (by simp) (le_refl _),sum_eq_single k]
  ·rw[coeff_X_pow,if_pos rfl,mul_one]
  ·intro d _ hne;rw[coeff_X_pow,if_neg (Ne.symm hne),mul_zero]
  ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
 rw[v58,v87 _ (v2 φ h5 n) (by simp),v58,hX]
 simp only[Nat.cast_succ,map_add,map_one];ring
lemma v138 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) (n:ℕ) :
  γSer φ h5 n=fadd (φ Q4.BEl) (γSer φ h5 (n+1)) (-X):=by
 apply v121 _ (v2 φ h5 n) (v7 _ (v2 φ h5 (n+1)) (by simp))
 rw[v58,v87 _ (v2 φ h5 (n+1)) (by simp),v58,v159]
 simp only[Nat.cast_succ,map_add,map_one];ring
lemma v124 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5))
  {a k p:ℕ} (hakp:a^2+5=k*p) :
  subst (γSer φ h5 a) (v35 φ h5 a) =
   subst (fmul (φ Q4.BEl) p) (fmul (φ Q4.BEl) k):=by
 have hγs:HasSubst (γSer φ h5 a) :=
  hsZ0 (v2 φ h5 a)
 have hγBs:HasSubst (v35 φ h5 a) :=
  hsZ0 (v27 φ h5 a)
 rw[v167]
 apply v121 _ (v3 (v2 φ h5 a) (v27 φ h5 a))
  (v0 _ (k*p))
 rw[← subst_comp_subst_apply hγBs hγs,v110,← csZ0 hγs,map_mul,csZ0 hγs,subst_C',v58,v64,← mul_assoc,← map_mul]
 have hr2:(φ Q4.rEl)^2=-5:=by
  rw[← map_pow,Q4.rEl_sq,map_neg,map_ofNat]
 have heq:((a:F) - φ Q4.rEl)*(φ Q4.rEl+(a:F))=((k*p:ℕ):F):=by
  have hnat:((a^2+5:ℕ):F)=((k*p:ℕ):F):=congrArg Nat.cast hakp
  push_cast at hnat ⊢
  linear_combination hnat - hr2
 rw[heq,map_natCast]
lemma v127 {F:Type} [Field F] [CharZero F] (B:F) (n:ℕ) :
  subst (fmul B n) (v1 B)*derivative F (fmul B n) =
   (n:PS F)*v1 B:=by
 have hns:HasSubst (fmul B n) :=
  hsZ0 (v0 B n)
 have h:=congrArg (derivative F) (v64 B n)
 have hdn:derivative F (n:PS F)=0:=by
  rw[show (n:PS F)=C (n:F) from (map_natCast C n).symm,derivative_C]
 rw[derivative_subst hns,v24,Derivation.leibniz,hdn,v24,smul_zero,add_zero,smul_eq_mul] at h
 exact h
lemma v148 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) (n:ℕ) :
  subst (γSer φ h5 n) (v1 (φ Q4.BEl))*derivative F (γSer φ h5 n) =
   C (φ Q4.rEl+(n:F))*v1 (φ Q4.BEl):=by
 have hγs:HasSubst (γSer φ h5 n) :=
  hsZ0 (v2 φ h5 n)
 have h:=congrArg (derivative F) (v58 φ h5 n)
 rw[derivative_subst hγs,v24,Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,v24] at h
 exact h
lemma v128 {F:Type} [Field F] [CharZero F] (φ:Q4 ℤ →+* F) (h5:IsUnit (φ 5)) (a:ℕ) :
  subst (v35 φ h5 a) (v1 (φ Q4.BEl))*derivative F (v35 φ h5 a) =
   C ((a:F) - φ Q4.rEl)*v1 (φ Q4.BEl):=by
 have hγs:HasSubst (v35 φ h5 a) :=
  hsZ0 (v27 φ h5 a)
 have h:=congrArg (derivative F) (v110 φ h5 a)
 rw[derivative_subst hγs,v24,Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,v24] at h
 exact h
lemma v139 {F:Type} [Field F] [CharZero F] (B:F) (p:ℕ) {g h:PS F}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0) :
  subst (fadd B g h) (fmul B p) =
   fadd B (subst g (fmul B p)) (subst h (fmul B p)):=by
 have hps:HasSubst (fmul B p) :=
  hsZ0 (v0 B p)
 have hfs:HasSubst (fadd B g h) :=
  hsZ0 (v7 B hg hh)
 have hgs:HasSubst g:=hsZ0 hg
 have hhs:HasSubst h:=hsZ0 hh
 apply v121 B (v3 (v7 B hg hh) (v0 B p))
  (v7 B (v3 hg (v0 B p))
   (v3 hh (v0 B p)))
 rw[← subst_comp_subst_apply hps hfs,v87 B (v3 hg (v0 B p))
   (v3 hh (v0 B p)),
  ← subst_comp_subst_apply hps hgs,← subst_comp_subst_apply hps hhs,v64,← csZ0 hfs,← csZ0 hgs,← csZ0 hhs,map_mul,map_mul,map_mul,map_natCast,map_natCast,map_natCast,csZ0 hfs,csZ0 hgs,csZ0 hhs,v87 B hg hh];ring
lemma v49 {p:ℕ} [Fact p.Prime] {n:ℕ} (hn0 : 0 < n) (hndvd : ¬ p∣n) :
  ∃ u:IntLoc p,(n:IntLoc p)*u=1 :=
 ⟨⟨(n:ℚ)⁻¹,v143 hndvd⟩,Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)))⟩
lemma v11 {p:ℕ} [Fact p.Prime] :
  Function.Injective (Q4.map (IntLoc p).subtype) :=
 Q4.map_injective Subtype.val_injective
lemma v61 {p:ℕ} [Fact p.Prime] (hp5 : 5 < p) :
  IsUnit ((Q4.map (Int.castRingHom (IntLoc p))) 5):=by
 rw[map_ofNat]
 have hndvd : ¬ p∣5:=fun h=>by have:=Nat.le_of_dvd (by norm_num) h;omega
 obtain ⟨u,hu⟩:=v49 (p:=p) (n:=5) (by norm_num) hndvd
 refine isUnit_iff_exists_inv.mpr ⟨Q4.ofBase u,?_⟩
 rw[show (5:Q4 (IntLoc p))=Q4.ofBase 5 from (map_ofNat Q4.ofBase 5).symm]
 rw[← map_mul,show (5:IntLoc p)*u=1 by simpa using hu,map_one]
lemma v75:IsUnit ((Q4.map (Int.castRingHom ℚ)) 5):=by
 rw[map_ofNat];refine isUnit_iff_ne_zero.mpr fun h=>?_
 have ha:=congrArg Q4.a h
 have h5:(5:Q4 ℚ).a=5:=rfl
 rw[h5,Q4.zero_a] at ha;norm_num at ha
def v52 {p:ℕ} [Fact p.Prime] (x:Q4 (IntLoc p)):Prop :=
 ∃ y:Q4 (IntLoc p),x=(p:Q4 (IntLoc p))*y
lemma v117 {p:ℕ} [Fact p.Prime]:v52 (p:=p) 0:=⟨0,by ring⟩
lemma v160 {p:ℕ} [Fact p.Prime]:v52 (p:=p) (p:Q4 (IntLoc p)):=⟨1,by ring⟩
lemma v161 {p:ℕ} [Fact p.Prime] {x y:Q4 (IntLoc p)} (hx:v52 x) (hy:v52 y) :
  v52 (x+y):=by
 rcases hx with ⟨a,rfl⟩;rcases hy with ⟨b,rfl⟩;exact ⟨a+b,by ring⟩
lemma v145 {p:ℕ} [Fact p.Prime] {x y:Q4 (IntLoc p)} (hx:v52 x) (hy:v52 y) :
  v52 (x - y):=by
 rcases hx with ⟨a,rfl⟩;rcases hy with ⟨b,rfl⟩;exact ⟨a - b,by ring⟩
lemma v89 {p:ℕ} [Fact p.Prime] (c:Q4 (IntLoc p)) {x:Q4 (IntLoc p)} (hx:v52 x) :
  v52 (c*x):=by
 rcases hx with ⟨a,rfl⟩;exact ⟨c*a,by ring⟩
lemma v104 {p:ℕ} [Fact p.Prime] {x:Q4 (IntLoc p)} (c:Q4 (IntLoc p)) (hx:v52 x) :
  v52 (x*c):=by
 rcases hx with ⟨a,rfl⟩;exact ⟨a*c,by ring⟩
lemma v126 {p:ℕ} [Fact p.Prime] {ι:Type} (s:Finset ι) (f : ι→ Q4 (IntLoc p))
  (hf:∀ i∈s,v52 (f i)):v52 (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[v117]
 | insert a s ha ih =>
  rw[sum_insert ha]
  exact v161 (hf a (Finset.mem_insert_self a s))
   (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
lemma v115 {p m:ℕ} [Fact p.Prime] (hm : 2*m+1=p) :
  let R:=Q4 (IntLoc p)
  let B:R:=Q4.BEl
  (∀ k:ℕ,1≤ k→ k < p→ v52 (coeff k (fmul B p))) ∧
  v52 (coeff p (fmul B p) - coeff (2*m) (v1 B)):=by
 have hp:p.Prime:=Fact.out
 intro R B
 set F:=Q4 ℚ
 let emb:R →+* F:=Q4.map (IntLoc p).subtype
 have hemb_inj:Function.Injective emb:=v11
 have hB_emb:emb B=Q4.BEl:=by
  apply Q4.ext'<;>simp[emb,B,Q4.BEl,Q4.map];exact map_ofNat (IntLoc p).subtype 2
 set fR:PS R:=fmul B p
 set fF:PS F:=fmul (Q4.BEl:F) p
 have hf_map:PowerSeries.map emb fR=fF:=by rw[v37,hB_emb]
 have hω_map:PowerSeries.map emb (v1 B)=v1 (Q4.BEl:F):=by
  rw[v44,hB_emb]
 have hL:=v64 (Q4.BEl:F) p
 have hf1:coeff 1 fR=(p:R):=by
  apply hemb_inj
  rw[← coeff_map,hf_map,map_natCast]
  have hc:=congrArg (coeff 1) hL
  rw[v5 _ (v0 _ p) (le_refl _),sum_range_succ',sum_range_succ',sum_range_zero,zero_add] at hc
  have hL0:coeff 0 (LSer (Q4.BEl:F))=0:=by
   rw[czZ0,v10]
  have hL1:coeff 1 (LSer (Q4.BEl:F))=1:=by
   dsimp[LSer];rw[coeff_mk,if_neg one_ne_zero,Nat.sub_self,czZ0,v16];simp
  rw[hL0,zero_mul,add_zero,hL1,pow_one,one_mul,show (p:PS F)*LSer (Q4.BEl:F)=C (p:F)*LSer (Q4.BEl:F) by
    rw[map_natCast],coeff_C_mul,hL1,mul_one] at hc
  exact hc
 have hpow_div:∀ (k:ℕ),(∀ j,1≤ j→ j < k→ v52 (coeff j fR)) →
   ∀ (d:ℕ),2≤ d→ v52 (coeff k (fR^d)):=by
  intro k hk d hd
  obtain ⟨d',rfl⟩:∃ d',d=d'+1:=⟨d - 1,by omega⟩
  rw[pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply v126;intro i hi;rw[mem_range] at hi
  by_cases hik:i=k
  ·subst hik;rw[Nat.sub_self,czZ0,v0,mul_zero];exact v117
  ·by_cases hi0:i=0
   ·subst hi0;rw[czZ0,map_pow,v0,zero_pow (by omega),zero_mul];exact v117
   ·exact v89 _ (hk (k - i) (by omega) (by omega))
 have hlt:∀ k:ℕ,1≤ k→ k < p→ v52 (coeff k fR):=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
   intro hk1 hkp
   have hc:=congrArg (coeff k) hL
   rw[v5 _ (v0 _ p) (le_refl _)] at hc
   have hL_coeff:∀ d:ℕ,1≤ d →
     coeff d (LSer (Q4.BEl:F))=(d:F)⁻¹*coeff (d - 1) (v1 (Q4.BEl:F)):=by
    intro d hd;dsimp[LSer];rw[coeff_mk,if_neg (by omega)]
   have hR_eq:coeff k ((p:PS F)*LSer (Q4.BEl:F)) =
     (p:F)*(k:F)⁻¹*coeff (k - 1) (v1 (Q4.BEl:F)):=by
    rw[show (p:PS F)*LSer (Q4.BEl:F)=C (p:F)*LSer (Q4.BEl:F) by
     rw[map_natCast],coeff_C_mul,hL_coeff k hk1];ring
   rw[hR_eq] at hc
   rw[sum_range_succ'] at hc
   have hL0:coeff 0 (LSer (Q4.BEl:F))=0:=by
    rw[czZ0,v10]
   rw[hL0,zero_mul,add_zero] at hc
   have hk_split:range k=insert 0 ((range (k - 1)).map ⟨Nat.succ,Nat.succ_injective⟩):=by
    ext x;simp only[mem_range,mem_insert,mem_map,Function.Embedding.coeFn_mk]
    cases x with
    | zero=>simp;omega
    | succ y=>simp;omega
   rw[hk_split,sum_insert (by simp),sum_map] at hc
   simp only[Function.Embedding.coeFn_mk,Nat.zero_add,pow_one] at hc
   rw[hL_coeff 1 (le_refl _),Nat.cast_one,inv_one,Nat.sub_self,czZ0,v16,one_mul,one_mul] at hc
   have hterm_exists:∀ j∈range (k - 1),∃ t:R,v52 t∧emb t=coeff (j+2) (LSer (Q4.BEl:F))*coeff k (fF^(j+2)):=by
    intro j hj;rw[mem_range] at hj
    have hndvd : ¬ p∣(j+2):=fun h=>by have:=Nat.le_of_dvd (by omega) h;omega
    obtain ⟨u,hu⟩:=v49 (p:=p) (n:=j+2) (by omega) hndvd
    have hdiv:v52 (coeff k (fR^(j+2))) :=
     hpow_div k (fun r hr1 hrk=>ih r hrk hr1 (by omega)) (j+2) (by omega)
    refine ⟨Q4.ofBase u*coeff (j+1) (v1 B)*coeff k (fR^(j+2)),v89 _ hdiv,?_⟩
    rw[map_mul,map_mul,← coeff_map,hω_map,← coeff_map,map_pow,hf_map,hL_coeff (j+2) (by omega),show j+2 - 1=j+1 by omega]
    have huF:emb (Q4.ofBase u)=((j+2:ℕ):F)⁻¹:=by
     have h1:emb (Q4.ofBase u)*((j+2:ℕ):F)=1:=by
      have huR:Q4.ofBase u*((j+2:ℕ):R)=1:=by
       rw[show ((j+2:ℕ):R)=Q4.ofBase ((j+2:ℕ):IntLoc p) from
        (map_natCast Q4.ofBase (j+2)).symm,← map_mul,mul_comm,hu,map_one]
      have h2:=congrArg emb huR
      rw[map_mul,map_natCast,map_one] at h2;exact h2
     exact eq_inv_of_mul_eq_one_left h1
    rw[huF]
   choose t ht_div ht_eq using hterm_exists
   have hk_ndvd : ¬ p∣k:=fun h=>by have:=Nat.le_of_dvd (by omega) h;omega
   obtain ⟨uk,huk⟩:=v49 (p:=p) (n:=k) (by omega) hk_ndvd
   have hukF:emb (Q4.ofBase uk)=(k:F)⁻¹:=by
    have h1:emb (Q4.ofBase uk)*(k:F)=1:=by
     have huR:Q4.ofBase uk*(k:R)=1:=by
      rw[show (k:R)=Q4.ofBase (k:IntLoc p) from
       (map_natCast Q4.ofBase k).symm,← map_mul,mul_comm,huk,map_one]
     have h2:=congrArg emb huR
     rw[map_mul,map_natCast,map_one] at h2;exact h2
    exact eq_inv_of_mul_eq_one_left h1
   have hsum_R:coeff k fR+∑ j∈(range (k - 1)).attach,t j.1 j.2 =
     (p:R)*Q4.ofBase uk*coeff (k - 1) (v1 B):=by
    apply hemb_inj
    rw[map_add,map_sum,← coeff_map,hf_map,map_mul,map_mul,map_natCast emb p,hukF,← coeff_map,hω_map]
    have hsum_eq : ∑ j∈(range (k - 1)).attach,emb (t j.1 j.2) =
      ∑ j∈range (k - 1),coeff (j+2) (LSer (Q4.BEl:F))*coeff k (fF^(j+2)):=by
     rw[sum_congr rfl (fun j _=>ht_eq j.1 j.2)]
     exact sum_attach (range (k - 1)) (fun j =>
      coeff (j+2) (LSer (Q4.BEl:F))*coeff k (fF^(j+2)))
    rw[hsum_eq];exact hc
   have hRHS_div:v52 ((p:R)*Q4.ofBase uk*coeff (k - 1) (v1 B)):=by
    rw[mul_assoc];exact v104 _ v160
   have hsum_div:v52 (∑ j∈(range (k - 1)).attach,t j.1 j.2) :=
    v126 _ _ (fun j _=>ht_div j.1 j.2)
   have heq_f:coeff k fR =
     (p:R)*Q4.ofBase uk*coeff (k - 1) (v1 B) -
     ∑ j∈(range (k - 1)).attach,t j.1 j.2:=by linear_combination hsum_R
   rw[heq_f];exact v145 hRHS_div hsum_div
 refine ⟨hlt,?_⟩
 have hp_pos : 1≤ p:=hp.one_le
 have hp_ge3 : 3≤ p:=by have:=hp.two_le;omega
 have hc:=congrArg (coeff p) hL
 rw[v5 _ (v0 _ p) (le_refl _)] at hc
 have hL_coeff:∀ d:ℕ,1≤ d →
   coeff d (LSer (Q4.BEl:F))=(d:F)⁻¹*coeff (d - 1) (v1 (Q4.BEl:F)):=by
  intro d hd;dsimp[LSer];rw[coeff_mk,if_neg (by omega)]
 have hp_neF:(p:F)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have hR_eq:coeff p ((p:PS F)*LSer (Q4.BEl:F)) =
   coeff (2*m) (v1 (Q4.BEl:F)):=by
  rw[show (p:PS F)*LSer (Q4.BEl:F)=C (p:F)*LSer (Q4.BEl:F) by
   rw[map_natCast],coeff_C_mul,hL_coeff p hp_pos,← mul_assoc,mul_inv_cancel₀ hp_neF,one_mul,show p - 1=2*m by omega]
 rw[hR_eq] at hc
 rw[sum_range_succ,show p=(p - 1)+1 by omega,sum_range_succ'] at hc
 have hL0:coeff 0 (LSer (Q4.BEl:F))=0:=by
  rw[czZ0,v10]
 rw[hL0,zero_mul,add_zero] at hc
 have hp_split:range (p - 1)=insert 0 ((range (p - 2)).map ⟨Nat.succ,Nat.succ_injective⟩):=by
  ext x;simp only[mem_range,mem_insert,mem_map,Function.Embedding.coeFn_mk]
  cases x with
  | zero=>simp;omega
  | succ y=>simp;omega
 have hp_eq:(p - 1)+1=p:=by omega
 rw[hp_eq] at hc
 rw[show (∑ k∈range (p - 1),coeff (k+1) (LSer (Q4.BEl:F))*coeff p (fF^(k+1))) =
   coeff 1 (LSer (Q4.BEl:F))*coeff p (fF^1)+∑ j∈range (p - 2),coeff (j+2) (LSer (Q4.BEl:F))*coeff p (fF^(j+2)) by
    rw[hp_split,sum_insert (by simp),sum_map];rfl] at hc
 rw[hL_coeff 1 (le_refl _),Nat.cast_one,inv_one,Nat.sub_self,czZ0,v16,one_mul,pow_one,one_mul] at hc
 have hfp_p:coeff p (fF^p)=(p:F)^p:=by
  have hlead:∀ n:ℕ,coeff n (fF^n)=(coeff 1 fF)^n:=by
   intro n;induction n with
   | zero=>simp
   | succ n ihn =>
    rw[pow_succ,pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_eq_single n]
    ·rw[Nat.add_sub_cancel_left,ihn]
    ·intro i hi hne;rw[mem_range] at hi
     by_cases hin:i=n+1
     ·subst hin;rw[Nat.sub_self,czZ0,v0,mul_zero]
     ·rw[v28 (v0 _ p) (by omega),zero_mul]
    ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
  rw[hlead p,← hf_map,coeff_map,hf1,map_natCast]
 have hterm_p:coeff p (LSer (Q4.BEl:F))*coeff p (fF^p) =
   emb ((p:R)^(2*m)*coeff (2*m) (v1 B)):=by
  rw[hL_coeff p hp_pos,hfp_p,show p - 1=2*m by omega,map_mul,map_pow,map_natCast,← coeff_map,hω_map]
  have hpp:(p:F)⁻¹*(p:F)^p=(p:F)^(2*m):=by
   rw[show (p:F)^p=(p:F)*(p:F)^(2*m) by rw[← pow_succ',hm],← mul_assoc,inv_mul_cancel₀ hp_neF,one_mul]
  calc
   (p:F)⁻¹*coeff (2*m) (v1 (Q4.BEl:F))*(p:F)^p
    = ((p:F)⁻¹*(p:F)^p)*coeff (2*m) (v1 (Q4.BEl:F)):=by ring
   _=_:=by rw[hpp]
 rw[hterm_p] at hc
 have hterm_exists:∀ j∈range (p - 2),∃ t:R,v52 t∧emb t=coeff (j+2) (LSer (Q4.BEl:F))*coeff p (fF^(j+2)):=by
  intro j hj;rw[mem_range] at hj
  have hndvd : ¬ p∣(j+2):=fun h=>by have:=Nat.le_of_dvd (by omega) h;omega
  obtain ⟨u,hu⟩:=v49 (p:=p) (n:=j+2) (by omega) hndvd
  have hdiv:v52 (coeff p (fR^(j+2))):=hpow_div p hlt (j+2) (by omega)
  refine ⟨Q4.ofBase u*coeff (j+1) (v1 B)*coeff p (fR^(j+2)),v89 _ hdiv,?_⟩
  rw[map_mul,map_mul,← coeff_map,hω_map,← coeff_map,map_pow,hf_map,hL_coeff (j+2) (by omega),show j+2 - 1=j+1 by omega]
  have huF:emb (Q4.ofBase u)=((j+2:ℕ):F)⁻¹:=by
   have h1:emb (Q4.ofBase u)*((j+2:ℕ):F)=1:=by
    have huR:Q4.ofBase u*((j+2:ℕ):R)=1:=by
     rw[show ((j+2:ℕ):R)=Q4.ofBase ((j+2:ℕ):IntLoc p) from
      (map_natCast Q4.ofBase (j+2)).symm,← map_mul,mul_comm,hu,map_one]
    have h2:=congrArg emb huR
    rw[map_mul,map_natCast,map_one] at h2;exact h2
   exact eq_inv_of_mul_eq_one_left h1
  rw[huF]
 choose t ht_div ht_eq using hterm_exists
 have hsum_R:coeff p fR - coeff (2*m) (v1 B) =
   -(∑ j∈(range (p - 2)).attach,t j.1 j.2) -
    (p:R)^(2*m)*coeff (2*m) (v1 B):=by
  apply hemb_inj
  rw[map_sub,map_sub,map_neg,map_sum,← coeff_map,hf_map,← coeff_map,hω_map]
  have hsum_eq : ∑ j∈(range (p - 2)).attach,emb (t j.1 j.2) =
    ∑ j∈range (p - 2),coeff (j+2) (LSer (Q4.BEl:F))*coeff p (fF^(j+2)):=by
   rw[sum_congr rfl (fun j _=>ht_eq j.1 j.2)]
   exact sum_attach (range (p - 2)) (fun j =>
    coeff (j+2) (LSer (Q4.BEl:F))*coeff p (fF^(j+2)))
  rw[hsum_eq];linear_combination hc
 rw[hsum_R]
 have hp2m_div:v52 ((p:R)^(2*m)*coeff (2*m) (v1 B)):=by
  have hm1 : 1≤ 2*m:=by have:=hp.two_le;omega
  rw[show 2*m=(2*m - 1)+1 by omega,pow_succ',mul_assoc]
  exact v104 _ v160
 exact v145 (by
  rcases v126 (range (p - 2)).attach (fun j=>t j.1 j.2) (fun j _=>ht_div j.1 j.2) with ⟨y,hy⟩
  exact ⟨-y,by rw[hy];ring⟩) hp2m_div
lemma v91 {S:Type} [CommRing S] {p:ℕ} [Fact p.Prime] [CharP S p]
  (a b:PS S):(a+b)^p=a^p+b^p:=by
 haveI:CharP (PS S) p:=by
  refine ⟨fun n=>⟨fun h=>?_,fun h=>?_⟩⟩
  ·have hc:=congrArg constantCoeff h
   rw[map_natCast,map_zero] at hc;exact (CharP.cast_eq_zero_iff S p n).mp hc
  ·rw[← map_natCast C,(CharP.cast_eq_zero_iff S p n).mpr h,map_zero]
 haveI:ExpChar (PS S) p:=ExpChar.prime Fact.out
 exact add_pow_expChar a b p
lemma v68 {S:Type} [CommRing S] {p:ℕ} [Fact p.Prime] [CharP S p]
  (f:PS S) :
  f^p=subst (X^p) (PowerSeries.map (frobenius S p) f):=by
 have hp_ne:p≠0:=(Fact.out:p.Prime).ne_zero
 ext n
 set P:PS S:=∑ i∈range (n+1),C (coeff i f)*X^i
 set Q:PS S:=PowerSeries.mk fun k=>coeff (k+(n+1)) f
 have hf_eq:f=P+X^(n+1)*Q:=by
  ext k
  rw[map_add,map_sum,PowerSeries.coeff_X_pow_mul']
  by_cases hk:k < n+1
  ·rw[if_neg (by omega),add_zero,sum_eq_single k]
   ·rw[coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one]
   ·intro i _ hne;rw[coeff_C_mul,coeff_X_pow,if_neg (Ne.symm hne),mul_zero]
   ·intro hmem;exfalso;exact hmem (mem_range.mpr hk)
  ·rw[if_pos (by omega),coeff_mk,Nat.sub_add_cancel (by omega)]
   have hP0 : ∑ i∈range (n+1),coeff k (C (coeff i f)*X^i)=0:=by
    apply sum_eq_zero;intro i hi;rw[mem_range] at hi
    rw[coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero]
   rw[hP0,zero_add]
 have hfp:f^p=P^p+X^((n+1)*p)*Q^p:=by
  rw[hf_eq,v91,mul_pow,← pow_mul]
 have hPp:P^p=∑ i∈range (n+1),C ((coeff i f)^p)*X^(i*p):=by
  dsimp[P]
  have hsum_pow:∀ (s:Finset ℕ) (g:ℕ→ PS S),(∑ i∈s,g i)^p=∑ i∈s,(g i)^p:=by
   intro s g;classical
   induction s using Finset.induction_on with
   | empty=>simp[zero_pow hp_ne]
   | insert a s ha ih=>rw[sum_insert ha,v91,ih,sum_insert ha]
  rw[hsum_pow];apply sum_congr rfl;intro i _
  rw[mul_pow,← map_pow,← pow_mul]
 rw[hfp,map_add,hPp,PowerSeries.coeff_X_pow_mul',if_neg (by have:=(Fact.out:p.Prime).two_le;nlinarith),add_zero,map_sum,coeff_subst_X_pow hp_ne]
 split_ifs with hdvd
 ·obtain ⟨q,hq⟩:=hdvd
  have hq_le:q < n+1:=by have:=(Fact.out:p.Prime).two_le;nlinarith
  rw[sum_eq_single q]
  ·rw[coeff_C_mul,coeff_X_pow,if_pos (by linarith),mul_one,coeff_map,frobenius_def,show n / p=q by rw[hq,Nat.mul_div_cancel_left q (by omega)]]
   simp only[Algebra.algebraMap_self,RingHom.id_apply]
  ·intro i _ hne
   rw[coeff_C_mul,coeff_X_pow,if_neg (by intro heq;exact hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by linarith))),mul_zero]
  ·intro hmem;exfalso;exact hmem (mem_range.mpr hq_le)
 ·apply sum_eq_zero;intro i _
  rw[coeff_C_mul,coeff_X_pow,if_neg (by intro heq;exact hdvd ⟨i,by linarith⟩),mul_zero]
lemma v23 {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [CharP K p]
  {f:PS K} (hd:derivative K f=0) :
  f=subst (X^p) (PowerSeries.mk fun n=>coeff (p*n) f):=by
 have hp_ne:p≠0:=(Fact.out:p.Prime).ne_zero
 ext n
 rw[coeff_subst_X_pow hp_ne]
 split_ifs with hdvd
 ·rw[coeff_mk,Nat.mul_div_cancel' hdvd,Algebra.algebraMap_self,RingHom.id_apply]
 ·cases n with
  | zero=>exfalso;exact hdvd (dvd_zero p)
  | succ k =>
   have hc:=congrArg (coeff k) hd
   rw[coeff_derivative,map_zero] at hc
   have hne:((k:K)+1)≠0:=by
    rw[show (k:K)+1=((k+1:ℕ):K) by push_cast;ring]
    intro h0;exact hdvd ((CharP.cast_eq_zero_iff K p (k+1)).mp h0)
   exact (mul_eq_zero.mp hc).resolve_right hne
lemma v73 {R:Type} [CommRing R] {k:ℕ} (hk:k≠0)
  {f g:PS R}
  (h:subst (X^k:PS R) f =
   subst (X^k:PS R) g) :
  f=g:=by
 ext n
 have hc:=congrArg (coeff (k*n)) h
 simp only[coeff_subst_X_pow hk,dvd_mul_right,↓reduceIte,Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hk),Algebra.algebraMap_self,RingHom.id_apply] at hc
 exact hc
lemma v105 {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [CharP K p]
  (f:PS K) :
  derivative K (subst (X^p) f)=0:=by
 have hp_ne:p≠0:=(Fact.out:p.Prime).ne_zero
 have hXps:HasSubst (X^p:PS K) :=
  hsZ0 (by rw[map_pow,constantCoeff_X,zero_pow hp_ne])
 rw[derivative_subst hXps,derivative_pow,derivative_X,mul_one,show (p:PS K)=C (p:K) from (map_natCast C p).symm,CharP.cast_eq_zero K p,map_zero,zero_mul,mul_zero]
set_option maxHeartbeats 800000 in
theorem v144 {K:Type} [Field K] {p m a k:ℕ} [Fact p.Prime] [CharP K p]
  (hm : 2*m+1=p) (hp13 : 13 < p) (hakp:a^2+5=k*p)
  (fZ:ZMod p →+* K) {s r:K} (hs:s^2=5) (hr:r^2=-5) (har:(a:K)+r=0)
  (hH0:((Polynomial.X^2+4*Polynomial.X+Polynomial.C (2 - s))^m).coeff m=0) :
  let φK:Q4 ℤ →+* K:=Q4.evalRing (Int.castRingHom K) s r hs hr
  let h5K:IsUnit (φK 5):=isUnit_iff_ne_zero.mpr (by
   rw[map_ofNat];intro h0
   have hd:p∣5:=(CharP.cast_eq_zero_iff K p 5).mp h0
   have:=Nat.le_of_dvd (by norm_num) hd;omega)
  ∃ γ_hat:PS K,constantCoeff γ_hat=0 ∧
   γSer φK h5K a=subst (X^(p^2)) γ_hat:=by
 intro φK h5K
 have hp:p.Prime:=Fact.out
 have hp5 : 5 < p:=by omega
 let φI:Q4 ℤ →+* Q4 (IntLoc p):=Q4.map (Int.castRingHom (IntLoc p))
 let h5I:IsUnit (φI 5):=v61 hp5
 let φQ:Q4 ℤ →+* Q4 ℚ:=Q4.map (Int.castRingHom ℚ)
 let h5Q:IsUnit (φQ 5):=v75
 let emb:Q4 (IntLoc p) →+* Q4 ℚ:=Q4.map (IntLoc p).subtype
 have hemb_comp:emb.comp φI=φQ:=by
  ext x;apply Q4.ext'<;>simp[emb,φI,φQ,Q4.map]
 let redK:Q4 (IntLoc p) →+* K:=Q4.evalRing (fZ.comp (v92 p)) s r hs hr
 have hredK_comp:redK.comp φI=φK:=by
  ext x
  simp only[RingHom.comp_apply,redK,φI,φK,Q4.evalRing,Q4.map]
  have hint:∀ z:ℤ,fZ (v92 p (z:IntLoc p))=(z:K):=by
   intro z;rw[map_intCast,map_intCast]
  simp[hint]
 have hBK : φK Q4.BEl=2 - s:=by
  dsimp[φK,Q4.evalRing,Q4.BEl];simp;ring
 have hredK_divByP:∀ x:Q4 (IntLoc p),v52 x→ redK x=0:=by
  rintro x ⟨y,rfl⟩
  rw[map_mul,map_natCast,CharP.cast_eq_zero K p,zero_mul]
 have hfp_mod:=v115 (p:=p) hm
 have hω_2m_K:coeff (2*m) (v1 (φK Q4.BEl))=0:=by
  have hω_Q:=v125 (Q4.BEl:Q4 ℚ) m
  have hB_emb:emb (Q4.BEl:Q4 (IntLoc p))=Q4.BEl:=by
   apply Q4.ext'<;>simp[emb,Q4.BEl,Q4.map];exact map_ofNat (IntLoc p).subtype 2
  have hω_I:coeff (2*m) (v1 (Q4.BEl:Q4 (IntLoc p))) =
    ((Polynomial.X^2+4*Polynomial.X+Polynomial.C (Q4.BEl:Q4 (IntLoc p)))^m).coeff m:=by
   apply v11
   rw[← coeff_map,v44,← Polynomial.coeff_map,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_X,Polynomial.map_C,hB_emb]
   exact hω_Q
  have h1:=congrArg redK hω_I
  rw[← coeff_map,v44,← Polynomial.coeff_map,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_X,Polynomial.map_C] at h1
  have hB_red:redK (Q4.BEl:Q4 (IntLoc p))=φK Q4.BEl:=by rw[← hredK_comp];rfl
  rw[hB_red] at h1;rw[hBK] at h1 ⊢;exact h1.trans hH0
 have hfp_p:coeff p (fmul (φK Q4.BEl) p)=0:=by
  have h1:=hredK_divByP _ hfp_mod.2
  rw[map_sub,← coeff_map,v37,← coeff_map,v44] at h1
  have hB_red:redK (Q4.BEl:Q4 (IntLoc p))=φK Q4.BEl:=by rw[← hredK_comp];rfl
  rw[hB_red,hω_2m_K,sub_zero] at h1;exact h1
 have hfp_deriv:derivative K (fmul (φK Q4.BEl) p)=0:=by
  have hQ:=v127 (Q4.BEl:Q4 ℚ) p
  have hI:subst (fmul (Q4.BEl:Q4 (IntLoc p)) p) (v1 (Q4.BEl:Q4 (IntLoc p)))*derivative (Q4 (IntLoc p)) (fmul (Q4.BEl:Q4 (IntLoc p)) p) =
    (p:PS (Q4 (IntLoc p)))*v1 (Q4.BEl:Q4 (IntLoc p)):=by
   apply map_injective emb v11
   simp only[map_mul,map_natCast,map_subst' emb (v0 _ p),v37,v44]
   have hd_map:∀ f:PS (Q4 (IntLoc p)),PowerSeries.map emb (derivative (Q4 (IntLoc p)) f) =
     derivative (Q4 ℚ) (PowerSeries.map emb f):=by
    intro f;refine PowerSeries.ext fun n=>?_
    simp only[coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
   rw[hd_map,v37]
   have hB_emb:emb (Q4.BEl:Q4 (IntLoc p))=Q4.BEl:=by
    apply Q4.ext'<;>simp[emb,Q4.BEl,Q4.map];exact map_ofNat (IntLoc p).subtype 2
   rw[hB_emb];exact hQ
  have hK:=congrArg (PowerSeries.map redK) hI
  have hd_mapK:∀ f:PS (Q4 (IntLoc p)),PowerSeries.map redK (derivative (Q4 (IntLoc p)) f) =
    derivative K (PowerSeries.map redK f):=by
   intro f;refine PowerSeries.ext fun n=>?_
   simp only[coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
  simp only[map_mul,map_natCast,map_subst' redK (v0 _ p),v37,v44,hd_mapK] at hK
  have hB_red:redK (Q4.BEl:Q4 (IntLoc p))=φK Q4.BEl:=by rw[← hredK_comp];rfl
  rw[hB_red,show (p:PS K)=C (p:K) from (map_natCast C p).symm,CharP.cast_eq_zero K p,map_zero,zero_mul] at hK
  have hω_unit:IsUnit (subst (fmul (φK Q4.BEl) p) (v1 (φK Q4.BEl))) :=
   isUnit_iff_constantCoeff.mpr (by
    rw[v21 (v0 _ p),v16];exact isUnit_one)
  exact (mul_eq_zero.mp hK).resolve_left hω_unit.ne_zero
 set V:PS K:=PowerSeries.mk fun n=>coeff (p*n) (fmul (φK Q4.BEl) p)
 have hfp_V:fmul (φK Q4.BEl) p=subst (X^p) V :=
  v23 hfp_deriv
 have hV0:constantCoeff V=0:=by
  rw[← czZ0];dsimp[V];rw[coeff_mk,mul_zero,czZ0,v0]
 have hV1:coeff 1 V=0:=by
  dsimp[V];rw[coeff_mk,mul_one];exact hfp_p
 let I:Ideal (Pl K):=Ideal.span {Polynomial.X^(p+1)}
 let AK:=Pl K ⧸ I
 let mkQ:Pl K →+* AK:=Ideal.Quotient.mk I
 let toAK:K →+* AK:=mkQ.comp Polynomial.C
 let ε:AK:=mkQ Polynomial.X
 let δ:AK:=ε^p
 haveI:CharP AK p:=by
  refine ⟨fun n=>⟨fun h=>?_,fun h=>?_⟩⟩
  ·have hmem:(Polynomial.C (n:K))∈I:=by
    rw[← Ideal.Quotient.eq_zero_iff_mem]
    simpa [mkQ,toAK] using h
   rw[Ideal.mem_span_singleton] at hmem
   rcases hmem with ⟨q,hq⟩
   have h0:=congrArg (fun f:Pl K=>f.coeff 0) hq
   simp only[Polynomial.coeff_C_zero,Polynomial.coeff_X_pow_mul'] at h0
   rw[if_neg (by omega)] at h0
   exact (CharP.cast_eq_zero_iff K p n).mp h0
  ·rw[← map_natCast toAK,(CharP.cast_eq_zero_iff K p n).mpr h,map_zero]
 have hδ2 : δ^2=0:=by
  dsimp[δ,ε];rw[← pow_mul,← map_pow]
  rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  refine ⟨Polynomial.X^(p - 1),?_⟩
  rw[← pow_add];congr 1;have:=hp.two_le;omega
 have hadd_AK:subst (fadd (toAK (φK Q4.BEl)) X (C ε*X))
    (fmul (toAK (φK Q4.BEl)) p) =
   fadd (toAK (φK Q4.BEl)) (fmul (toAK (φK Q4.BEl)) p)
    (subst (C ε*X) (fmul (toAK (φK Q4.BEl)) p)):=by
  let Fu:=FractionRing (Pl (Q4 ℚ))
  let ιu:Pl (Q4 ℚ) →+* Fu:=algebraMap (Pl (Q4 ℚ)) Fu
  have hιu_inj:Function.Injective ιu:=IsFractionRing.injective (Pl (Q4 ℚ)) Fu
  haveI:CharZero Fu:=by
   refine ⟨fun a b h=>?_⟩
   have h1:(a:Pl (Q4 ℚ))=(b:Pl (Q4 ℚ)):=hιu_inj (by simpa using h)
   have h2:=congrArg (fun f:Pl (Q4 ℚ)=>(f.coeff 0).a) h1
   simp at h2;exact h2
  let uFu:Fu:=ιu Polynomial.X
  let BFu:Fu:=ιu (Polynomial.C Q4.BEl)
  have hFu:=v139 BFu p (g:=(X:PS Fu))
   (h:=C uFu*X) (by simp) (by simp)
  have hX_id:subst X (fmul BFu p)=fmul BFu p:=by
   ext n;rw[v5 _ (by simp) (le_refl _)]
   rw[sum_eq_single n]
   ·rw[coeff_X_pow,if_pos rfl,mul_one]
   ·intro b _ hbn;rw[coeff_X_pow,if_neg hbn.symm,mul_zero]
   ·intro hn;exfalso;exact hn (mem_range.mpr (by omega))
  rw[hX_id] at hFu
  let BPQ:Pl (Q4 ℚ):=Polynomial.C Q4.BEl
  have hPolyQ:subst (fadd BPQ X
     (C Polynomial.X*X)) (fmul BPQ p) =
    fadd BPQ (fmul BPQ p)
     (subst (C Polynomial.X*X) (fmul BPQ p)):=by
   apply map_injective ιu hιu_inj
   have hX0:constantCoeff (X:PS (Pl (Q4 ℚ)))=0:=by simp
   have hCX0:constantCoeff (C Polynomial.X*X :
     PS (Pl (Q4 ℚ)))=0:=by simp
   rw[map_subst' ιu (v7 BPQ hX0 hCX0),v55 ιu BPQ hX0,v37,v55 ιu BPQ (v0 BPQ p),v37,map_subst' ιu hCX0,v37,map_mul,map_C,map_X]
   exact hFu
  let polyEmb:Pl (Q4 (IntLoc p)) →+* Pl (Q4 ℚ):=Polynomial.mapRingHom emb
  have hpolyEmb_inj:Function.Injective polyEmb:=Polynomial.map_injective emb v11
  let BPI:Pl (Q4 (IntLoc p)):=Polynomial.C Q4.BEl
  have hX0I:constantCoeff (X:PS (Pl (Q4 (IntLoc p))))=0:=by simp
  have hCX0I:constantCoeff (C Polynomial.X*X :
    PS (Pl (Q4 (IntLoc p))))=0:=by simp
  have hPolyI:subst (fadd BPI X
     (C Polynomial.X*X)) (fmul BPI p) =
    fadd BPI (fmul BPI p)
     (subst (C Polynomial.X*X) (fmul BPI p)):=by
   apply map_injective polyEmb hpolyEmb_inj
   have hB_pe:polyEmb BPI=BPQ:=by
    dsimp[polyEmb,BPI,BPQ];rw[Polynomial.map_C];congr 1
   have hX_pe:polyEmb Polynomial.X=Polynomial.X:=by
    dsimp[polyEmb];rw[Polynomial.map_X]
   rw[map_subst' polyEmb (v7 BPI hX0I hCX0I),v55 polyEmb BPI hX0I,v37,v55 polyEmb BPI (v0 BPI p),v37,map_subst' polyEmb hCX0I,v37,map_mul,map_C,map_X,hB_pe,hX_pe]
   exact hPolyQ
  let toAK_I:Pl (Q4 (IntLoc p)) →+* AK:=mkQ.comp (Polynomial.mapRingHom redK)
  have hmap:=congrArg (PowerSeries.map toAK_I) hPolyI
  have hB_I:toAK_I BPI=toAK (φK Q4.BEl):=by
   dsimp[toAK_I,toAK,BPI]
   rw[Polynomial.map_C]
   have hB_red:redK (Q4.BEl:Q4 (IntLoc p))=φK Q4.BEl:=by rw[← hredK_comp];rfl
   rw[hB_red]
  have hX_I:toAK_I Polynomial.X=ε:=by
   dsimp[toAK_I,ε];rw[Polynomial.map_X]
  rw[map_subst' toAK_I (v7 BPI hX0I hCX0I),v55 toAK_I BPI hX0I,v37,v55 toAK_I BPI (v0 BPI p),v37,map_subst' toAK_I hCX0I,v37,map_mul,map_C,map_X,hB_I,hX_I] at hmap
  exact hmap
 set V_AK:PS AK:=PowerSeries.map toAK V
 have hfp_AK:fmul (toAK (φK Q4.BEl)) p=subst (X^p) V_AK:=by
  have h:=congrArg (PowerSeries.map toAK) hfp_V
  rw[v37,map_subst' toAK (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero]),map_pow,map_X] at h
  exact h
 have hV_AK_0:constantCoeff V_AK=0:=by
  dsimp[V_AK];rw[constantCoeff_map',hV0,map_zero]
 have hV_AK_1:coeff 1 V_AK=0:=by
  dsimp[V_AK];rw[hV1,map_zero]
 have hRHS_zero:subst (C ε*X) (fmul (toAK (φK Q4.BEl)) p)=0:=by
  have hXps:HasSubst (X^p:PS AK) :=
   hsZ0 (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero])
  have hεXs:HasSubst (C ε*X:PS AK) :=
   hsZ0 (by simp)
  rw[hfp_AK,subst_comp_subst_apply hXps hεXs,← csZ0 hεXs,map_pow,substAlgHom_X,mul_pow,← map_pow]
  ext n
  have hδX0:constantCoeff (C δ*(X:PS AK)^p)=0:=by
   rw[map_mul,show constantCoeff ((X:PS AK)^p)=0 by
    rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero],mul_zero]
  rw[v5 V_AK hδX0 (le_refl _),map_zero]
  apply sum_eq_zero;intro d _
  cases d with
  | zero=>rw[czZ0,hV_AK_0,zero_mul]
  | succ d =>
   cases d with
   | zero=>rw[hV_AK_1,zero_mul]
   | succ d =>
    have hδpow:(C δ*(X:PS AK)^p)^(d+2)=0:=by
     rw[mul_pow,← map_pow,pow_add,hδ2,mul_zero,map_zero,zero_mul]
    rw[hδpow,map_zero,mul_zero]
 rw[hRHS_zero,v67 _ (v0 _ p)] at hadd_AK
 have hpow_fadd:(fadd (toAK (φK Q4.BEl)) X (C ε*X))^p =
   fadd (toAK (φK Q4.BEl)^p) (X^p) (C δ*X^p):=by
  have hXps:HasSubst (X^p:PS AK) :=
   hsZ0 (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero])
  rw[v68,v55 (frobenius AK p) _ (by simp),map_mul,map_C]
  simp only[map_X,frobenius_def]
  rw[v147 _ (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero]) (by simp) (by simp),subst_X hXps,← csZ0 hXps,map_mul,substAlgHom_X,csZ0 hXps,subst_C']
 set Bp:K:=(φK Q4.BEl)^p
 set gp:PS K:=X^p
 have hgp0:constantCoeff gp=0:=by
  dsimp[gp];rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero]
 set lam0:PS K:=v34 Bp gp 0
 set uK:PS K:=gp - (4+2*C Bp*lam0)*subst gp (wSer Bp)*(((v6 Bp gp 0).unit⁻¹:(PS K)ˣ):PS K)
 have huK_p:coeff p uK=1:=by
  dsimp[uK,gp]
  rw[map_sub,coeff_X_pow,if_pos rfl]
  have hw_ord:∀ j < 3*p,coeff j (subst (X^p:PS K) (wSer Bp))=0:=by
   intro j hj
   rw[coeff_subst_X_pow hp.ne_zero]
   split_ifs with hdvd
   ·rw[v19,Algebra.algebraMap_self,RingHom.id_apply]
    have:j / p < 3:=Nat.div_lt_of_lt_mul (by linarith)
    interval_cases (j / p)<;>simp[v18]
   ·rfl
  have hmul0:coeff p ((4+2*C Bp*lam0) *
    subst (X^p:PS K) (wSer Bp)*(((v6 Bp (X^p) 0).unit⁻¹:(PS K)ˣ):PS K))=0:=by
   have hre:(4+2*C Bp*lam0)*subst (X^p:PS K) (wSer Bp)*(((v6 Bp (X^p) 0).unit⁻¹:(PS K)ˣ):PS K) =
     subst (X^p:PS K) (wSer Bp)*((4+2*C Bp*lam0)*(((v6 Bp (X^p) 0).unit⁻¹:(PS K)ˣ):PS K)):=by ring
   rw[hre,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   apply sum_eq_zero;intro i hi;rw[mem_range] at hi
   rw[hw_ord i (by have:=hp.two_le;omega),zero_mul]
  rw[hmul0,sub_zero]
 have hfadd_δ:fadd (toAK (φK Q4.BEl)^p) (X^p) (C δ*X^p) =
   X^p+C δ*PowerSeries.map toAK uK:=by
  have hBp_map:toAK Bp=toAK (φK Q4.BEl)^p:=map_pow toAK _ p
  set gA:PS AK:=X^p
  have hgA0:constantCoeff gA=0:=by
   dsimp[gA];rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero]
  have hlam0_map:PowerSeries.map toAK lam0=v34 (toAK Bp) gA 0:=by
   dsimp[lam0,gp,gA];simp[v113,map_X]
  have hlam_δ:v34 (toAK Bp) gA (C δ*gA) =
    (1+C δ)*PowerSeries.map toAK lam0:=by
   rw[hlam0_map]
   ext n
   rw[add_mul,one_mul,map_add,coeff_C_mul]
   dsimp[v34]
   rw[coeff_mk,coeff_mk,mul_sum,← sum_add_distrib]
   apply sum_congr rfl;intro d _
   cases d with
   | zero=>simp[v18]
   | succ d =>
    cases d with
    | zero=>simp[v18]
    | succ d =>
     rw[sum_range_succ,sum_range_succ]
     have hrest : ∑ i∈range d,coeff n (gA^i*(C δ*gA)^(d+1+1 - 1 - i))=0:=by
      apply sum_eq_zero;intro i hi;rw[mem_range] at hi
      rw[mul_pow,← map_pow,show d+1+1 - 1 - i=(d+1+1 - 1 - i - 2)+2 by omega,pow_add,hδ2,mul_zero,map_zero,zero_mul,mul_zero,map_zero]
     rw[hrest,zero_add,show d+1+1 - 1 - (d+1)=0 by omega,show d+1+1 - 1 - d=1 by omega,pow_zero,mul_one,pow_one,show gA^d*(C δ*gA)=C δ*gA^(d+1) by rw[pow_succ];ring,coeff_C_mul]
     have hzero : ∑ i∈range (d+2),coeff n (gA^i*(0:PS AK)^(d+2 - 1 - i)) =
       coeff n (gA^(d+1)):=by
      rw[sum_range_succ]
      have h0 : ∑ i∈range (d+1),coeff n (gA^i*(0:PS AK)^(d+2 - 1 - i))=0:=by
       apply sum_eq_zero;intro i hi;rw[mem_range] at hi
       rw[zero_pow (by omega),mul_zero,map_zero]
      rw[h0,zero_add,show d+2 - 1 - (d+1)=0 by omega,pow_zero,mul_one]
     rw[hzero];ring
  have hnu_δ:v56 (toAK Bp) gA (C δ*gA) =
    -C δ*subst gA (wSer (toAK Bp)):=by
   have hlam0_g:PowerSeries.map toAK lam0*gA=subst gA (wSer (toAK Bp)):=by
    have h1:=v30 (toAK Bp) hgA0 (map_zero _)
    rw[subst_zero_of_constantCoeff_zero (v31 _)] at h1
    rw[hlam0_map];linear_combination -h1
   dsimp[v56]
   rw[hlam_δ,mul_assoc,hlam0_g];ring
  rw[← hBp_map]
  have hCδ2:(C δ:PS AK)^2=0:=by rw[← map_pow,hδ2,map_zero]
  have hden_eq:v9 (toAK Bp) gA (C δ*gA)*C δ =
    PowerSeries.map toAK (v9 Bp gp 0)*C δ:=by
   have hden_map:PowerSeries.map toAK (v9 Bp gp 0) =
     1+4*PowerSeries.map toAK lam0+C (toAK Bp)*PowerSeries.map toAK lam0^2:=by
    dsimp[v9,lam0]
    simp only[map_add,map_mul,map_pow,map_one,map_ofNat,map_C]
   rw[hden_map]
   dsimp[v9]
   rw[hlam_δ]
   set Cδ:PS AK:=C δ
   have hCδ2':Cδ^2=0:=hCδ2
   linear_combination (4*PowerSeries.map toAK lam0+C (toAK Bp)*PowerSeries.map toAK lam0^2*(2+Cδ))*hCδ2'
  have hnum_eq:(4+2*C (toAK Bp)*v34 (toAK Bp) gA (C δ*gA))*v56 (toAK Bp) gA (C δ*gA) =
    -C δ*(4+2*C (toAK Bp)*PowerSeries.map toAK lam0) *
     subst gA (wSer (toAK Bp)):=by
   rw[hlam_δ,hnu_δ]
   set Cδ:PS AK:=C δ
   have hCδ2':Cδ^2=0:=hCδ2
   linear_combination -2*C (toAK Bp)*PowerSeries.map toAK lam0 *
    subst gA (wSer (toAK Bp))*hCδ2'
  have hmul_den:=v43 (toAK Bp) gA (C δ*gA)
  have huK_mul:(PowerSeries.map toAK uK - gA)*PowerSeries.map toAK (v9 Bp gp 0) =
    -(4+2*C (toAK Bp)*PowerSeries.map toAK lam0) *
     subst gA (wSer (toAK Bp)):=by
   have huK_K:(uK - gp)*v9 Bp gp 0 =
     -(4+2*C Bp*lam0)*subst gp (wSer Bp):=by
    dsimp[uK]
    calc
     (gp - (4+2*C Bp*lam0)*subst gp (wSer Bp)*(((v6 Bp gp 0).unit⁻¹:(PS K)ˣ):PS K) - gp)*v9 Bp gp 0
      = -(4+2*C Bp*lam0)*subst gp (wSer Bp)*((((v6 Bp gp 0).unit⁻¹:(PS K)ˣ):PS K)*v9 Bp gp 0):=by ring
     _=_:=by rw[(v6 Bp gp 0).val_inv_mul,mul_one]
   have h1:=congrArg (PowerSeries.map toAK) huK_K
   simp only[map_mul,map_sub,map_neg,map_add,map_ofNat,map_C,map_subst' toAK hgp0,v123] at h1
   have hgp_map:PowerSeries.map toAK gp=gA:=by dsimp[gp,gA];rw[map_pow,map_X]
   rw[hgp_map] at h1;exact h1
  have hdiff:(fadd (toAK Bp) gA (C δ*gA) - (gA+C δ*PowerSeries.map toAK uK))*v9 (toAK Bp) gA (C δ*gA)=0:=by
   linear_combination hmul_den+hnum_eq - (PowerSeries.map toAK uK - gA)*hden_eq -
    C δ*huK_mul
  have h4:=congrArg (fun x:PS AK =>
   x*(((v6 (toAK Bp) gA (C δ*gA)).unit⁻¹:(PS AK)ˣ):PS AK)) hdiff
  rw[mul_assoc,(v6 (toAK Bp) gA (C δ*gA)).mul_val_inv,mul_one,zero_mul] at h4
  exact sub_eq_zero.mp h4
 have hTaylor:subst (X^p+C δ*PowerSeries.map toAK uK) V_AK =
   subst (X^p) V_AK+C δ*PowerSeries.map toAK uK *
    subst (X^p) (derivative AK V_AK):=by
  have hCδ2:(C δ:PS AK)^2=0:=by rw[← map_pow,hδ2,map_zero]
  have hpow_tay:∀ d:ℕ,(X^p+C δ*PowerSeries.map toAK uK)^d =
    (X^p)^d+(d:PS AK)*(X^p)^(d - 1)*(C δ*PowerSeries.map toAK uK):=by
   intro d;induction d with
   | zero=>simp
   | succ d ih =>
    rw[pow_succ,ih,pow_succ]
    cases d with
    | zero=>simp
    | succ d =>
     simp only[Nat.add_sub_cancel,Nat.cast_succ]
     linear_combination ((d+1:PS AK)*(X^p)^d*PowerSeries.map toAK uK^2)*hCδ2
  have hXp0:constantCoeff (X^p:PS AK)=0:=by
   rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero]
  have huK0:constantCoeff uK=0:=by
   dsimp[uK]
   rw[map_sub,hgp0,zero_sub,map_mul,map_mul,v3 hgp0 (v31 _),mul_zero,zero_mul,neg_zero]
  have hsum0:constantCoeff (X^p+C δ*PowerSeries.map toAK uK)=0:=by
   rw[map_add,hXp0,map_mul,constantCoeff_map',huK0,map_zero,mul_zero,add_zero]
  ext n
  rw[v5 V_AK hsum0 (le_refl _),map_add,v5 V_AK hXp0 (le_refl _)]
  have hL_split : ∑ d∈range (n+1),coeff d V_AK*coeff n ((X^p+C δ*PowerSeries.map toAK uK)^d) =
    ∑ d∈range (n+1),coeff d V_AK*coeff n ((X^p)^d)+∑ d∈range (n+1),coeff d V_AK*coeff n
     ((d:PS AK)*(X^p)^(d - 1)*(C δ*PowerSeries.map toAK uK)):=by
   rw[← sum_add_distrib];apply sum_congr rfl;intro d _
   rw[hpow_tay d,map_add,mul_add]
  rw[hL_split];congr 1
  rw[sum_range_succ']
  simp only[Nat.cast_zero,zero_mul,map_zero,mul_zero,add_zero,Nat.add_sub_cancel]
  have hR:coeff n (C δ*PowerSeries.map toAK uK *
    subst (X^p) (derivative AK V_AK)) =
    coeff n (C δ*PowerSeries.map toAK uK*∑ d∈range n,C (coeff d (derivative AK V_AK))*(X^p)^d):=by
   rw[coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   apply sum_congr rfl;intro i hi;rw[mem_range] at hi
   by_cases hi0:i=0
   ·subst hi0
    have h0:coeff 0 (C δ*PowerSeries.map toAK uK)=0:=by
     rw[czZ0,map_mul,constantCoeff_map',huK0,map_zero,mul_zero]
    rw[h0,zero_mul,zero_mul]
   ·congr 1
    rw[v5 _ hXp0 (by omega:n - i+1≤ n),map_sum]
    apply sum_congr rfl;intro d _;rw[coeff_C_mul]
  rw[hR,mul_sum,map_sum]
  apply sum_congr rfl;intro d _
  rw[coeff_derivative]
  have hterm:C δ*PowerSeries.map toAK uK*(C (coeff (d+1) V_AK*((d:AK)+1))*(X^p)^d) =
    C (coeff (d+1) V_AK)*(((d+1:ℕ):PS AK)*(X^p)^d*(C δ*PowerSeries.map toAK uK)):=by
   rw[map_mul,map_add,map_natCast,map_one,Nat.cast_succ];ring
  rw[hterm,coeff_C_mul]
 have hkill_AK:C δ*PowerSeries.map toAK
   (uK*subst (X^p) (derivative K V))=0:=by
  have hXps:HasSubst (X^p:PS AK) :=
   hsZ0 (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero])
  have hfadd_s:HasSubst (fadd (toAK (φK Q4.BEl)) X (C ε*X)) :=
   hsZ0 (v7 _ (by simp) (by simp))
  rw[hfp_AK,subst_comp_subst_apply hXps hfadd_s,← csZ0 hfadd_s,map_pow,substAlgHom_X,hpow_fadd,hfadd_δ,hTaylor] at hadd_AK
  have h0:C δ*PowerSeries.map toAK uK *
    subst (X^p) (derivative AK V_AK)=0:=by
   linear_combination hadd_AK
  have hdV_map:derivative AK V_AK=PowerSeries.map toAK (derivative K V):=by
   dsimp[V_AK];ext n;simp[coeff_map,coeff_derivative]
  rw[hdV_map,← map_X (f:=toAK),← map_pow,← map_subst' toAK (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero]),mul_assoc,← map_mul] at h0
  exact h0
 have hδ_cancel:∀ c:K,δ*toAK c=0→ c=0:=by
  intro c hc
  have hmem:Polynomial.X^p*Polynomial.C c∈I:=by
   rw[← Ideal.Quotient.eq_zero_iff_mem,map_mul,map_pow]
   exact hc
  rw[Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q,hq⟩
  have hcoeff:=congrArg (fun f:Pl K=>f.coeff p) hq
  rw[mul_comm,Polynomial.coeff_C_mul_X_pow,if_pos rfl,Polynomial.coeff_X_pow_mul',if_neg (by omega)] at hcoeff
  exact hcoeff
 have huV'_0:uK*subst (X^p) (derivative K V)=0:=by
  ext n
  have hc:=congrArg (coeff n) hkill_AK
  rw[coeff_C_mul,coeff_map,map_zero] at hc
  exact hδ_cancel _ hc
 have huK_ne:uK≠0:=by
  intro h;rw[h,map_zero] at huK_p;exact zero_ne_one huK_p
 have hV'_sub0:subst (X^p) (derivative K V)=0 :=
  (mul_eq_zero.mp huV'_0).resolve_left huK_ne
 have hV'_0:derivative K V=0:=by
  apply v73 hp.ne_zero
  rw[hV'_sub0,← csZ0 (hsZ0
   (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero])),map_zero]
 set W:PS K:=PowerSeries.mk fun n=>coeff (p*n) V
 have hV_W:V=subst (X^p) W:=v23 hV'_0
 have hW0:constantCoeff W=0:=by
  rw[← czZ0];dsimp[W];rw[coeff_mk,mul_zero,czZ0,hV0]
 have hγa_deriv:derivative K (γSer φK h5K a)=0:=by
  have hQ:=v148 φQ h5Q a
  have hI:subst (γSer φI h5I a) (v1 (φI Q4.BEl))*derivative (Q4 (IntLoc p)) (γSer φI h5I a) =
    C (φI Q4.rEl+(a:Q4 (IntLoc p)))*v1 (φI Q4.BEl):=by
   apply map_injective emb v11
   have hd_map:∀ f:PS (Q4 (IntLoc p)),PowerSeries.map emb (derivative (Q4 (IntLoc p)) f) =
     derivative (Q4 ℚ) (PowerSeries.map emb f):=by
    intro f;refine PowerSeries.ext fun n=>?_
    simp only[coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
   simp only[map_mul,map_subst' emb (v2 φI h5I a),v54 φI emb h5I (hemb_comp.symm ▸ h5Q),v44,hd_map,map_C]
   have h1:emb (φI Q4.BEl)=φQ Q4.BEl:=by rw[← hemb_comp];rfl
   have h2:emb (φI Q4.rEl+(a:Q4 (IntLoc p)))=φQ Q4.rEl+(a:Q4 ℚ):=by
    rw[map_add,map_natCast,show emb (φI Q4.rEl)=(emb.comp φI) Q4.rEl from rfl,hemb_comp]
   have h3 : γSer (emb.comp φI) (hemb_comp.symm ▸ h5Q) a=γSer φQ h5Q a :=
    v39 hemb_comp _ _ a
   rw[h1,h2,h3];exact hQ
  have hK:=congrArg (PowerSeries.map redK) hI
  have hd_mapK:∀ f:PS (Q4 (IntLoc p)),PowerSeries.map redK (derivative (Q4 (IntLoc p)) f) =
    derivative K (PowerSeries.map redK f):=by
   intro f;refine PowerSeries.ext fun n=>?_
   simp only[coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
  simp only[map_mul,map_subst' redK (v2 φI h5I a),v54 φI redK h5I (hredK_comp.symm ▸ h5K),v44,hd_mapK,map_C] at hK
  have h1:redK (φI Q4.BEl)=φK Q4.BEl:=by rw[← hredK_comp];rfl
  have h2:redK (φI Q4.rEl+(a:Q4 (IntLoc p)))=(a:K)+r:=by
   rw[map_add,map_natCast,show redK (φI Q4.rEl)=(redK.comp φI) Q4.rEl from rfl,hredK_comp];dsimp[φK,Q4.evalRing,Q4.rEl];simp[add_comm]
  have h3 : γSer (redK.comp φI) (hredK_comp.symm ▸ h5K) a=γSer φK h5K a :=
   v39 hredK_comp _ _ a
  rw[h1,h2,h3,har,map_zero,zero_mul] at hK
  have hω_unit:IsUnit (subst (γSer φK h5K a) (v1 (φK Q4.BEl))) :=
   isUnit_iff_constantCoeff.mpr (by
    rw[v21 (v2 φK h5K a),v16];exact isUnit_one)
  exact (mul_eq_zero.mp hK).resolve_left hω_unit.ne_zero
 have hγBar_deriv_unit:IsUnit (derivative K (v35 φK h5K a)):=by
  have hQ:=v128 φQ h5Q a
  have hI:subst (v35 φI h5I a) (v1 (φI Q4.BEl))*derivative (Q4 (IntLoc p)) (v35 φI h5I a) =
    C ((a:Q4 (IntLoc p)) - φI Q4.rEl)*v1 (φI Q4.BEl):=by
   apply map_injective emb v11
   have hd_map:∀ f:PS (Q4 (IntLoc p)),PowerSeries.map emb (derivative (Q4 (IntLoc p)) f) =
     derivative (Q4 ℚ) (PowerSeries.map emb f):=by
    intro f;refine PowerSeries.ext fun n=>?_
    simp only[coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
   simp only[map_mul,map_subst' emb (v27 φI h5I a),v102 φI emb h5I (hemb_comp.symm ▸ h5Q),v44,hd_map,map_C]
   have h1:emb (φI Q4.BEl)=φQ Q4.BEl:=by rw[← hemb_comp];rfl
   have h2:emb ((a:Q4 (IntLoc p)) - φI Q4.rEl)=(a:Q4 ℚ) - φQ Q4.rEl:=by
    rw[map_sub,map_natCast,show emb (φI Q4.rEl)=(emb.comp φI) Q4.rEl from rfl,hemb_comp]
   have h3:v35 (emb.comp φI) (hemb_comp.symm ▸ h5Q) a=v35 φQ h5Q a :=
    v83 hemb_comp _ _ a
   rw[h1,h2,h3];exact hQ
  have hK:=congrArg (PowerSeries.map redK) hI
  have hd_mapK:∀ f:PS (Q4 (IntLoc p)),PowerSeries.map redK (derivative (Q4 (IntLoc p)) f) =
    derivative K (PowerSeries.map redK f):=by
   intro f;refine PowerSeries.ext fun n=>?_
   simp only[coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
  simp only[map_mul,map_subst' redK (v27 φI h5I a),v102 φI redK h5I (hredK_comp.symm ▸ h5K),v44,hd_mapK,map_C] at hK
  have h1:redK (φI Q4.BEl)=φK Q4.BEl:=by rw[← hredK_comp];rfl
  have h2:redK ((a:Q4 (IntLoc p)) - φI Q4.rEl)=(a:K) - r:=by
   rw[map_sub,map_natCast,show redK (φI Q4.rEl)=(redK.comp φI) Q4.rEl from rfl,hredK_comp];dsimp[φK,Q4.evalRing,Q4.rEl];simp
  have h3:v35 (redK.comp φI) (hredK_comp.symm ▸ h5K) a=v35 φK h5K a :=
   v83 hredK_comp _ _ a
  rw[h1,h2,h3] at hK
  have hc0:=congrArg constantCoeff hK
  rw[map_mul,map_mul,v21 (v27 φK h5K a),v16,one_mul,constantCoeff_C,mul_one] at hc0
  rw[isUnit_iff_constantCoeff,hc0]
  refine isUnit_iff_ne_zero.mpr (fun h0=>?_)
  have h2r:(2:K)*r=0:=by linear_combination har - h0
  have h2ne:(2:K)≠0:=by
   intro h;have hd:=(CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
   have:=Nat.le_of_dvd (by norm_num) hd;omega
  have hr0:r=0:=(mul_eq_zero.mp h2r).resolve_left h2ne
  rw[hr0,zero_pow two_ne_zero] at hr
  have h50:(5:K)=0:=by linear_combination hr
  have hd:=(CharP.cast_eq_zero_iff K p 5).mp (by simpa using h50)
  have:=Nat.le_of_dvd (by norm_num) hd;omega
 have hcomp_K:subst (γSer φK h5K a) (v35 φK h5K a) =
   subst (fmul (φK Q4.BEl) p) (fmul (φK Q4.BEl) k):=by
  have hQ:=v124 φQ h5Q hakp
  have hI:subst (γSer φI h5I a) (v35 φI h5I a) =
    subst (fmul (φI Q4.BEl) p) (fmul (φI Q4.BEl) k):=by
   apply map_injective emb v11
   simp only[map_subst' emb (v2 φI h5I a),map_subst' emb (v0 _ p),v54 φI emb h5I (hemb_comp.symm ▸ h5Q),v102 φI emb h5I (hemb_comp.symm ▸ h5Q),v37]
   have h1:emb (φI Q4.BEl)=φQ Q4.BEl:=by rw[← hemb_comp];rfl
   have h2 : γSer (emb.comp φI) (hemb_comp.symm ▸ h5Q) a=γSer φQ h5Q a:=v39 hemb_comp _ _ a
   have h3:v35 (emb.comp φI) (hemb_comp.symm ▸ h5Q) a=v35 φQ h5Q a:=v83 hemb_comp _ _ a
   rw[h1,h2,h3];exact hQ
  have hK:=congrArg (PowerSeries.map redK) hI
  simp only[map_subst' redK (v2 φI h5I a),map_subst' redK (v0 _ p),v54 φI redK h5I (hredK_comp.symm ▸ h5K),v102 φI redK h5I (hredK_comp.symm ▸ h5K),v37] at hK
  have h1:redK (φI Q4.BEl)=φK Q4.BEl:=by rw[← hredK_comp];rfl
  have h2 : γSer (redK.comp φI) (hredK_comp.symm ▸ h5K) a=γSer φK h5K a:=v39 hredK_comp _ _ a
  have h3:v35 (redK.comp φI) (hredK_comp.symm ▸ h5K) a=v35 φK h5K a:=v83 hredK_comp _ _ a
  rw[h1,h2,h3] at hK;exact hK
 set γ_t:PS K:=PowerSeries.mk fun n=>coeff (p*n) (γSer φK h5K a)
 have hγ_t : γSer φK h5K a=subst (X^p) γ_t :=
  v23 hγa_deriv
 have hγ_t0:constantCoeff γ_t=0:=by
  rw[← czZ0];dsimp[γ_t]
  rw[coeff_mk,mul_zero,czZ0,v2]
 have hXps:HasSubst (X^p:PS K) :=
  hsZ0 (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero])
 have hγts:HasSubst γ_t:=hsZ0 hγ_t0
 have hWs:HasSubst W:=hsZ0 hW0
 have hpeel:subst γ_t (v35 φK h5K a) =
   subst (X^p:PS K) (subst W (fmul (φK Q4.BEl) k)):=by
  apply v73 hp.ne_zero
  rw[subst_comp_subst_apply hγts hXps,← hγ_t,hcomp_K,hfp_V,hV_W]
  have hWXp0:constantCoeff (subst (X^p:PS K) W)=0 :=
   v3 (by rw[map_pow,constantCoeff_X,zero_pow hp.ne_zero]) hW0
  have hWXp_s:HasSubst (subst (X^p:PS K) W) :=
   hsZ0 hWXp0
  calc
   subst (subst (X^p:PS K)
      (subst (X^p:PS K) W)) (fmul (φK Q4.BEl) k)
    = subst (X^p:PS K)
      (subst (subst (X^p:PS K) W) (fmul (φK Q4.BEl) k)) :=
     (subst_comp_subst_apply hWXp_s hXps _).symm
   _=subst (X^p:PS K)
      (subst (X^p:PS K) (subst W (fmul (φK Q4.BEl) k))):=by
     rw[subst_comp_subst_apply hWs hXps]
 have hγt_deriv:derivative K γ_t=0:=by
  have hd:=congrArg (derivative K) hpeel
  rw[derivative_subst hγts,v105] at hd
  have hunit:IsUnit (subst γ_t (derivative K (v35 φK h5K a))) :=
   isUnit_iff_constantCoeff.mpr (by
    rw[v21 hγ_t0]
    exact isUnit_iff_constantCoeff.mp hγBar_deriv_unit)
  exact (mul_eq_zero.mp hd).resolve_left hunit.ne_zero
 set γ_hat:PS K:=PowerSeries.mk fun n=>coeff (p*n) γ_t
 have hγ_hat : γ_t=subst (X^p) γ_hat :=
  v23 hγt_deriv
 have hγ_hat0:constantCoeff γ_hat=0:=by
  rw[← czZ0];dsimp[γ_hat]
  rw[coeff_mk,mul_zero,czZ0,hγ_t0]
 refine ⟨γ_hat,hγ_hat0,?_⟩
 rw[hγ_t,hγ_hat,subst_comp_subst_apply hXps hXps,← csZ0 hXps,map_pow,substAlgHom_X,← pow_mul,← sq]
abbrev FracPS (F:Type) [Field F]:=FractionRing (PS F)
lemma v86 {R:Type} [CommRing R] [Nontrivial R] (φ:Q4 ℤ →+* R) (p:v22) :
  ∀ d:ℕ,p.length≤ d+1→ (v4 φ p).natDegree≤ d:=by
 induction p with
 | nil=>intro d _;simp[v4]
 | cons a as ih =>
  intro d hd
  simp only[v4,List.length_cons] at hd ⊢
  cases d with
  | zero =>
   have has:as=[]:=List.eq_nil_of_length_eq_zero (by omega)
   subst has;simp[v4]
  | succ d =>
   refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
   exact le_trans (Polynomial.natDegree_mul_le) (by rw[Polynomial.natDegree_X];have:=ih d (by omega);omega)
def v42 {R:Type} [CommRing R] (P:Pl R) (d:ℕ) (z:PS R):PS R :=
 ∑ i∈range (d+1),C (P.coeff i)*z^(d - i)
lemma v48 {R:Type} [CommRing R] (P:Pl R) (d:ℕ)
  {z:PS R} (hz:constantCoeff z=0) :
  constantCoeff (v42 P d z)=P.coeff d:=by
 dsimp[v42];rw[map_sum,sum_eq_single d]
 ·simp
 ·intro i hi hne;rw[mem_range] at hi
  rw[map_mul,map_pow,hz,zero_pow (by omega),mul_zero]
 ·intro hmem;exfalso;exact hmem (mem_range.mpr (by omega))
lemma v53 {F:Type} [Field F] (P:Pl F) (d:ℕ) (hd:P.natDegree≤ d)
  (z:PS F) (hz:z≠0) :
  algebraMap (PS F) (FracPS F) (v42 P d z) =
   (algebraMap (PS F) (FracPS F) z)^d*Polynomial.aeval (algebraMap (PS F) (FracPS F) z)⁻¹ P:=by
 let ι:PS F →+* FracPS F:=algebraMap (PS F) (FracPS F)
 have hiz : ι z≠0:=fun h=>hz (IsFractionRing.injective (PS F) (FracPS F) (by rwa [map_zero]))
 change ι (v42 P d z)=(ι z)^d*Polynomial.aeval (ι z)⁻¹ P
 rw[Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd),mul_sum]
 dsimp[v42];rw[map_sum]
 apply sum_congr rfl;intro i hi;rw[mem_range] at hi
 rw[map_mul,map_pow,Algebra.smul_def]
 have hC : ι (C (P.coeff i))=algebraMap F (FracPS F) (P.coeff i):=rfl
 rw[hC]
 have hpow:(ι z)^(d - i)=(ι z)^d*((ι z)⁻¹)^i:=by
  rw[inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero i hiz)
  rw[← pow_add,Nat.sub_add_cancel (by omega:i≤ d),mul_assoc,inv_mul_cancel₀ (pow_ne_zero i hiz),mul_one]
 rw[hpow];ring
lemma v36 {F:Type} [Field F] (B:F):zSer B≠0:=by
 intro h;have hc:=congrArg (coeff 2) h
 simp only[zSer,PowerSeries.coeff_X_pow_mul',le_refl,↓reduceIte,Nat.sub_self,czZ0,v29,map_zero] at hc
 exact one_ne_zero hc
lemma v94 {F:Type} [Field F] (B:F):wSer B≠0:=by
 intro h;have hc:=congrArg (coeff 3) h
 rw[v19,map_zero] at hc;simp[v18] at hc
lemma v13 {F:Type} [Field F] (B:F) (P:Pl F) :
  Polynomial.aeval ((algebraMap (PS F) (FracPS F) (zSer B))⁻¹) P=0↔P=0:=by
 constructor
 ·intro h;by_contra hP
  have heq:=v53 P P.natDegree (le_refl _) (zSer B) (v36 B)
  rw[h,mul_zero] at heq
  have h0:v42 P P.natDegree (zSer B)=0 :=
   IsFractionRing.injective (PS F) (FracPS F) (by rw[map_zero];exact heq)
  have hc:=congrArg constantCoeff h0
  rw[v48 P P.natDegree (v38 B),map_zero] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hP hc
 ·rintro rfl;simp
lemma v97 {R:Type} [CommRing R] (B:R) {g:PS R} (hg:constantCoeff g=0) :
  subst g (zSer B)=g^2*subst g (uSer B):=by
 have hgs:HasSubst g:=hsZ0 hg
 dsimp[zSer]
 rw[← csZ0 hgs,map_mul,map_pow,substAlgHom_X,csZ0 hgs]
lemma v17 {R:Type} [CommRing R] (B:R) {g:PS R}
  (hg:constantCoeff g=0) :
  subst g (wSer B)=g*subst g (zSer B):=by
 have hgs:HasSubst g:=hsZ0 hg
 have hwz:wSer B=X*zSer B:=by dsimp[zSer];rw[v25];ring
 rw[hwz,← csZ0 hgs,map_mul,substAlgHom_X,csZ0 hgs]
lemma v47 {F:Type} [Field F] (B:F) {g:PS F}
  (hg:constantCoeff g=0) (hgne:g≠0) :
  subst g (wSer B)≠0:=by
 rw[v17 B hg,v97 B hg]
 have hu:IsUnit (subst g (uSer B)) :=
  isUnit_iff_constantCoeff.mpr (by
   rw[v21 hg,v29];exact isUnit_one)
 exact mul_ne_zero hgne (mul_ne_zero (pow_ne_zero 2 hgne) hu.ne_zero)
lemma v80 {K:Type} [Field K] (B c:K) {γ:PS K}
  (hγ0:constantCoeff γ=0) (hγ1:coeff 1 γ=c)
  {N D:Pl K} (hdeg:N.natDegree=D.natDegree+1)
  (hrel:algebraMap (PS K) (FracPS K) (subst γ (zSer B))*Polynomial.aeval ((algebraMap (PS K) (FracPS K) (zSer B))⁻¹) N =
   Polynomial.aeval ((algebraMap (PS K) (FracPS K) (zSer B))⁻¹) D) :
  c^2*N.leadingCoeff=D.leadingCoeff:=by
 let ι:PS K →+* FracPS K:=algebraMap (PS K) (FracPS K)
 set z:=zSer B
 have hNrev : ι (v42 N N.natDegree z)=(ι z)^N.natDegree*Polynomial.aeval (ι z)⁻¹ N :=
  v53 N N.natDegree (le_refl _) z (v36 B)
 have hDrev : ι (v42 D D.natDegree z)=(ι z)^D.natDegree*Polynomial.aeval (ι z)⁻¹ D :=
  v53 D D.natDegree (le_refl _) z (v36 B)
 have hPS:subst γ z*z^D.natDegree*v42 N N.natDegree z =
   z^N.natDegree*v42 D D.natDegree z:=by
  apply IsFractionRing.injective (PS K) (FracPS K)
  change ι _=ι _
  simp only[map_mul,map_pow,hNrev,hDrev]
  calc
   ι (subst γ z)*ι z^D.natDegree*(ι z^N.natDegree*Polynomial.aeval (ι z)⁻¹ N)
    = ι z^N.natDegree*ι z^D.natDegree*(ι (subst γ z)*Polynomial.aeval (ι z)⁻¹ N):=by ring
   _=ι z^N.natDegree*ι z^D.natDegree*Polynomial.aeval (ι z)⁻¹ D:=by rw[hrel]
   _=ι z^N.natDegree*(ι z^D.natDegree*Polynomial.aeval (ι z)⁻¹ D):=by ring
 set γ1:PS K:=PowerSeries.mk fun n=>coeff (n+1) γ
 have hγ_fac : γ=X*γ1:=by
  ext n;cases n with
  | zero=>simp[czZ0,hγ0]
  | succ n=>rw[coeff_succ_X_mul];dsimp[γ1];rw[coeff_mk]
 have hγ1_0:constantCoeff γ1=c:=by
  rw[← czZ0];dsimp[γ1];rw[coeff_mk,zero_add];exact hγ1
 have hzγ:subst γ z=X^2*(γ1^2*subst γ (uSer B)):=by
  rw[v97 B hγ0,hγ_fac,mul_pow];ring
 have hzpow:∀ k:ℕ,z^k=X^(2*k)*(uSer B)^k:=by
  intro k;dsimp[z,zSer];rw[mul_pow,← pow_mul]
 have hLHS_fac:subst γ z*z^D.natDegree*v42 N N.natDegree z =
   X^(2*N.natDegree)*(γ1^2*subst γ (uSer B)*(uSer B)^D.natDegree*v42 N N.natDegree z):=by
  rw[hzγ,hzpow D.natDegree,hdeg,show 2*(D.natDegree+1)=2+2*D.natDegree by omega,pow_add];ring
 have hRHS_fac:z^N.natDegree*v42 D D.natDegree z =
   X^(2*N.natDegree)*((uSer B)^N.natDegree*v42 D D.natDegree z):=by
  rw[hzpow N.natDegree];ring
 have hc:=congrArg (coeff (2*N.natDegree)) hPS
 rw[hLHS_fac,hRHS_fac,PowerSeries.coeff_X_pow_mul',if_pos (le_refl _),PowerSeries.coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self,czZ0] at hc
 simp only[map_mul,map_pow,hγ1_0,v21 hγ0,v29,one_pow,mul_one,one_mul] at hc
 rw[v48 N _ (v38 B),v48 D _ (v38 B)] at hc
 exact hc
lemma v65 {K:Type} [Field K] (B:K) {p:ℕ} (hp:p≠0)
  {γ γ_hat:PS K} (hγ0:constantCoeff γ=0)
  (hhat0:constantCoeff γ_hat=0)
  (hsub : γ=subst (X^(p^2)) γ_hat)
  {N D:Pl K} (hD:D≠0) (hdeg:N.natDegree < p^2)
  (hrel:algebraMap (PS K) (FracPS K) (subst γ (zSer B))*Polynomial.aeval ((algebraMap (PS K) (FracPS K) (zSer B))⁻¹) N =
   Polynomial.aeval ((algebraMap (PS K) (FracPS K) (zSer B))⁻¹) D) :
  False:=by
 let ι:PS K →+* FracPS K:=algebraMap (PS K) (FracPS K)
 set z:=zSer B
 have hNrev : ι (v42 N N.natDegree z)=(ι z)^N.natDegree*Polynomial.aeval (ι z)⁻¹ N :=
  v53 N N.natDegree (le_refl _) z (v36 B)
 have hDrev : ι (v42 D D.natDegree z)=(ι z)^D.natDegree*Polynomial.aeval (ι z)⁻¹ D :=
  v53 D D.natDegree (le_refl _) z (v36 B)
 have hPS:subst γ z*z^D.natDegree*v42 N N.natDegree z =
   z^N.natDegree*v42 D D.natDegree z:=by
  apply IsFractionRing.injective (PS K) (FracPS K)
  change ι _=ι _
  simp only[map_mul,map_pow,hNrev,hDrev]
  calc
   ι (subst γ z)*ι z^D.natDegree*(ι z^N.natDegree*Polynomial.aeval (ι z)⁻¹ N)
    = ι z^N.natDegree*ι z^D.natDegree*(ι (subst γ z)*Polynomial.aeval (ι z)⁻¹ N):=by ring
   _=ι z^N.natDegree*ι z^D.natDegree*Polynomial.aeval (ι z)⁻¹ D:=by rw[hrel]
   _=ι z^N.natDegree*(ι z^D.natDegree*Polynomial.aeval (ι z)⁻¹ D):=by ring
 set h:PS K:=PowerSeries.mk fun n=>coeff (n+1) γ_hat
 have hhat_fac : γ_hat=X*h:=by
  ext n;cases n with
  | zero=>simp[czZ0,hhat0]
  | succ n=>rw[coeff_succ_X_mul];dsimp[h];rw[coeff_mk]
 have hXp2s:HasSubst (X^(p^2):PS K) :=
  hsZ0 (by rw[map_pow,constantCoeff_X,zero_pow (pow_ne_zero 2 hp)])
 have hγ_fac : γ=X^(p^2)*subst (X^(p^2)) h:=by
  rw[hsub,hhat_fac,← csZ0 hXp2s,map_mul,substAlgHom_X,csZ0 hXp2s]
 have hzγ:subst γ z=X^(2*p^2)*((subst (X^(p^2)) h)^2*subst γ (uSer B)):=by
  rw[v97 B hγ0,hγ_fac,mul_pow,← pow_mul,mul_comm (p^2) 2];ring
 have hLHS0:coeff (2*N.natDegree)
   (subst γ z*z^D.natDegree*v42 N N.natDegree z)=0:=by
  rw[hzγ,show X^(2*p^2)*((subst (X^(p^2)) h)^2*subst γ (uSer B))*z^D.natDegree*v42 N N.natDegree z=X^(2*p^2)*((subst (X^(p^2)) h)^2*subst γ (uSer B)*z^D.natDegree*v42 N N.natDegree z) by ring,PowerSeries.coeff_X_pow_mul',if_neg (by omega)]
 have hRHS_lc:coeff (2*N.natDegree) (z^N.natDegree*v42 D D.natDegree z) =
   D.leadingCoeff:=by
  have hzpow:z^N.natDegree*v42 D D.natDegree z =
    X^(2*N.natDegree)*((uSer B)^N.natDegree*v42 D D.natDegree z):=by
   dsimp[z,zSer];rw[mul_pow,← pow_mul];ring
  rw[hzpow,PowerSeries.coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self,czZ0,map_mul,map_pow,v29,one_pow,one_mul,v48 D D.natDegree (v38 B)]
  rfl
 have hc:=congrArg (coeff (2*N.natDegree)) hPS
 rw[hLHS0,hRHS_lc] at hc
 exact Polynomial.leadingCoeff_ne_zero.mpr hD hc.symm
lemma v51 {K:Type} [Field K] (B:K) {g h:PS K}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0)
  (hwg:subst g (wSer B)≠0) (hwh:subst h (wSer B)≠0)
  (hxeq:algebraMap (PS K) (FracPS K) g /
    algebraMap (PS K) (FracPS K) (subst g (wSer B)) ≠
   algebraMap (PS K) (FracPS K) h /
    algebraMap (PS K) (FracPS K) (subst h (wSer B))) :
  fadd B g h≠0:=by
 intro hf0
 have hnu0:v56 B g h=0:=by
  have hc0:=(v82 B hg hh).2.2
  rw[hf0,neg_zero,mul_zero,mul_zero] at hc0;exact hc0.symm
 have hwg_eq:subst g (wSer B)=v34 B g h*g:=by
  dsimp[v56] at hnu0;linear_combination hnu0
 have hwh_eq:subst h (wSer B)=v34 B g h*h:=by
  have h1:=v30 B hg hh
  linear_combination -h1+hwg_eq
 have hcross:g*subst h (wSer B)=h*subst g (wSer B):=by
  rw[hwg_eq,hwh_eq];ring
 let ι:PS K →+* FracPS K:=algebraMap (PS K) (FracPS K)
 have hiwg : ι (subst g (wSer B))≠0 :=
  fun h0=>hwg (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 have hiwh : ι (subst h (wSer B))≠0 :=
  fun h0=>hwh (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 apply hxeq
 have h1:=congrArg ι hcross;simp only[map_mul] at h1
 change ι g / ι (subst g (wSer B))=ι h / ι (subst h (wSer B))
 rw[div_eq_div_iff hiwg hiwh];exact h1
lemma v136 {K:Type} [Field K] (B:K) {g h:PS K}
  (hg:constantCoeff g=0) (hh:constantCoeff h=0)
  (hwg:subst g (wSer B)≠0) (hwh:subst h (wSer B)≠0)
  (hxeq:algebraMap (PS K) (FracPS K) g /
    algebraMap (PS K) (FracPS K) (subst g (wSer B)) ≠
   algebraMap (PS K) (FracPS K) h /
    algebraMap (PS K) (FracPS K) (subst h (wSer B))) :
  let ι:PS K →+* FracPS K:=algebraMap (PS K) (FracPS K)
  let f:=fadd B g h
  let xg:=ι g / ι (subst g (wSer B))
  let yg:=(ι (subst g (wSer B)))⁻¹
  let xh:=ι h / ι (subst h (wSer B))
  let yh:=(ι (subst h (wSer B)))⁻¹
  ι f / ι (subst f (wSer B))=((yh - yg) / (xh - xg))^2 - 4 - xg - xh:=by
 intro ι f xg yg xh yh
 have hfne:f≠0:=v51 B hg hh hwg hwh hxeq
 have hwf:subst f (wSer B)≠0:=v47 B (v7 B hg hh) hfne
 set lam:=v34 B g h
 set nu:=v56 B g h
 set wg:=subst g (wSer B)
 set wh:=subst h (wSer B)
 set wf:=subst f (wSer B)
 set s:=-f
 set ws:=-wf
 have hwg_l:wg=lam*g+nu:=by dsimp[nu,v56];ring
 have hwh_l:wh=lam*h+nu:=by
  have h1:=v30 B hg hh;linear_combination -h1+hwg_l
 have hws_l:ws=lam*s+nu:=by
  have h1:=v153 B hg hh;dsimp[ws,wf,s,f,lam,nu];linear_combination -h1
 have ⟨hc2,hc1,hc0⟩:=v82 B hg hh
 have hprod_w:v9 B g h*(wg*wh*ws)=nu^3:=by
  rw[hwg_l,hwh_l,hws_l]
  dsimp[v9] at hc2 hc1 hc0 ⊢
  linear_combination lam^3*hc0+lam^2*nu*hc1+lam*nu^2*hc2
 have hsum_w:v9 B g h*(g*wh*ws+h*wg*ws+s*wg*wh)=lam^2*nu - 4*nu^3:=by
  rw[hwg_l,hwh_l,hws_l]
  dsimp[v9] at hc2 hc1 hc0 ⊢
  linear_combination 3*lam^2*hc0+2*lam*nu*hc1+nu^2*hc2
 have hden_ne : ι (v9 B g h)≠0:=fun h0 =>
  (v6 B g h).ne_zero (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 have hiwg : ι wg≠0:=fun h0=>hwg (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 have hiwh : ι wh≠0:=fun h0=>hwh (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 have hiwf : ι wf≠0:=fun h0=>hwf (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 have hiws : ι ws≠0:=by dsimp[ws];rw[map_neg];exact neg_ne_zero.mpr hiwf
 have hnu_ne : ι nu≠0:=by
  intro h0
  have h1:=congrArg ι hprod_w
  simp only[map_mul,map_pow,h0,zero_pow three_ne_zero] at h1
  exact mul_ne_zero hden_ne (mul_ne_zero (mul_ne_zero hiwg hiwh) hiws) h1
 have hslope : -ι lam / ι nu=(yh - yg) / (xh - xg):=by
  have h1 : ι lam*xg+ι nu*yg=1:=by
   have hg1:=congrArg ι hwg_l;simp only[map_add,map_mul] at hg1
   change ι lam*(ι g / ι wg)+ι nu*(ι wg)⁻¹=1
   field_simp[hiwg];linear_combination -hg1
  have h2 : ι lam*xh+ι nu*yh=1:=by
   have hh1:=congrArg ι hwh_l;simp only[map_add,map_mul] at hh1
   change ι lam*(ι h / ι wh)+ι nu*(ι wh)⁻¹=1
   field_simp[hiwh];linear_combination -hh1
  have hxsub:xh - xg≠0:=sub_ne_zero.mpr hxeq.symm
  rw[div_eq_div_iff hnu_ne hxsub]
  linear_combination h1 - h2
 rw[← hslope]
 have h1:=congrArg ι hprod_w
 have h2:=congrArg ι hsum_w
 simp only[map_mul,map_add,map_sub,map_pow,map_ofNat] at h1 h2
 have hxs : ι f / ι wf=ι s / ι ws:=by dsimp[s,ws];rw[map_neg,map_neg,neg_div_neg_eq]
 change ι f / ι wf=(-ι lam / ι nu)^2 - 4 - ι g / ι wg - ι h / ι wh
 rw[hxs]
 field_simp[hiwg,hiwh,hiws,hnu_ne]
 apply mul_left_cancel₀ hden_ne
 linear_combination ι nu^2*h2+(4*ι nu^2 - ι lam^2)*h1
lemma v100 {K:Type} [Field K] (B:K) {g:PS K}
  (hg:constantCoeff g=0) (hwg:subst g (wSer B)≠0) :
  let ι:PS K →+* FracPS K:=algebraMap (PS K) (FracPS K)
  let xg:=ι g / ι (subst g (wSer B))
  let yg:=(ι (subst g (wSer B)))⁻¹
  yg^2=xg^3+4*xg^2+algebraMap K (FracPS K) B*xg:=by
 intro ι xg yg
 have hgs:HasSubst g:=hsZ0 hg
 have hw:=congrArg (substAlgHom hgs) (v116 B)
 simp only[map_add,map_mul,map_pow,map_ofNat,substAlgHom_X,csZ0 hgs] at hw
 have hC:subst g (C B)=C B:=by
  rw[← csZ0 hgs];exact (substAlgHom hgs).commutes B
 rw[hC] at hw
 have hiwg : ι (subst g (wSer B))≠0 :=
  fun h0=>hwg (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 have hL:=congrArg ι hw
 simp only[map_add,map_mul,map_pow,map_ofNat] at hL
 have hCB : ι (C B)=algebraMap K (FracPS K) B:=rfl
 rw[hCB] at hL
 dsimp[xg,yg];field_simp[hiwg];linear_combination hL
lemma v119 {K:Type} [Field K] (B:K) {g:PS K}
  (hg:constantCoeff g=0) (hwg:subst g (wSer B)≠0)
  (hxeq:algebraMap (PS K) (FracPS K) g /
    algebraMap (PS K) (FracPS K) (subst g (wSer B)) ≠
   (algebraMap (PS K) (FracPS K) (zSer B))⁻¹) :
  let ι:PS K →+* FracPS K:=algebraMap (PS K) (FracPS K)
  let gp:=fadd B g X
  let gm:=fadd B g (-X)
  let xg:=ι g / ι (subst g (wSer B))
  let xp:=ι gp / ι (subst gp (wSer B))
  let xm:=ι gm / ι (subst gm (wSer B))
  let x:=(ι (zSer B))⁻¹
  (gp≠0∧gm≠0) ∧
  xp+xm=2*((xg+x)*(xg*x+algebraMap K (FracPS K) B)+8*xg*x) / (xg - x)^2 ∧
  xp*xm=((xg*x - algebraMap K (FracPS K) B) / (xg - x))^2:=by
 intro ι gp gm xg xp xm x
 have hX0:constantCoeff (X:PS K)=0:=by simp
 have hmX0:constantCoeff (-X:PS K)=0:=by simp
 have hwX_eq:subst (X:PS K) (wSer B)=wSer B:=by
  ext n;rw[v5 _ hX0 (le_refl _),sum_eq_single n]
  ·rw[coeff_X_pow,if_pos rfl,mul_one]
  ·intro b _ hbn;rw[coeff_X_pow,if_neg hbn.symm,mul_zero]
  ·intro hn;exfalso;exact hn (mem_range.mpr (by omega))
 have hwmX_eq:subst (-X:PS K) (wSer B)=-wSer B:=v130 B
 have hwX_ne:subst (X:PS K) (wSer B)≠0:=by rw[hwX_eq];exact v94 B
 have hwmX_ne:subst (-X:PS K) (wSer B)≠0:=by
  rw[hwmX_eq];exact neg_ne_zero.mpr (v94 B)
 have hxX : ι X / ι (subst X (wSer B))=x:=by
  rw[hwX_eq]
  have hwz:wSer B=X*zSer B:=by dsimp[zSer];rw[v25];ring
  have hiX : ι (X:PS K)≠0:=fun h0=>by
   have:(X:PS K)=0:=IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero])
   have hc:=congrArg (coeff 1) this;simp at hc
  have hiz : ι (zSer B)≠0:=fun h0=>v36 B (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
  rw[hwz,map_mul];dsimp[x];field_simp[hiX,hiz]
 have hxmX : ι (-X) / ι (subst (-X) (wSer B))=x:=by
  rw[hwmX_eq,map_neg,map_neg,neg_div_neg_eq,← hwX_eq];exact hxX
 have hgp_ne:gp≠0:=v51 B hg hX0 hwg hwX_ne (by rwa [hxX])
 have hgm_ne:gm≠0:=v51 B hg hmX0 hwg hwmX_ne (by rwa [hxmX])
 have hxp:=v136 B hg hX0 hwg hwX_ne (by rwa [hxX])
 have hxm:=v136 B hg hmX0 hwg hwmX_ne (by rwa [hxmX])
 dsimp only at hxp hxm
 rw[hxX,hwX_eq] at hxp
 rw[hxmX,hwmX_eq,map_neg,inv_neg] at hxm
 set yg:FracPS K:=(ι (subst g (wSer B)))⁻¹
 set y:FracPS K:=(ι (wSer B))⁻¹
 have hy2:y^2=x^3+4*x^2+algebraMap K (FracPS K) B*x:=by
  have h:=v100 B hX0 hwX_ne;dsimp only at h;rwa [hxX,hwX_eq] at h
 have hyg2:yg^2=xg^3+4*xg^2+algebraMap K (FracPS K) B*xg:=v100 B hg hwg
 have hdx:x - xg≠0:=sub_ne_zero.mpr hxeq.symm
 have hdx':xg - x≠0:=sub_ne_zero.mpr hxeq
 have hxp':xp=((y - yg) / (x - xg))^2 - 4 - xg - x:=hxp
 have hxm':xm=((-y - yg) / (x - xg))^2 - 4 - xg - x:=hxm
 refine ⟨⟨hgp_ne,hgm_ne⟩,?_,?_⟩
 ·rw[hxp',hxm']
  have halg:(((y - yg) / (x - xg))^2 - 4 - xg - x)+(((-y - yg) / (x - xg))^2 - 4 - xg - x) =
    2*(y^2+yg^2) / (x - xg)^2 - 2*(4+xg+x):=by field_simp[hdx];ring
  rw[halg,hy2,hyg2];field_simp[hdx,hdx'];ring
 ·rw[hxp',hxm']
  have halg:(((y - yg) / (x - xg))^2 - 4 - xg - x)*(((-y - yg) / (x - xg))^2 - 4 - xg - x) =
    (y^2 - yg^2)^2 / (x - xg)^4 - 2*(4+xg+x)*(y^2+yg^2) / (x - xg)^2+(4+xg+x)^2:=by field_simp[hdx];ring
  rw[halg,hy2,hyg2];field_simp[hdx,hdx'];ring
lemma v72 {K:Type} [Field K] {B:K} (h2:(2:K)≠0) (hB:B≠0) (hB4 : 4 - B≠0)
  {N D:Pl K} (hcop:IsCoprime N D)
  (hpar:(Polynomial.X^2 - Polynomial.C B)∣(N+Polynomial.X*D) ∨
   (Polynomial.X^2 - Polynomial.C B)∣(N^2+4*N*D+Polynomial.C B*D^2)) :
  IsCoprime (N - Polynomial.X*D) (Polynomial.X^2 - Polynomial.C B):=by
 set M:Pl K:=Polynomial.X^2 - Polynomial.C B
 rcases hpar with ⟨q,hq⟩ | ⟨q,hq⟩
 ·have hXM:IsCoprime (Polynomial.X:Pl K) M :=
   ⟨Polynomial.C B⁻¹*Polynomial.X,-Polynomial.C B⁻¹,by
    dsimp[M];rw[show Polynomial.C B⁻¹*Polynomial.X*Polynomial.X+-Polynomial.C B⁻¹*(Polynomial.X^2 - Polynomial.C B)=Polynomial.C (B⁻¹*B) by rw[map_mul];ring,inv_mul_cancel₀ hB,map_one]⟩
  have hDM:IsCoprime D M:=by
   rcases hcop with ⟨u,v,huv⟩
   refine ⟨v - u*Polynomial.X,u*q,?_⟩
   linear_combination huv - u*hq
  have h2M:IsCoprime (2:Pl K) M :=
   ⟨Polynomial.C (2:K)⁻¹,0,by
    rw[zero_mul,add_zero,show (2:Pl K)=Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,← map_mul,inv_mul_cancel₀ h2,map_one]⟩
  have hprod:IsCoprime (2*Polynomial.X*D) M:=(h2M.mul_left hXM).mul_left hDM
  rcases hprod with ⟨a,b,hab⟩
  refine ⟨-a,b+a*q,?_⟩
  linear_combination hab - a*hq
 ·have hDM:IsCoprime D M:=by
   rcases hcop.pow_left (m:=2) with ⟨u,v,huv⟩
   refine ⟨v - u*(4*N+Polynomial.C B*D),u*q,?_⟩
   linear_combination huv - u*hq
  have hlinM:IsCoprime (4*Polynomial.X+2*Polynomial.C B) M:=by
   have h4B : 4*B*(4 - B)≠0:=mul_ne_zero (mul_ne_zero (by
    intro h0;exact h2 (by
     have:(2:K)*2=0:=by linear_combination h0
     exact (mul_eq_zero.mp this).elim id id)) hB) hB4
   refine ⟨Polynomial.C (4*B*(4 - B))⁻¹*(4*Polynomial.X - 2*Polynomial.C B),-Polynomial.C (4*B*(4 - B))⁻¹*16,?_⟩
   dsimp[M]
   have hid:Polynomial.C (4*B*(4 - B))⁻¹*(4*Polynomial.X - 2*Polynomial.C B)*(4*Polynomial.X+2*Polynomial.C B)+-Polynomial.C (4*B*(4 - B))⁻¹*16*(Polynomial.X^2 - Polynomial.C B) =
     Polynomial.C ((4*B*(4 - B))⁻¹*(4*B*(4 - B))):=by
    simp only[map_mul,map_sub,map_ofNat];ring
   rw[hid,inv_mul_cancel₀ h4B,map_one]
  have hprod:IsCoprime ((4*Polynomial.X+2*Polynomial.C B)*D^2) M :=
   hlinM.mul_left (hDM.pow_left (m:=2))
  set S:=N - Polynomial.X*D
  have hS_id:S*(S+2*Polynomial.X*D+4*D)+(4*Polynomial.X+2*Polynomial.C B)*D^2=M*(q - D^2):=by
   dsimp[S,M];linear_combination hq
  rcases hprod with ⟨a,b,hab⟩
  refine ⟨-a*(S+2*Polynomial.X*D+4*D),b+a*(q - D^2),?_⟩
  linear_combination hab - a*hS_id
lemma v150 {K:Type} [Field K] (B:K) {N D:Pl K}
  (hcop:IsCoprime N D) (hBM:IsCoprime (N - Polynomial.X*D) (Polynomial.X^2 - Polynomial.C B)) :
  IsCoprime (Polynomial.X*N - Polynomial.C B*D) (N - Polynomial.X*D):=by
 rcases hcop with ⟨u,v,huv⟩
 rcases hBM with ⟨s,t,hst⟩
 refine ⟨t*(u*Polynomial.X+v),s - t*(u*Polynomial.C B+v*Polynomial.X),?_⟩
 linear_combination hst+t*(Polynomial.X^2 - Polynomial.C B)*huv
lemma v78 {K:Type} [Field K] (B:K) :
  ¬ IsUnit (Polynomial.X^2 - Polynomial.C B):=by
 intro hu
 have hdeg:=Polynomial.natDegree_eq_zero_of_isUnit hu
 have h2:(Polynomial.X^2 - Polynomial.C B).natDegree=2:=by
  rw[Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  ·simp
  ·simp
 omega
set_option maxHeartbeats 800000 in
theorem v62 {K:Type} [Field K] {p m a k:ℕ} [Fact p.Prime] [CharP K p]
  (hm : 2*m+1=p) (hp13 : 13 < p) (ha1 : 1≤ a) (ham:a≤ m) (hakp:a^2+5=k*p)
  (fZ:ZMod p →+* K) {s r:K} (hs:s^2=5) (hr:r^2=-5) (har:(a:K)+r=0) :
  ((Polynomial.X^2+4*Polynomial.X+Polynomial.C (2 - s))^m).coeff m≠0:=by
 intro hH0
 have hp:p.Prime:=Fact.out
 have hp5 : 5 < p:=by omega
 have hchar_ne:∀ n:ℕ,1≤ n→ n < p→ (n:K)≠0:=by
  intro n hn1 hnp h0
  have hd:=(CharP.cast_eq_zero_iff K p n).mp h0
  have:=Nat.le_of_dvd (by omega) hd;omega
 have h2K:(2:K)≠0:=by simpa using hchar_ne 2 (by omega) (by omega)
 have h3K:(3:K)≠0:=by simpa using hchar_ne 3 (by omega) (by omega)
 have h5K_ne:(5:K)≠0:=by simpa using hchar_ne 5 (by omega) (by omega)
 let φK:Q4 ℤ →+* K:=Q4.evalRing (Int.castRingHom K) s r hs hr
 have h5K:IsUnit (φK 5):=isUnit_iff_ne_zero.mpr (by rw[map_ofNat];exact h5K_ne)
 let φI:Q4 ℤ →+* Q4 (IntLoc p):=Q4.map (Int.castRingHom (IntLoc p))
 have h5I:IsUnit (φI 5):=v61 hp5
 let φQ:Q4 ℤ →+* Q4 ℚ:=Q4.map (Int.castRingHom ℚ)
 have h5Q:IsUnit (φQ 5):=v75
 let emb:Q4 (IntLoc p) →+* Q4 ℚ:=Q4.map (IntLoc p).subtype
 have hemb_comp:emb.comp φI=φQ:=by ext x;apply Q4.ext'<;>simp[emb,φI,φQ,Q4.map]
 let redK:Q4 (IntLoc p) →+* K:=Q4.evalRing (fZ.comp (v92 p)) s r hs hr
 have hredK_comp:redK.comp φI=φK:=by
  ext x;simp only[RingHom.comp_apply,redK,φI,φK,Q4.evalRing,Q4.map]
  simp[map_intCast]
 set B:K:=φK Q4.BEl
 have hBK:B=2 - s:=by dsimp[B,φK,Q4.evalRing,Q4.BEl];simp;ring
 have hB_ne:B≠0:=by
  intro h0;have:(2 - s)*(2+s)=-1:=by linear_combination -hs
  rw[← hBK,h0,zero_mul] at this;exact zero_ne_one (by linear_combination -this)
 have hB4_ne : 4 - B≠0:=by
  intro h0;have:(2 - s)*(2+s)=-1:=by linear_combination -hs
  have h4 : 4 - B=2+s:=by rw[hBK];ring
  rw[← h4,h0,mul_zero] at this;exact zero_ne_one (by linear_combination -this)
 have hs_ne:s≠0:=fun h0=>h5K_ne (by rw[← hs,h0,zero_pow two_ne_zero])
 have hr_ne:r≠0:=fun h0=>h5K_ne (by rw[h0,zero_pow two_ne_zero] at hr;linear_combination hr)
 have hγ_succ:∀ n:ℕ,γSer φK h5K (n+1)=fadd B (γSer φK h5K n) X:=by
  intro n
  have hI : γSer φI h5I (n+1)=fadd (φI Q4.BEl) (γSer φI h5I n) X:=by
   apply map_injective emb v11
   rw[v54 φI emb h5I (hemb_comp.symm ▸ h5Q),v55 emb _ (v2 φI h5I n),v54 φI emb h5I (hemb_comp.symm ▸ h5Q),map_X,v39 hemb_comp _ _,v39 hemb_comp _ _,show emb (φI Q4.BEl)=φQ Q4.BEl by rw[← hemb_comp];rfl]
   exact v135 φQ h5Q n
  have hK:=congrArg (PowerSeries.map redK) hI
  rw[v54 φI redK h5I (hredK_comp.symm ▸ h5K),v55 redK _ (v2 φI h5I n),v54 φI redK h5I (hredK_comp.symm ▸ h5K),map_X,v39 hredK_comp _ _,v39 hredK_comp _ _,show redK (φI Q4.BEl)=B by dsimp[B];rw[← hredK_comp];rfl] at hK
  exact hK
 have hγ_pred:∀ n:ℕ,γSer φK h5K n=fadd B (γSer φK h5K (n+1)) (-X):=by
  intro n
  have hI : γSer φI h5I n=fadd (φI Q4.BEl) (γSer φI h5I (n+1)) (-X):=by
   apply map_injective emb v11
   rw[v54 φI emb h5I (hemb_comp.symm ▸ h5Q),v55 emb _ (v2 φI h5I (n+1)),v54 φI emb h5I (hemb_comp.symm ▸ h5Q),map_neg,map_X,v39 hemb_comp _ _,v39 hemb_comp _ _,show emb (φI Q4.BEl)=φQ Q4.BEl by rw[← hemb_comp];rfl]
   exact v138 φQ h5Q n
  have hK:=congrArg (PowerSeries.map redK) hI
  rw[v54 φI redK h5I (hredK_comp.symm ▸ h5K),v55 redK _ (v2 φI h5I (n+1)),v54 φI redK h5I (hredK_comp.symm ▸ h5K),map_neg,map_X,v39 hredK_comp _ _,v39 hredK_comp _ _,show redK (φI Q4.BEl)=B by dsimp[B];rw[← hredK_comp];rfl] at hK
  exact hK
 have hγ_c1:∀ n:ℕ,coeff 1 (γSer φK h5K n)=(n:K)+r:=by
  intro n
  have hQ:coeff 1 (γSer φQ h5Q n)=φQ Q4.rEl+(n:Q4 ℚ):=by
   have hc:=congrArg (coeff 1) (v58 φQ h5Q n)
   rw[v5 _ (v2 φQ h5Q n) (le_refl _),sum_range_succ',sum_range_succ',sum_range_zero,zero_add] at hc
   have hL0:coeff 0 (LSer (φQ Q4.BEl))=0:=by
    rw[czZ0,v10]
   have hL1:coeff 1 (LSer (φQ Q4.BEl))=1:=by
    dsimp[LSer];rw[coeff_mk,if_neg one_ne_zero,Nat.sub_self,czZ0,v16];simp
   rw[hL0,zero_mul,add_zero,hL1,pow_one,one_mul,coeff_C_mul,hL1,mul_one] at hc
   exact hc
  have hI:coeff 1 (γSer φI h5I n)=φI Q4.rEl+(n:Q4 (IntLoc p)):=by
   apply v11
   rw[← coeff_map,v54 φI emb h5I (hemb_comp.symm ▸ h5Q),v39 hemb_comp _ _,map_add,map_natCast,show emb (φI Q4.rEl)=φQ Q4.rEl by rw[← hemb_comp];rfl]
   exact hQ
  have hK:=congrArg redK hI
  rw[← coeff_map,v54 φI redK h5I (hredK_comp.symm ▸ h5K),v39 hredK_comp _ _,map_add,map_natCast,show redK (φI Q4.rEl)=(redK.comp φI) Q4.rEl from rfl,hredK_comp] at hK
  have hr_ev : φK Q4.rEl=r:=by dsimp[φK,Q4.evalRing,Q4.rEl];simp
  rw[hr_ev,add_comm] at hK;exact hK
 have hwα_K:subst (αSer φK h5K) (wSer B)=v85 φK h5K:=by
  have hI:subst (αSer φI h5I) (wSer (φI Q4.BEl))=v85 φI h5I:=by
   apply map_injective emb v11
   rw[map_subst' emb (v8 φI h5I),v129 φI emb h5I (hemb_comp.symm ▸ h5Q),v123,v151 φI emb h5I (hemb_comp.symm ▸ h5Q),show emb (φI Q4.BEl)=φQ Q4.BEl by rw[← hemb_comp];rfl]
   have hα_c : αSer (emb.comp φI) (hemb_comp.symm ▸ h5Q)=αSer φQ h5Q:=by
    have:=congrArg (fun f=>f) hemb_comp;cases hemb_comp;rfl
   have hW_c:v85 (emb.comp φI) (hemb_comp.symm ▸ h5Q)=v85 φQ h5Q:=by
    cases hemb_comp;rfl
   rw[hα_c,hW_c];exact v109 φQ h5Q
  have hK:=congrArg (PowerSeries.map redK) hI
  rw[map_subst' redK (v8 φI h5I),v129 φI redK h5I (hredK_comp.symm ▸ h5K),v123,v151 φI redK h5I (hredK_comp.symm ▸ h5K),show redK (φI Q4.BEl)=B by dsimp[B];rw[← hredK_comp];rfl] at hK
  have hα_c : αSer (redK.comp φI) (hredK_comp.symm ▸ h5K)=αSer φK h5K:=by
   have:∀ {φ₁ φ₂:Q4 ℤ →+* K} (h : φ₁=φ₂) (u1:IsUnit (φ₁ 5)) (u2:IsUnit (φ₂ 5)),αSer φ₁ u1=αSer φ₂ u2:=by rintro _ _ rfl _ _;rfl
   exact this hredK_comp _ _
  have hW_c:v85 (redK.comp φI) (hredK_comp.symm ▸ h5K)=v85 φK h5K:=by
   have:∀ {φ₁ φ₂:Q4 ℤ →+* K} (h : φ₁=φ₂) (u1:IsUnit (φ₁ 5)) (u2:IsUnit (φ₂ 5)),v85 φ₁ u1=v85 φ₂ u2:=by rintro _ _ rfl _ _;rfl
   exact this hredK_comp _ _
  rw[hα_c,hW_c] at hK;exact hK
 let ι:PS K →+* FracPS K:=algebraMap (PS K) (FracPS K)
 set z:=zSer B
 set x:FracPS K:=(ι z)⁻¹
 set M:Pl K:=Polynomial.X^2 - Polynomial.C B
 have hiz_ne : ι z≠0:=fun h0=>v36 B (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
 have hzx : ι z*x=1:=mul_inv_cancel₀ hiz_ne
 let Good (n:ℕ) (N D:Pl K):Prop :=
  IsCoprime N D ∧
  (Even n→ M∣N+Polynomial.X*D) ∧
  (Odd n→ M∣N^2+4*N*D+Polynomial.C B*D^2) ∧
  ι (subst (γSer φK h5K n) z)*Polynomial.aeval x N=Polynomial.aeval x D ∧
  N≠0∧D≠0∧N.natDegree=n^2+5∧(n < a→ D.natDegree=n^2+4)
 set N0:=v4 φK N0_L
 set D0:=v4 φK D0_L
 have hγ0_eq : γSer φK h5K 0=αSer φK h5K:=by
  dsimp[γSer,fmul];exact v67 B (v8 φK h5K)
 have hα_ne : αSer φK h5K≠0:=by
  intro h0;have hc:=hγ_c1 0;rw[hγ0_eq,h0,map_zero,Nat.cast_zero,zero_add] at hc
  exact hr_ne hc.symm
 have hGood0:Good 0 N0 D0:=by
  set P0:=v4 φK v33
  set Q0:=v4 φK v12
  have hN0_def:N0=-Polynomial.X*P0^2:=by
   dsimp[N0,P0,N0_L];simp only[v96,v40,v122];ring
  have hD0_def:D0=Q0^2:=by
   dsimp[D0,Q0,D0_L];simp only[v40];ring
  have hP0_deg:P0.natDegree=2∧P0.leadingCoeff=1:=by
   have hP0_eq:P0=Polynomial.X^2+Polynomial.C (5 - s)*Polynomial.X+Polynomial.C (5 - 2*s):=by
    dsimp[P0,v33,v4,φK,Q4.evalRing];simp;ring
   rw[hP0_eq]
   have h1:(Polynomial.X^2+Polynomial.C (5 - s)*Polynomial.X+Polynomial.C (5 - 2*s)).natDegree=2:=by
    compute_degree!
   refine ⟨h1,?_⟩
   rw[Polynomial.leadingCoeff,h1]
   simp[Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_C_mul_X]
  have hQ0_deg:Q0.natDegree=2∧Q0.leadingCoeff=s:=by
   have hQ0_eq:Q0=Polynomial.C s*Polynomial.X^2+Polynomial.C (-5+s)*Polynomial.X+Polynomial.C (-2+s):=by
    dsimp[Q0,v12,v4,φK,Q4.evalRing];simp;ring
   rw[hQ0_eq]
   have h1:(Polynomial.C s*Polynomial.X^2+Polynomial.C (-5+s)*Polynomial.X+Polynomial.C (-2+s)).natDegree=2:=by compute_degree!
   refine ⟨h1,?_⟩
   rw[Polynomial.leadingCoeff,h1]
   simp[Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]
  have hP0_ne:P0≠0:=by intro h;rw[h,Polynomial.leadingCoeff_zero] at hP0_deg;exact one_ne_zero hP0_deg.2.symm
  have hQ0_ne:Q0≠0:=by intro h;rw[h,Polynomial.leadingCoeff_zero] at hQ0_deg;exact hs_ne hQ0_deg.2.symm
  have hN0_ne:N0≠0:=by rw[hN0_def];exact mul_ne_zero (neg_ne_zero.mpr Polynomial.X_ne_zero) (pow_ne_zero 2 hP0_ne)
  have hD0_ne:D0≠0:=by rw[hD0_def];exact pow_ne_zero 2 hQ0_ne
  have hN0_deg:N0.natDegree=5:=by
   rw[hN0_def,Polynomial.natDegree_mul (neg_ne_zero.mpr Polynomial.X_ne_zero) (pow_ne_zero 2 hP0_ne),Polynomial.natDegree_neg,Polynomial.natDegree_X,Polynomial.natDegree_pow,hP0_deg.1]
  have hD0_deg:D0.natDegree=4:=by
   rw[hD0_def,Polynomial.natDegree_pow,hQ0_deg.1]
  have hcop_PQ:IsCoprime P0 Q0:=by
   have h3:=v169 φK
   have h16:(16:K)≠0:=by
    have:(16:K)=2^4:=by norm_num
    rw[this];exact pow_ne_zero 4 h2K
   refine ⟨Polynomial.C (16:K)⁻¹*v4 φK v171,Polynomial.C (16:K)⁻¹*v4 φK v177,?_⟩
   have h4:Polynomial.C (16:K)⁻¹*(v4 φK v171*P0+v4 φK v177*Q0)=1:=by
    rw[h3,show (16:Pl K)=Polynomial.C 16 from (map_ofNat Polynomial.C 16).symm,← map_mul,inv_mul_cancel₀ h16,map_one]
   linear_combination h4
  have hcop_XQ:IsCoprime (Polynomial.X:Pl K) Q0:=by
   have hQ0_eq:Q0=Polynomial.X*(Polynomial.C s*Polynomial.X+Polynomial.C (-5+s))+Polynomial.C (-2+s):=by
    dsimp[Q0,v12,v4,φK,Q4.evalRing];simp;ring
   have hc0_ne:(-2+s:K)≠0:=by
    intro h0;have:(-2+s)*(-2 - s)=-1:=by linear_combination -hs
    rw[h0,zero_mul] at this;exact zero_ne_one (by linear_combination -this)
   refine ⟨-Polynomial.C (-2+s)⁻¹*(Polynomial.C s*Polynomial.X+Polynomial.C (-5+s)),Polynomial.C (-2+s)⁻¹,?_⟩
   have h1 : -Polynomial.C (-2+s)⁻¹*(Polynomial.C s*Polynomial.X+Polynomial.C (-5+s))*Polynomial.X+Polynomial.C (-2+s)⁻¹*Q0=Polynomial.C ((-2+s)⁻¹*(-2+s)):=by
    rw[hQ0_eq,map_mul];ring
   rw[h1,inv_mul_cancel₀ hc0_ne,map_one]
  have hcop0:IsCoprime N0 D0:=by
   rw[hN0_def,hD0_def]
   exact ((hcop_XQ.neg_left).mul_left (hcop_PQ.pow_left (m:=2))).pow_right (n:=2)
  have hrel0 : ι (subst (γSer φK h5K 0) z)*Polynomial.aeval x N0=Polynomial.aeval x D0:=by
   rw[hγ0_eq]
   have hαW_rel : αSer φK h5K*z*(v14 φK v12 2 z)^2 =
     -v85 φK h5K*(v14 φK v33 2 z)^2:=by
    apply mul_right_cancel₀ (v45 φK h5K).ne_zero
    have h1:=v74 φK h5K
    have h2:=v50 φK h5K
    have hz_eq:z=X^2*uSer B:=rfl
    have hB_eq : φK Q4.BEl=B:=rfl
    have hz_def:zSer B=z:=rfl
    rw[hB_eq,hz_def] at h1 h2
    calc
     αSer φK h5K*z*(v14 φK v12 2 z)^2*αDen φK
      = (αSer φK h5K*αDen φK)*z*(v14 φK v12 2 z)^2:=by ring
     _=(-X*C (φK 5)*(v14 φK v33 2 z)^2*v14 φK v12 2 z)*(X^2*uSer B)*(v14 φK v12 2 z)^2:=by
       rw[h1,hz_eq]
     _=-(X^3*uSer B*C (φK 5)*(v14 φK v12 2 z)^3)*(v14 φK v33 2 z)^2:=by ring
     _=-(v85 φK h5K*αDen φK)*(v14 φK v33 2 z)^2:=by rw[h2]
     _=-v85 φK h5K*(v14 φK v33 2 z)^2*αDen φK:=by ring
   rw[← hwα_K,v17 B (v8 φK h5K)] at hαW_rel
   have hcancel:z*(v14 φK v12 2 z)^2 =
     -subst (αSer φK h5K) z*(v14 φK v33 2 z)^2:=by
    apply mul_left_cancel₀ hα_ne;linear_combination hαW_rel
   have hL:=congrArg ι hcancel
   have hPu : ι (v14 φK v33 2 z)=(ι z)^2*Polynomial.aeval x P0 :=
    v20 φK v33 2 (by decide) z (v36 B)
   have hQu : ι (v14 φK v12 2 z)=(ι z)^2*Polynomial.aeval x Q0 :=
    v20 φK v12 2 (by decide) z (v36 B)
   simp only[map_mul,map_neg,map_pow,hPu,hQu] at hL
   rw[hN0_def,hD0_def]
   simp only[map_mul,map_neg,map_pow,Polynomial.aeval_X]
   apply mul_left_cancel₀ (pow_ne_zero 5 hiz_ne)
   have hzx5 : ι z^5*x=ι z^4:=by
    calc
     ι z^5*x=ι z^4*(ι z*x):=by ring
     _=ι z^4:=by rw[hzx,mul_one]
   calc
    ι z^5*(ι (subst (αSer φK h5K) z)*(-x*Polynomial.aeval x P0^2))
     = -(ι z^5*x)*(ι (subst (αSer φK h5K) z)*Polynomial.aeval x P0^2):=by ring
    _=-ι (subst (αSer φK h5K) z)*(ι z^2*Polynomial.aeval x P0)^2:=by rw[hzx5];ring
    _=ι z*(ι z^2*Polynomial.aeval x Q0)^2:=hL.symm
    _=ι z^5*Polynomial.aeval x Q0^2:=by ring
  exact ⟨hcop0,fun _=>⟨v4 φK v166,v172 φK⟩,fun hodd=>absurd (by decide:Even 0) (Nat.not_even_iff_odd.mpr hodd),hrel0,hN0_ne,hD0_ne,hN0_deg,fun _=>hD0_deg⟩
 set N1:=v4 φK N1_L
 set D1:=v4 φK D1_L
 have hGood1:Good 1 N1 D1:=by
  have hcop1:IsCoprime N1 D1:=by
   have h6:=v170 φK
   have h115200:(115200:K)≠0:=by
    have:(115200:K)=2^9*3^2*5^2:=by norm_num
    rw[this];exact mul_ne_zero (mul_ne_zero (pow_ne_zero 9 h2K) (pow_ne_zero 2 h3K)) (pow_ne_zero 2 h5K_ne)
   refine ⟨Polynomial.C (115200:K)⁻¹*v4 φK v155,Polynomial.C (115200:K)⁻¹*v4 φK v156,?_⟩
   have h4:Polynomial.C (115200:K)⁻¹*(v4 φK v155*N1+v4 φK v156*D1)=1:=by
    rw[h6,show (115200:Pl K)=Polynomial.C 115200 from (map_ofNat Polynomial.C 115200).symm,← map_mul,inv_mul_cancel₀ h115200,map_one]
   linear_combination h4
  have hN1_deg:N1.natDegree=6∧N1≠0:=by
   have hc6:N1.coeff 6=-10 - 5*r:=by
    dsimp[N1,N1_L,v4,φK,Q4.evalRing]
    simp[Polynomial.coeff_add,Polynomial.coeff_X_mul];ring
   have hc6_ne:(-10 - 5*r:K)≠0:=by
    intro h0
    have hmul:(-10 - 5*r)*(-10+5*r)=225:=by linear_combination -25*hr
    rw[h0,zero_mul] at hmul
    have h225:(225:K)≠0:=by
     rw[show (225:K)=3^2*5^2 by norm_num]
     exact mul_ne_zero (pow_ne_zero 2 h3K) (pow_ne_zero 2 h5K_ne)
    exact h225 hmul.symm
   have hle:N1.natDegree≤ 6:=v86 φK N1_L 6 (by decide)
   have hge : 6≤ N1.natDegree:=Polynomial.le_natDegree_of_ne_zero (by rw[hc6];exact hc6_ne)
   exact ⟨by omega,fun h0=>hc6_ne (by rw[← hc6,h0,Polynomial.coeff_zero])⟩
  have hD1_deg:D1.natDegree=5∧D1≠0:=by
   have hc5:D1.coeff 5=90:=by
    dsimp[D1,D1_L,v4,φK,Q4.evalRing]
    simp[Polynomial.coeff_add,Polynomial.coeff_X_mul]
   have hc5_ne:(90:K)≠0:=by
    rw[show (90:K)=2*3^2*5 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2K (pow_ne_zero 2 h3K)) h5K_ne
   have hle:D1.natDegree≤ 5:=v86 φK D1_L 5 (by decide)
   have hge : 5≤ D1.natDegree:=Polynomial.le_natDegree_of_ne_zero (by rw[hc5];exact hc5_ne)
   exact ⟨by omega,fun h0=>hc5_ne (by rw[← hc5,h0,Polynomial.coeff_zero])⟩
  have hrel1 : ι (subst (γSer φK h5K 1) z)*Polynomial.aeval x N1=Polynomial.aeval x D1:=by
   have hγ1_eq : γSer φK h5K 1=fadd B (αSer φK h5K) X:=by
    rw[← hγ0_eq];exact hγ_succ 0
   have hB0_cop:IsCoprime (N0 - Polynomial.X*D0) M :=
    v72 h2K hB_ne hB4_ne hGood0.1 (Or.inl (hGood0.2.1 (by decide)))
   have hB0_ne:N0 - Polynomial.X*D0≠0:=fun h0 =>
    v78 B (by rw[h0] at hB0_cop;exact isCoprime_zero_left.mp hB0_cop)
   have haevD0_ne:Polynomial.aeval x D0≠0 :=
    fun h0=>hGood0.2.2.2.2.2.1 ((v13 B D0).mp h0)
   have haevB0_ne:Polynomial.aeval x (N0 - Polynomial.X*D0)≠0 :=
    fun h0=>hB0_ne ((v13 B _).mp h0)
   have hX0:constantCoeff (X:PS K)=0:=by simp
   have hwX_eq:subst (X:PS K) (wSer B)=wSer B:=by
    ext n;rw[v5 _ hX0 (le_refl _),sum_eq_single n]
    ·rw[coeff_X_pow,if_pos rfl,mul_one]
    ·intro b _ hbn;rw[coeff_X_pow,if_neg hbn.symm,mul_zero]
    ·intro hn;exfalso;exact hn (mem_range.mpr (by omega))
   have hwα_ne:subst (αSer φK h5K) (wSer B)≠0 :=
    v47 B (v8 φK h5K) hα_ne
   have hwX_ne:subst (X:PS K) (wSer B)≠0:=by rw[hwX_eq];exact v94 B
   have hxα : ι (αSer φK h5K) / ι (subst (αSer φK h5K) (wSer B)) =
     Polynomial.aeval x N0 / Polynomial.aeval x D0:=by
    have hrel0:=hGood0.2.2.2.1;rw[hγ0_eq] at hrel0
    have hiα : ι (αSer φK h5K)≠0:=fun h0=>hα_ne (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
    have hizα : ι (subst (αSer φK h5K) z)≠0:=by
     intro h0;rw[h0,zero_mul] at hrel0;exact haevD0_ne hrel0.symm
    rw[v17 B (v8 φK h5K),map_mul,div_eq_div_iff (mul_ne_zero hiα hizα) haevD0_ne]
    linear_combination ι (αSer φK h5K)*hrel0.symm
   have hxX : ι X / ι (subst X (wSer B))=x:=by
    rw[hwX_eq]
    have hwz:wSer B=X*z:=by dsimp[z,zSer];rw[v25];ring
    have hiX : ι (X:PS K)≠0:=fun h0=>by
     have:(X:PS K)=0:=IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero])
     have hc:=congrArg (coeff 1) this;simp at hc
    rw[hwz,map_mul];dsimp[x];field_simp[hiX,hiz_ne]
   have hxeq : ι (αSer φK h5K) / ι (subst (αSer φK h5K) (wSer B)) ≠
     ι X / ι (subst X (wSer B)):=by
    rw[hxα,hxX];intro h0
    apply haevB0_ne;simp only[map_sub,map_mul,Polynomial.aeval_X]
    rw[div_eq_iff haevD0_ne] at h0;linear_combination h0
   have hγ1_ne : γSer φK h5K 1≠0:=by
    rw[hγ1_eq];exact v51 B (v8 φK h5K) hX0 hwα_ne hwX_ne hxeq
   have hfx:=v136 B (v8 φK h5K) hX0 hwα_ne hwX_ne hxeq
   dsimp only at hfx;rw[← hγ1_eq,hxα,hxX,hwX_eq] at hfx
   set y:FracPS K:=(ι (wSer B))⁻¹
   set yα:FracPS K:=(ι (subst (αSer φK h5K) (wSer B)))⁻¹
   have hyα_eq:yα=y*(algebraMap K (FracPS K) r*Polynomial.aeval x (v4 φK v57)) /
     (5*Polynomial.aeval x (v4 φK v12)^3):=by
    have hWm:=congrArg ι (v50 φK h5K)
    have hB_eq : φK Q4.BEl=B:=rfl
    have h5_eq : ι (C (φK 5))=5:=by change algebraMap K (FracPS K) (φK 5)=5;rw[map_ofNat,map_ofNat]
    have hr_eq : ι (C (φK Q4.rEl))=algebraMap K (FracPS K) r:=by
     change algebraMap K (FracPS K) (φK Q4.rEl)=algebraMap K (FracPS K) r
     congr 1;dsimp[φK,Q4.evalRing,Q4.rEl];simp
    have hQu : ι (v14 φK v12 2 z)=(ι z)^2*Polynomial.aeval x (v4 φK v12) :=
     v20 φK v12 2 (by decide) z (v36 B)
    have hRu : ι (v14 φK v57 6 z)=(ι z)^6*Polynomial.aeval x (v4 φK v57) :=
     v20 φK v57 6 (by decide) z (v36 B)
    have hw_def:X^3*uSer B=wSer B:=(v25 B).symm
    have hz_def:zSer B=z:=rfl
    rw[← hwα_K,hB_eq,hw_def] at hWm
    dsimp[αDen] at hWm;rw[hB_eq,hz_def] at hWm
    simp only[map_mul,map_pow,h5_eq,hr_eq,hQu,hRu] at hWm
    have hiwα : ι (subst (αSer φK h5K) (wSer B))≠0 :=
     fun h0=>hwα_ne (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
    have hiw : ι (wSer B)≠0 :=
     fun h0=>v94 B (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
    have haevQ_ne:Polynomial.aeval x (v4 φK v12)≠0:=by
     intro h0;apply haevD0_ne;dsimp[D0,D0_L];simp[v40,h0]
    have h5L:(5:FracPS K)≠0:=by
     rw[show (5:FracPS K)=algebraMap K (FracPS K) 5 from (map_ofNat _ 5).symm]
     intro h0;exact h5K_ne ((algebraMap K (FracPS K)).injective (by rw[map_zero];exact h0))
    dsimp[yα,y];field_simp[hiwα,hiw,haevQ_ne,h5L]
    apply mul_left_cancel₀ (pow_ne_zero 6 hiz_ne)
    linear_combination -hWm
   have hy2:y^2=x^3+4*x^2+algebraMap K (FracPS K) B*x:=by
    have h:=v100 B hX0 hwX_ne;dsimp only at h;rwa [hxX,hwX_eq] at h
   have hid5:=congrArg (Polynomial.aeval x) (v173 φK)
   simp only[map_mul,map_sub,map_add,map_pow,map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X] at hid5
   have hr_ev : φK Q4.rEl=r:=by dsimp[φK,Q4.evalRing,Q4.rEl];simp
   have hB_ev : φK Q4.BEl=B:=rfl
   rw[hr_ev,hB_ev] at hid5
   have hD0_Q:Polynomial.aeval x D0=Polynomial.aeval x (v4 φK v12)^2:=by
    dsimp[D0,D0_L];simp[v40,sq]
   have haevQ_ne:Polynomial.aeval x (v4 φK v12)≠0:=by
    intro h0;rw[h0,zero_pow two_ne_zero] at hD0_Q;exact haevD0_ne hD0_Q
   have haevD1_ne:Polynomial.aeval x D1≠0:=fun h0=>hD1_deg.2 ((v13 B D1).mp h0)
   have h5L:(5:FracPS K)≠0:=by
    rw[show (5:FracPS K)=algebraMap K (FracPS K) 5 from (map_ofNat _ 5).symm]
    intro h0;exact h5K_ne ((algebraMap K (FracPS K)).injective (by rw[map_zero];exact h0))
   have hdiff_ne:Polynomial.aeval x N0 - x*Polynomial.aeval x D0≠0:=by
    simpa [map_sub,map_mul,Polynomial.aeval_X] using haevB0_ne
   have hx1_eq : ι (γSer φK h5K 1) / ι (subst (γSer φK h5K 1) (wSer B)) =
     Polynomial.aeval x N1 / Polynomial.aeval x D1:=by
    set Q:=Polynomial.aeval x (v4 φK v12)
    set R5:=Polynomial.aeval x (v4 φK v57)
    set n0:=Polynomial.aeval x N0
    set d0:=Polynomial.aeval x D0
    set n1:=Polynomial.aeval x N1
    set d1:=Polynomial.aeval x D1
    set rl:=algebraMap K (FracPS K) r
    have hdn:n0 - x*Q^2≠0:=by rwa [← hD0_Q]
    have hsubQ:x - n0 / Q^2≠0:=by
     intro h0;rw[sub_eq_zero,eq_div_iff (pow_ne_zero 2 haevQ_ne)] at h0
     exact hdn (by linear_combination -h0)
    have hslope1:(y - yα) / (x - n0 / d0)=y*(rl*R5 - 5*Q^3) / (5*Q*(n0 - x*Q^2)):=by
     rw[hyα_eq,hD0_Q,div_eq_div_iff hsubQ (mul_ne_zero (mul_ne_zero h5L haevQ_ne) hdn)]
     field_simp[haevQ_ne,h5L];ring
    rw[hfx,hslope1,div_pow,mul_pow,hy2,hD0_Q]
    rw[hD0_Q] at hid5
    field_simp[haevQ_ne,h5L,haevD1_ne,hdn]
    linear_combination hid5
   have hiγ1 : ι (γSer φK h5K 1)≠0:=fun h0=>hγ1_ne (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
   have hiz1 : ι (subst (γSer φK h5K 1) z)≠0:=by
    intro h0;have:=v47 B (v2 φK h5K 1) hγ1_ne
    rw[v17 B (v2 φK h5K 1)] at this
    exact this (IsFractionRing.injective (PS K) (FracPS K) (by rw[map_mul,h0,mul_zero,map_zero]))
   rw[v17 B (v2 φK h5K 1),map_mul,div_eq_div_iff (mul_ne_zero hiγ1 hiz1) haevD1_ne] at hx1_eq
   apply mul_left_cancel₀ hiγ1;linear_combination -hx1_eq
  exact ⟨hcop1,fun hev=>absurd hev (by decide),fun _=>⟨v4 φK v165,v176 φK⟩,hrel1,hN1_deg.2,hD1_deg.2,hN1_deg.1,fun _=>hD1_deg.1⟩
 have hstep:∀ n:ℕ,1≤ n→ n < a →
   ∀ {N0 D0 N1 D1:Pl K},Good (n - 1) N0 D0→ Good n N1 D1 →
    ∃ N2 D2:Pl K,Good (n+1) N2 D2:=by
  intro n hn1 hna N0 D0 N1 D1 hG0 hG1
  have hB1_cop:IsCoprime (N1 - Polynomial.X*D1) M :=
   v72 h2K hB_ne hB4_ne hG1.1
    ((Nat.even_or_odd n).elim (fun h=>Or.inl (hG1.2.1 h)) (fun h=>Or.inr (hG1.2.2.1 h)))
  have hB1_ne:N1 - Polynomial.X*D1≠0:=fun h0 =>
   v78 B (by rw[h0] at hB1_cop;exact isCoprime_zero_left.mp hB1_cop)
  have hD0_ne_aev:Polynomial.aeval x D0≠0:=fun h0=>hG0.2.2.2.2.2.1 ((v13 B D0).mp h0)
  have hN0_ne_aev:Polynomial.aeval x N0≠0:=fun h0=>hG0.2.2.2.2.1 ((v13 B N0).mp h0)
  have hD1_ne_aev:Polynomial.aeval x D1≠0:=fun h0=>hG1.2.2.2.2.2.1 ((v13 B D1).mp h0)
  have hB1_ne_aev:Polynomial.aeval x (N1 - Polynomial.X*D1)≠0 :=
   fun h0=>hB1_ne ((v13 B _).mp h0)
  have hγn_ne : γSer φK h5K n≠0:=by
   intro h0;have hc:=hγ_c1 n;rw[h0,map_zero] at hc
   have hne:((a - n:ℕ):K)≠0:=hchar_ne (a - n) (by omega) (by omega)
   apply hne;rw[Nat.cast_sub (le_of_lt hna)];linear_combination har+hc
  have hwγn_ne:subst (γSer φK h5K n) (wSer B)≠0 :=
   v47 B (v2 φK h5K n) hγn_ne
  have hx_n : ι (γSer φK h5K n) / ι (subst (γSer φK h5K n) (wSer B)) =
    Polynomial.aeval x N1 / Polynomial.aeval x D1:=by
   have hiγn : ι (γSer φK h5K n)≠0:=fun h0=>hγn_ne (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
   have hizn : ι (subst (γSer φK h5K n) z)≠0:=by
    intro h0;have:=hG1.2.2.2.1;rw[h0,zero_mul] at this;exact hD1_ne_aev this.symm
   rw[v17 B (v2 φK h5K n),map_mul,div_eq_div_iff (mul_ne_zero hiγn hizn) hD1_ne_aev]
   linear_combination ι (γSer φK h5K n)*hG1.2.2.2.1.symm
  have hxeq : ι (γSer φK h5K n) / ι (subst (γSer φK h5K n) (wSer B))≠x:=by
   rw[hx_n];intro h0;apply hB1_ne_aev
   simp only[map_sub,map_mul,Polynomial.aeval_X]
   rw[div_eq_iff hD1_ne_aev] at h0;linear_combination h0
  have hmv:=v119 B (v2 φK h5K n) hwγn_ne hxeq
  dsimp only at hmv
  have hgp_eq:fadd B (γSer φK h5K n) X=γSer φK h5K (n+1):=(hγ_succ n).symm
  have hgm_eq:fadd B (γSer φK h5K n) (-X)=γSer φK h5K (n - 1):=by
   have h1:=hγ_pred (n - 1);rw[Nat.sub_add_cancel hn1] at h1;exact h1.symm
  rw[hgp_eq,hgm_eq,hx_n] at hmv
  have hγp_ne : γSer φK h5K (n+1)≠0:=hmv.1.1
  have hγm_ne : γSer φK h5K (n - 1)≠0:=hmv.1.2
  have hx_m : ι (γSer φK h5K (n - 1)) / ι (subst (γSer φK h5K (n - 1)) (wSer B)) =
    Polynomial.aeval x N0 / Polynomial.aeval x D0:=by
   have hiγm : ι (γSer φK h5K (n - 1))≠0:=fun h0=>hγm_ne (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
   have hizm : ι (subst (γSer φK h5K (n - 1)) z)≠0:=by
    intro h0;have:=hG0.2.2.2.1;rw[h0,zero_mul] at this;exact hD0_ne_aev this.symm
   rw[v17 B (v2 φK h5K (n - 1)),map_mul,div_eq_div_iff (mul_ne_zero hiγm hizm) hD0_ne_aev]
   linear_combination ι (γSer φK h5K (n - 1))*hG0.2.2.2.1.symm
  rw[hx_m] at hmv
  set A1:Pl K:=Polynomial.X*N1 - Polynomial.C B*D1
  set B1:Pl K:=N1 - Polynomial.X*D1
  set C1:Pl K:=2*((N1+Polynomial.X*D1)*(Polynomial.X*N1+Polynomial.C B*D1)+8*Polynomial.X*N1*D1)
  set xp:FracPS K:=ι (γSer φK h5K (n+1)) / ι (subst (γSer φK h5K (n+1)) (wSer B))
  have hsub_ne:Polynomial.aeval x N1 / Polynomial.aeval x D1 - x≠0 :=
   sub_ne_zero.mpr (by rwa [hx_n] at hxeq)
  have hsum_L:xp+Polynomial.aeval x N0 / Polynomial.aeval x D0 =
    Polynomial.aeval x C1 / Polynomial.aeval x B1^2:=by
   rw[hmv.2.1]
   dsimp[C1,B1];simp only[map_mul,map_add,map_sub,map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X]
   field_simp[hD1_ne_aev,hB1_ne_aev,hsub_ne];ring
  have hprod_L:xp*(Polynomial.aeval x N0 / Polynomial.aeval x D0) =
    (Polynomial.aeval x A1 / Polynomial.aeval x B1)^2:=by
   rw[hmv.2.2]
   dsimp[A1,B1];simp only[map_mul,map_sub,Polynomial.aeval_C,Polynomial.aeval_X]
   field_simp[hD1_ne_aev,hB1_ne_aev,hsub_ne];ring
  have hcross_poly:A1^2*D0^2=(C1*D0 - N0*B1^2)*N0:=by
   rw[← sub_eq_zero,← v13 B]
   simp only[map_sub,map_mul,map_pow]
   have h1:Polynomial.aeval x C1*Polynomial.aeval x D0 - Polynomial.aeval x N0*Polynomial.aeval x B1^2 =
     xp*Polynomial.aeval x D0*Polynomial.aeval x B1^2:=by
    have h:=hsum_L;field_simp[hD0_ne_aev,hB1_ne_aev] at h;linear_combination -h
   have h2:Polynomial.aeval x A1^2*Polynomial.aeval x D0 =
     xp*Polynomial.aeval x N0*Polynomial.aeval x B1^2:=by
    have h:=hprod_L;field_simp[hD0_ne_aev,hB1_ne_aev] at h;linear_combination -h
   linear_combination Polynomial.aeval x D0*h2 - Polynomial.aeval x N0*h1
  have hN0_dvd:N0∣A1^2:=by
   have hd:N0∣A1^2*D0^2:=⟨C1*D0 - N0*B1^2,by rw[hcross_poly];ring⟩
   exact (hG0.1.pow_right (n:=2)).dvd_of_dvd_mul_right hd
  have hD0_dvd:D0∣B1^2:=by
   have hd:D0∣B1^2*N0^2:=⟨C1*N0 - A1^2*D0,by linear_combination hcross_poly⟩
   exact ((hG0.1.symm).pow_right (n:=2)).dvd_of_dvd_mul_right hd
  obtain ⟨N2,hN2_eq⟩:=hN0_dvd
  obtain ⟨D2,hD2_eq⟩:=hD0_dvd
  have hA1_deg:A1.natDegree=n^2+6∧A1≠0:=by
   have hd1:(Polynomial.X*N1).natDegree=n^2+6:=by
    rw[Polynomial.natDegree_X_mul hG1.2.2.2.2.1,hG1.2.2.2.2.2.2.1]
   have hd2:(Polynomial.C B*D1).natDegree≤ n^2+4:=by
    rw[Polynomial.natDegree_C_mul hB_ne];exact le_of_eq (hG1.2.2.2.2.2.2.2 hna)
   have hd:A1.natDegree=n^2+6:=by
    dsimp[A1];rw[Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact hd1
   exact ⟨hd,fun h0=>by rw[h0,Polynomial.natDegree_zero] at hd;omega⟩
  have hN2_ne:N2≠0:=fun h0=>pow_ne_zero 2 hA1_deg.2 (by rw[hN2_eq,h0,mul_zero])
  have hD2_ne:D2≠0:=fun h0=>pow_ne_zero 2 hB1_ne (by rw[hD2_eq,h0,mul_zero])
  have hcop2:IsCoprime N2 D2:=by
   have hAB:=v150 B hG1.1 hB1_cop
   have hsq:IsCoprime (A1^2) (B1^2):=(hAB.pow_left (m:=2)).pow_right (n:=2)
   rw[hN2_eq,hD2_eq] at hsq
   exact (IsCoprime.of_mul_left_right (IsCoprime.of_mul_right_right hsq))
  have hcong:M∣N0*N2 - Polynomial.C B*D0*D2:=by
   have hA_mod:A1=Polynomial.X*B1+M*D1:=by dsimp[A1,B1,M];ring
   refine ⟨2*Polynomial.X*B1*D1+M*D1^2+B1^2,?_⟩
   rw[← hN2_eq,show Polynomial.C B*D0*D2=Polynomial.C B*(D0*D2) by ring,← hD2_eq,hA_mod]
   dsimp[M];ring
  have hpar_even:Even (n+1)→ M∣N2+Polynomial.X*D2:=by
   intro hev
   have hev0:Even (n - 1):=by
    rcases hev with ⟨t,ht⟩;exact ⟨t - 1,by omega⟩
   obtain ⟨q0,hq0⟩:=hG0.2.1 hev0
   obtain ⟨qc,hqc⟩:=hcong
   have hdvd_mul:M∣(N2+Polynomial.X*D2)*(Polynomial.X*D0):=by
    refine ⟨N2*q0 - qc+D2*D0,?_⟩
    dsimp[M] at hq0 hqc ⊢;linear_combination N2*hq0 - hqc
   have hXM:IsCoprime (Polynomial.X:Pl K) M :=
    ⟨Polynomial.C B⁻¹*Polynomial.X,-Polynomial.C B⁻¹,by
     dsimp[M];rw[show Polynomial.C B⁻¹*Polynomial.X*Polynomial.X+-Polynomial.C B⁻¹*(Polynomial.X^2 - Polynomial.C B)=Polynomial.C (B⁻¹*B) by rw[map_mul];ring,inv_mul_cancel₀ hB_ne,map_one]⟩
   have hDM:IsCoprime D0 M:=by
    rcases hG0.1 with ⟨u,v,huv⟩
    exact ⟨v - u*Polynomial.X,u*q0,by linear_combination huv - u*hq0⟩
   exact (hXM.mul_left hDM).symm.dvd_of_dvd_mul_right hdvd_mul
  have hpar_odd:Odd (n+1)→ M∣N2^2+4*N2*D2+Polynomial.C B*D2^2:=by
   intro hodd
   have hodd0:Odd (n - 1):=by
    rcases hodd with ⟨t,ht⟩;exact ⟨t - 1,by omega⟩
   obtain ⟨q0,hq0⟩:=hG0.2.2.1 hodd0
   obtain ⟨qc,hqc⟩:=hcong
   have hdvd_mul:M∣(N2^2+4*N2*D2+Polynomial.C B*D2^2)*N0^2:=by
    refine ⟨qc*(N0*N2+Polynomial.C B*D0*D2+4*N0*D2)+Polynomial.C B*D2^2*q0,?_⟩
    linear_combination (N0*N2+Polynomial.C B*D0*D2+4*N0*D2)*hqc+Polynomial.C B*D2^2*hq0
   have hNM:IsCoprime N0 M:=by
    rcases (hG0.1.pow_right (n:=2)) with ⟨u,v,huv⟩
    refine ⟨u - v*Polynomial.C B⁻¹*(N0+4*D0),v*Polynomial.C B⁻¹*q0,?_⟩
    have hBB:Polynomial.C B⁻¹*Polynomial.C B=(1:Pl K):=by
     rw[← map_mul,inv_mul_cancel₀ hB_ne,map_one]
    linear_combination huv - v*Polynomial.C B⁻¹*hq0+v*D0^2*hBB
   exact (hNM.pow_left (m:=2)).symm.dvd_of_dvd_mul_right hdvd_mul
  have hrel2 : ι (subst (γSer φK h5K (n+1)) z)*Polynomial.aeval x N2=Polynomial.aeval x D2:=by
   have haevD2_ne:Polynomial.aeval x D2≠0:=fun h0=>hD2_ne ((v13 B D2).mp h0)
   have hxp_eq:xp=Polynomial.aeval x N2 / Polynomial.aeval x D2:=by
    have hA2:=congrArg (Polynomial.aeval x) hN2_eq
    have hB2:=congrArg (Polynomial.aeval x) hD2_eq
    simp only[map_mul,map_pow] at hA2 hB2
    have hp:=hprod_L
    rw[div_pow,hA2,hB2] at hp
    apply mul_right_cancel₀ (div_ne_zero hN0_ne_aev hD0_ne_aev)
    rw[hp];field_simp[hD0_ne_aev,haevD2_ne]
   have hiγp : ι (γSer φK h5K (n+1))≠0:=fun h0=>hγp_ne (IsFractionRing.injective (PS K) (FracPS K) (by rwa [map_zero]))
   have hizp : ι (subst (γSer φK h5K (n+1)) z)≠0:=by
    intro h0;have:=v47 B (v2 φK h5K (n+1)) hγp_ne
    rw[v17 B (v2 φK h5K (n+1))] at this
    exact this (IsFractionRing.injective (PS K) (FracPS K) (by rw[map_mul,h0,mul_zero,map_zero]))
   dsimp[xp] at hxp_eq
   rw[v17 B (v2 φK h5K (n+1)),map_mul,div_eq_div_iff (mul_ne_zero hiγp hizp) haevD2_ne] at hxp_eq
   apply mul_left_cancel₀ hiγp;linear_combination -hxp_eq
  have hN2_deg:N2.natDegree=(n+1)^2+5:=by
   have hd:=congrArg Polynomial.natDegree hN2_eq
   rw[Polynomial.natDegree_pow,hA1_deg.1,Polynomial.natDegree_mul hG0.2.2.2.2.1 hN2_ne,hG0.2.2.2.2.2.2.1] at hd
   have:(n - 1)^2+5+((n+1)^2+5)=2*(n^2+6):=by
    zify [hn1];ring
   omega
  have hD2_deg:n+1 < a→ D2.natDegree=(n+1)^2+4:=by
   intro hn1a
   have hlc:=v80 B ((n:K)+r) (v2 φK h5K n)
    (hγ_c1 n) (by rw[hG1.2.2.2.2.2.2.1,hG1.2.2.2.2.2.2.2 hna]) hG1.2.2.2.1
   have hB1_deg:B1.natDegree=n^2+5:=by
    have hle:B1.natDegree≤ n^2+5:=by
     dsimp[B1]
     exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq hG1.2.2.2.2.2.2.1)
      (by rw[Polynomial.natDegree_X_mul hG1.2.2.2.2.2.1,hG1.2.2.2.2.2.2.2 hna]))
    have hcoeff:B1.coeff (n^2+5)=N1.leadingCoeff*(1 - ((n:K)+r)^2):=by
     dsimp[B1]
     rw[Polynomial.coeff_sub,show n^2+5=(n^2+4)+1 by omega,Polynomial.coeff_X_mul,show (n^2+4)+1=N1.natDegree by rw[hG1.2.2.2.2.2.2.1],show n^2+4=D1.natDegree by rw[hG1.2.2.2.2.2.2.2 hna]]
     change N1.leadingCoeff - D1.leadingCoeff=_
     rw[← hlc];ring
    have hfac_ne : 1 - ((n:K)+r)^2≠0:=by
     have : 1 - ((n:K)+r)^2=(1 - (n:K) - r)*(1+(n:K)+r):=by ring
     rw[this];apply mul_ne_zero
     ·intro h0
      have hne:=hchar_ne (1+a - n) (by omega) (by omega)
      apply hne
      have hcast:((1+a - n:ℕ):K)=1+(a:K) - (n:K):=by
       rw[Nat.cast_sub (by omega:n≤ 1+a),Nat.cast_add,Nat.cast_one]
      rw[hcast];linear_combination h0+har
     ·intro h0
      have hne:=hchar_ne (a - (n+1)) (by omega) (by omega)
      apply hne
      have hcast:((a - (n+1):ℕ):K)=(a:K) - ((n:K)+1):=by
       rw[Nat.cast_sub (by omega:n+1≤ a),Nat.cast_add,Nat.cast_one]
      rw[hcast];linear_combination har - h0
    have hge:n^2+5≤ B1.natDegree:=Polynomial.le_natDegree_of_ne_zero (by
     rw[hcoeff];exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hG1.2.2.2.2.1) hfac_ne)
    omega
   have hd:=congrArg Polynomial.natDegree hD2_eq
   rw[Polynomial.natDegree_pow,hB1_deg,Polynomial.natDegree_mul hG0.2.2.2.2.2.1 hD2_ne,hG0.2.2.2.2.2.2.2 (by omega)] at hd
   have:(n - 1)^2+4+((n+1)^2+4)=2*(n^2+5):=by
    zify [hn1];ring
   omega
  exact ⟨N2,D2,hcop2,hpar_even,hpar_odd,hrel2,hN2_ne,hD2_ne,hN2_deg,hD2_deg⟩
 have hexists:∀ n:ℕ,n≤ a→ ∃ N D:Pl K,Good n N D:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
   intro hna
   match n with
   | 0=>exact ⟨N0,D0,hGood0⟩
   | 1=>exact ⟨N1,D1,hGood1⟩
   | t+2 =>
    obtain ⟨Nt,Dt,hGt⟩:=ih t (by omega) (by omega)
    obtain ⟨Nt1,Dt1,hGt1⟩:=ih (t+1) (by omega) (by omega)
    exact hstep (t+1) (by omega) (by omega) hGt hGt1
 obtain ⟨Na,Da,hGa⟩:=hexists a (le_refl a)
 obtain ⟨γ_hat,hhat0,hγa_sub⟩:=v144 hm hp13 hakp fZ hs hr har hH0
 have hdeg_lt:Na.natDegree < p^2:=by
  rw[hGa.2.2.2.2.2.2.1]
  nlinarith
 exact v65 B hp.ne_zero (v2 φK h5K a) hhat0 hγa_sub
  hGa.2.2.2.2.2.1 hdeg_lt hGa.2.2.2.1
lemma v99 {p:ℕ} [Fact p.Prime] (hp13 : 13 < p)
  (h20:p % 20=1∨p % 20=3∨p % 20=7∨p % 20=9) :
  legendreSym p (-5)=1:=by
 have hp2:p≠2:=by omega
 have h5prime:Fact (Nat.Prime 5):=⟨by decide⟩
 rw[show (-5:ℤ)=(-1)*5 by norm_num,legendreSym.mul,legendreSym.at_neg_one hp2]
 have hrec:legendreSym p 5=legendreSym 5 p:=by
  simpa using legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) hp2
 rw[hrec,legendreSym.mod 5 (p:ℤ),show (p:ℤ) % (5:ℕ)=((p % 5:ℕ):ℤ) by omega]
 have h5_1 : @legendreSym 5 ⟨by decide⟩ 1=1:=by decide
 have h5_2 : @legendreSym 5 ⟨by decide⟩ 2=-1:=by decide
 have h5_3 : @legendreSym 5 ⟨by decide⟩ 3=-1:=by decide
 have h5_4 : @legendreSym 5 ⟨by decide⟩ 4=1:=by decide
 rcases h20 with h | h | h | h
 ·rw[show p % 5=1 by omega,ZMod.χ₄_nat_one_mod_four (by omega:p % 4=1)]
  change (1:ℤ)*@legendreSym 5 ⟨by decide⟩ 1=1;rw[h5_1];norm_num
 ·rw[show p % 5=3 by omega,ZMod.χ₄_nat_three_mod_four (by omega:p % 4=3)]
  change (-1:ℤ)*@legendreSym 5 ⟨by decide⟩ 3=1;rw[h5_3];norm_num
 ·rw[show p % 5=2 by omega,ZMod.χ₄_nat_three_mod_four (by omega:p % 4=3)]
  change (-1:ℤ)*@legendreSym 5 ⟨by decide⟩ 2=1;rw[h5_2];norm_num
 ·rw[show p % 5=4 by omega,ZMod.χ₄_nat_one_mod_four (by omega:p % 4=1)]
  change (1:ℤ)*@legendreSym 5 ⟨by decide⟩ 4=1;rw[h5_4];norm_num
lemma v114 {p m:ℕ} [Fact p.Prime] (hm : 2*m+1=p) (hp13 : 13 < p)
  (h20:p % 20=1∨p % 20=3∨p % 20=7∨p % 20=9) :
  ∃ a k:ℕ,1≤ a∧a≤ m∧a^2+5=k*p∧(a:ZMod p)^2=-5:=by
 have hleg:=v99 hp13 h20
 have hsq:IsSquare ((-5:ℤ):ZMod p):=(legendreSym.eq_one_iff p (by
  intro h0
  have hd:p∣5:=by
   have h1:((5:ℕ):ZMod p)=0:=by push_cast at h0 ⊢;linear_combination -h0
   exact (ZMod.natCast_eq_zero_iff 5 p).mp h1
  have:=Nat.le_of_dvd (by norm_num) hd;omega)).mp hleg
 rcases hsq with ⟨u,hu⟩
 have hu2:u^2=-5:=by push_cast at hu;linear_combination hu.symm
 have hu_ne:u≠0:=by
  intro h0;rw[h0,zero_pow two_ne_zero] at hu2
  have h50:((5:ℕ):ZMod p)=0:=by push_cast;linear_combination hu2
  have hd:=(ZMod.natCast_eq_zero_iff 5 p).mp h50
  have:=Nat.le_of_dvd (by norm_num) hd;omega
 have hu_pos : 0 < u.val:=Nat.pos_of_ne_zero fun h0=>hu_ne ((ZMod.val_eq_zero u).mp h0)
 have hu_lt:u.val < p:=ZMod.val_lt u
 let a:ℕ:=if u.val≤ m then u.val else p - u.val
 have ha1 : 1≤ a:=by dsimp[a];split_ifs<;>omega
 have ham:a≤ m:=by dsimp[a];split_ifs<;>omega
 have ha2:(a:ZMod p)^2=-5:=by
  dsimp[a];split_ifs with hle
  ·rw[ZMod.natCast_zmod_val];exact hu2
  ·rw[Nat.cast_sub (le_of_lt hu_lt),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val,neg_sq]
   exact hu2
 have hdvd:p∣a^2+5:=by
  rw[← ZMod.natCast_eq_zero_iff]
  push_cast;linear_combination ha2
 obtain ⟨k,hk⟩:=hdvd
 exact ⟨a,k,ha1,ham,by linarith,ha2⟩
theorem exists_field_non_supersingular {p m:ℕ} [Fact p.Prime] (hm : 2*m+1=p) (hp13 : 13 < p)
  (h20:p % 20=1∨p % 20=3∨p % 20=7∨p % 20=9) :
  ∃ (K:Type) (_:Field K) (fZ:ZMod p →+* K) (s:K),s^2=5∧((Polynomial.X^2+4*Polynomial.X+Polynomial.C (2 - s))^m).coeff m≠0:=by
 obtain ⟨a,k,ha1,ham,hakp,ha2⟩:=v114 hm hp13 h20
 by_cases hsq5:∃ s:ZMod p,s^2=5
 ·rcases hsq5 with ⟨s,hs⟩
  refine ⟨ZMod p,inferInstance,RingHom.id (ZMod p),s,hs,?_⟩
  have hr:(-(a:ZMod p))^2=-5:=by rw[neg_sq];exact ha2
  exact v62 hm hp13 ha1 ham hakp (RingHom.id (ZMod p)) hs hr (by ring)
 ·set q:Pl (ZMod p):=Polynomial.X^2 - Polynomial.C 5
  have hq_deg:q.natDegree=2:=by dsimp[q];compute_degree!
  have hq_irred:Irreducible q:=by
   refine ⟨fun hu=>?_,fun f g hfg=>?_⟩
   ·have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega
   ·have hq_ne:q≠0:=fun h0=>by rw[h0,Polynomial.natDegree_zero] at hq_deg;omega
    have hf_ne:f≠0:=fun h0=>hq_ne (by rw[hfg,h0,zero_mul])
    have hg_ne:g≠0:=fun h0=>hq_ne (by rw[hfg,h0,mul_zero])
    have hsum:f.natDegree+g.natDegree=2:=by
     rw[← Polynomial.natDegree_mul hf_ne hg_ne,← hfg,hq_deg]
    by_cases hf0:f.natDegree=0
    ·left;exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree hf_ne,hf0];rfl)
    ·by_cases hg0:g.natDegree=0
     ·right;exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree hg_ne,hg0];rfl)
     ·exfalso
      have hf1:f.natDegree=1:=by omega
      have hlc:f.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      set rt:ZMod p:=-(f.coeff 0)*f.leadingCoeff⁻¹
      have hfev:f.eval rt=0:=by
       rw[Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf1)]
       simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,show f.coeff 1=f.leadingCoeff by rw[Polynomial.leadingCoeff,hf1]]
       dsimp[rt];field_simp[hlc];ring
      have hqev:q.eval rt=0:=by rw[hfg,Polynomial.eval_mul,hfev,zero_mul]
      dsimp[q] at hqev;simp only[Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at hqev
      exact hsq5 ⟨rt,sub_eq_zero.mp hqev⟩
  haveI:Fact (Irreducible q):=⟨hq_irred⟩
  let K:=AdjoinRoot q
  let fZ:ZMod p →+* K:=AdjoinRoot.of q
  haveI:CharP K p:=charP_of_injective_ringHom fZ.injective p
  let s:K:=AdjoinRoot.root q
  have hs:s^2=5:=by
   have h0:Polynomial.eval₂ (AdjoinRoot.of q) s q=0:=AdjoinRoot.eval₂_root q
   dsimp[q] at h0
   simp only[Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_C] at h0
   have h5:(AdjoinRoot.of q) 5=5:=map_ofNat (AdjoinRoot.of q) 5
   rw[h5] at h0;exact sub_eq_zero.mp h0
  let r:K:=-(a:K)
  have hr:r^2=-5:=by
   dsimp[r];rw[neg_sq]
   have h:=congrArg fZ ha2
   simpa [map_pow,map_neg,map_ofNat,map_natCast] using h
  exact ⟨K,inferInstance,fZ,s,hs,v62 hm hp13 ha1 ham hakp fZ hs hr (by dsimp[r];ring)⟩
end CMAndFrobenius
end MO491655H2_C2


theorem OMA.solution:OMA.R_mo_491655_R1.H2:=by
 intro p m hp hm h20
 have:Fact p.Prime:=⟨hp⟩
 change -3*(((MO491655H2.deltaL^m).coeff 0).coeff 0) -
  8*(((MO491655H2.midL*MO491655H2.deltaL^(m - 1)).coeff 0).coeff 0) ≡ 0 [ZMOD (p:ℤ)]
 have hbr:=MO491655H2.weighted_bridge p m hm
 refine hbr.symm.trans ?_
 by_cases hp13:p≤ 13
 ·have h37:p=3∨p=7:=by
   have hp2:=hp.two_le
   interval_cases p<;>simp at h20 ⊢<;>norm_num at hp
  rcases h37 with rfl | rfl
  ·exact MO491655H2.small_p3
  ·exact MO491655H2.small_p7
 ·have hp13' : 13 < p:=by omega
  set S0:ℤ:=∑ n∈Finset.range p,A0 n
  set S1:ℤ:=∑ n∈Finset.range p,(n:ℤ)*A0 n
  set S2:ℤ:=∑ n∈Finset.range p,(n:ℤ)^2*A0 n
  have hsum_eq:(∑ n∈Finset.range p,(8*(n:ℤ)+5)*A0 n)=8*S1+5*S0:=by
   dsimp[S0,S1]
   rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro n _;ring
  rw[hsum_eq]
  apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
  rw[Int.cast_zero]
  have hlin:=MO491655H2_A.linear_sum_identity p hp.one_le MO491655H2.period_eq
  have hlin_sum:(∑ n∈Finset.range p,(47+170*(n:ℤ)+150*(n:ℤ)^2)*A0 n) =
    47*S0+170*S1+150*S2:=by
   dsimp[S0,S1,S2]
   rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro n _;ring
  rw[hlin_sum] at hlin
  have h2L:(2:ZMod p)*(47*(S0:ZMod p)+170*(S1:ZMod p)+150*(S2:ZMod p))=0:=by
   have hc:=congrArg (Int.cast (R:=ZMod p)) hlin
   push_cast at hc
   rw[ZMod.natCast_self,zero_mul] at hc
   exact hc
  have hchar_ne:∀ n:ℕ,1≤ n→ n < p→ (n:ZMod p)≠0:=by
   intro n hn1 hnp h0
   have hd:=(ZMod.natCast_eq_zero_iff n p).mp h0
   have:=Nat.le_of_dvd (by omega) hd;omega
  have h2ne:(2:ZMod p)≠0:=by simpa using hchar_ne 2 (by omega) (by omega)
  have h5ne:(5:ZMod p)≠0:=by simpa using hchar_ne 5 (by omega) (by omega)
  have h13ne:(13:ZMod p)≠0:=by simpa using hchar_ne 13 (by omega) (by omega)
  have hL : 47*(S0:ZMod p)+170*(S1:ZMod p)+150*(S2:ZMod p)=0 :=
   (mul_eq_zero.mp h2L).resolve_left h2ne
  have hQdvd:=MO491655H2_B.pieceB_Q_dvd p hp hp13'
  dsimp only at hQdvd
  have hQ : 40*(17*(S1:ZMod p)+15*(S2:ZMod p))^2+(S0:ZMod p)*(1063*(S0:ZMod p)+7172*(S1:ZMod p)+6420*(S2:ZMod p))=0:=by
   have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hQdvd
   dsimp only[S0,S1,S2];push_cast at h0 ⊢;exact h0
  have hprod:(-130:ZMod p)*(S0:ZMod p)*(8*(S1:ZMod p)+5*(S0:ZMod p))=0:=by
   linear_combination 10*hQ -
    (4*(170*(S1:ZMod p)+150*(S2:ZMod p) - 47*(S0:ZMod p))+428*(S0:ZMod p))*hL
  have h130ne:(-130:ZMod p)≠0:=by
   rw[show (-130:ZMod p)=-(2*5*13) by norm_num,neg_ne_zero]
   exact mul_ne_zero (mul_ne_zero h2ne h5ne) h13ne
  have hS0_ne:(S0:ZMod p)≠0:=by
   intro hS0_0
   obtain ⟨K,_,fZ,s,hs,hH_ne⟩:=MO491655H2_C2.exists_field_non_supersingular hm hp13' h20
   have hub:=MO491655H2.unweighted_bridge p m hm
   have hS0_ct:(S0:ZMod p)=((((MO491655H2_C1.DL^m).coeff 0).coeff 0:ℤ):ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr hub
   have hct0:((((MO491655H2_C1.DL^m).coeff 0).coeff 0:ℤ):ZMod p)=0:=by
    rw[← hS0_ct];exact hS0_0
   have hctK:((((MO491655H2_C1.DL^m).coeff 0).coeff 0:ℤ):K)=0:=by
    have:=congrArg fZ hct0
    simpa [map_intCast,map_zero] using this
   have h4a:=MO491655H2_C1.part4a_main hm (by omega : 5 < p) fZ hs
   rw[hctK] at h4a
   have hm1_ne:(-1:K)^m≠0:=pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
   have hH2_0:(((Polynomial.X^2+4*Polynomial.X+Polynomial.C (2 - s))^m).coeff m)^2=0 :=
    (mul_eq_zero.mp h4a.symm).resolve_left hm1_ne
   exact hH_ne (sq_eq_zero_iff.mp hH2_0)
  have h85 : 8*(S1:ZMod p)+5*(S0:ZMod p)=0 :=
   (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h130ne hS0_ne)
  push_cast;exact h85

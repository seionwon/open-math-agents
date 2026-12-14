import OMAReductions.R_mo_491655_R1_H1_R1

-- Step mo-491655.R1.H1.R1.H2: hypothesis H2 of reduction mo-491655.R1.H1.R1
-- Credit: @seionwon

noncomputable section
private abbrev PS := PowerSeries
private abbrev Pl := Polynomial
private abbrev A0 := OMA.S_mo_491655.a

namespace MO491655H1H2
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

-- =====================================================================

-- Part A: Coprimality and ZMod (p^2) cancellation helpers

private lemma coprime_small {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    Nat.Coprime k p := by
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have := Nat.le_of_dvd hk0 hd
  omega

private lemma coprime_fact {p i : ℕ} (hp : p.Prime) (hi : i < p) :
    Nat.Coprime i.factorial p := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    exact (coprime_small hp (Nat.succ_pos k) hi).mul_left (ih (by omega))

private lemma zmod_p_sq_zero (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  have h : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
  rwa [Nat.cast_pow] at h

private lemma cancel_zmod_sq {p n : ℕ} (hc : Nat.Coprime n p) {x y : ZMod (p ^ 2)}
    (h : (n : ZMod (p ^ 2)) * x = (n : ZMod (p ^ 2)) * y) : x = y := by
  have hu : IsUnit (n : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime n (p ^ 2)).mpr (hc.pow_right 2)
  exact hu.mul_left_cancel h

private lemma cancel_zmod_sq_lin {p n : ℕ} {a b : ℤ} (ha : a = (n : ℤ))
    (hc : Nat.Coprime n p) {x y : ZMod (p ^ 2)}
    (h : ((a : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2))) * x =
      ((a : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2))) * y) : x = y := by
  have h2 : ((n ^ 2 : ℕ) : ZMod (p ^ 2)) * x = ((n ^ 2 : ℕ) : ZMod (p ^ 2)) * y := by
    have hp2 := zmod_p_sq_zero p
    have hm := congrArg (fun z => ((a : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2))) * z) h
    have hsq : ((a : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2))) *
        ((a : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2))) = ((n ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      rw [ha]; push_cast
      linear_combination -(b : ZMod (p ^ 2)) ^ 2 * hp2
    linear_combination hm - (x - y) * hsq
  exact cancel_zmod_sq (hc.pow_left 2) h2

private lemma coprime_smooth {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) :
    Nat.Coprime 2 p ∧ Nat.Coprime 3 p ∧ Nat.Coprime 5 p ∧ Nat.Coprime 7 p :=
  ⟨coprime_small hp (by omega) (by omega),
   coprime_small hp (by omega) (by omega),
   coprime_small hp (by omega) (by omega),
   coprime_small hp (by omega) (by omega)⟩

private lemma zmod_p_ne_zero_of_coprime {p n : ℕ} [Fact p.Prime] (hc : Nat.Coprime n p) :
    (n : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h0
  have h1 := Nat.dvd_gcd hd (dvd_refl p)
  rw [hc.gcd_eq_one] at h1
  exact (Fact.out : p.Prime).not_dvd_one h1

-- Part B: YpZ, QPZ, divisibility by p, support bounds, and eval at 1

private def YpZ (p : ℕ) : Pl ℤ :=
  ∑ n ∈ range p, Polynomial.C (A0 n) * Polynomial.X ^ n

private def QPZ (p : ℕ) : Pl ℤ :=
  let Y := YpZ p
  let Y1 := s57 Y
  let Y2 := s57 Y1
  let Y3 := s57 Y2
  s5 s58 * Y * Y + s5 s45 * Y * Y1 + s5 s48 * Y * Y2 + s5 s34 * Y * Y3 +
  s5 s55 * Y1 * Y1 + s5 s47 * Y1 * Y2 + s5 s37 * Y1 * Y3 +
  s5 s54 * Y2 * Y2 + s5 s39 * Y2 * Y3 + s5 s49 * Y3 * Y3

private lemma YpZ_coeff (p k : ℕ) :
    PowerSeries.coeff k ((YpZ p : Pl ℤ) : PS ℤ) = if k < p then A0 k else 0 := by
  rw [Polynomial.coeff_coe, YpZ, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < p
  · rw [sum_eq_single k]
    · simp [hk]
    · intro b _ hbk; simp [hbk.symm]
    · intro hmem; exact absurd (mem_range.mpr hk) hmem
  · simp only [hk, ↓reduceIte]
    apply sum_eq_zero; intro b hb
    rw [mem_range] at hb
    simp [show k ≠ b by omega]

private lemma QPZ_coe (p : ℕ) :
    ((QPZ p : Pl ℤ) : PS ℤ) = Q_ps ((YpZ p : Pl ℤ) : PS ℤ) := by
  dsimp only [QPZ, Q_ps]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, s69, s115]

private lemma map_s5 (p : ℕ) (q : s1) :
    Polynomial.map (Int.castRingHom (ZMod p)) (s5 q) = s5 q := by
  induction q with
  | nil => simp [s5]
  | cons a qs ih => simp [s5, ih]

private lemma map_s57 (p : ℕ) (P : Pl ℤ) :
    Polynomial.map (Int.castRingHom (ZMod p)) (s57 P) =
      s57 (Polynomial.map (Int.castRingHom (ZMod p)) P) := by
  simp [s57, Polynomial.derivative_map]

private lemma QPZ_coeff_dvd_p (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p : ℤ) ∣ (QPZ p).coeff m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let f := Int.castRingHom (ZMod p)
  let yp : PS (ZMod p) := PowerSeries.map f y_ps
  have hQ0 : Q_ps yp = 0 := by
    have hmap := congrArg (PowerSeries.map f) s79
    rw [map_zero] at hmap
    have hmap_poly : ∀ q : s1, PowerSeries.map f (s0 q : PS ℤ) = s0 q := by
      intro q; ext n
      rw [PowerSeries.coeff_map, s10, s10]
      simp [f]
    have hmap_th : ∀ g : PS ℤ, PowerSeries.map f (thPS g) = thPS (PowerSeries.map f g) := by
      intro g; ext n
      rw [PowerSeries.coeff_map, s16, s16, PowerSeries.coeff_map]
      simp [f]
    simp only [Q_ps, map_add, map_mul, hmap_poly, hmap_th] at hmap ⊢
    exact hmap
  let Yp : Pl (ZMod p) := ∑ n ∈ range p, Polynomial.C (A0 n : ZMod p) * Polynomial.X ^ n
  let yf : PS (ZMod p) := PowerSeries.mk fun n => if p ∣ n then (A0 (n / p) : ZMod p) else 0
  have hyp_fac : yp = (Yp : PS (ZMod p)) * yf := by
    ext n
    rw [PowerSeries.coeff_map, show PowerSeries.coeff n y_ps = A0 n from PowerSeries.coeff_mk n _]
    rw [s9]
    have hYp_c : ∀ k, PowerSeries.coeff k (Yp : PS (ZMod p)) = if k < p then (A0 k : ZMod p) else 0 := by
      intro k
      rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < p
      · rw [sum_eq_single k]
        · simp [hk]
        · intro b _ hbk; simp [hbk.symm]
        · intro hmem; exact absurd (mem_range.mpr hk) hmem
      · simp only [hk, ↓reduceIte]
        apply sum_eq_zero; intro b hb
        rw [mem_range] at hb
        simp [show k ≠ b by omega]
    have huniq : ∀ k ∈ range (n + 1), k ≠ n % p →
        PowerSeries.coeff k (Yp : PS (ZMod p)) * PowerSeries.coeff (n - k) yf = 0 := by
      intro k hk hne
      rw [hYp_c, PowerSeries.coeff_mk]
      split_ifs with h1 h2
      · exfalso
        rw [mem_range] at hk
        obtain ⟨d, hd⟩ := h2
        have : n = p * d + k := by omega
        have : n % p = k := by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
        exact hne this.symm
      · simp
      · simp
      · simp
    rw [sum_eq_single (n % p) huniq]
    · have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
      have hdvd : p ∣ n - n % p := ⟨n / p, by have := Nat.div_add_mod n p; omega⟩
      have hdiv : (n - n % p) / p = n / p := by
        have h1 : n - n % p = p * (n / p) := by have := Nat.div_add_mod n p; omega
        rw [h1, Nat.mul_div_cancel_left _ hp.pos]
      rw [hYp_c, PowerSeries.coeff_mk, if_pos hmod_lt, if_pos hdvd, hdiv]
      have hluc := a_lucas p (n / p) (n % p) hmod_lt
      have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
      rw [hdm] at hluc
      simpa [f, mul_comm] using hluc
    · intro hmem
      exfalso; apply hmem; rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.mod_le n p)
  have hyf_th : thPS yf = 0 := by
    ext n
    rw [s16, PowerSeries.coeff_mk, map_zero]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h; simp
    · simp
  have hth_fac : ∀ k, thPS^[k] yp = ((s57^[k] Yp : Pl (ZMod p)) : PS (ZMod p)) * yf := by
    intro k
    induction k with
    | zero => simpa using hyp_fac
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, s107, hyf_th, mul_zero, add_zero, ← s115, Function.iterate_succ_apply']
  let QP : Pl (ZMod p) :=
    let Y1 := s57 Yp
    let Y2 := s57 Y1
    let Y3 := s57 Y2
    s5 s58 * Yp * Yp + s5 s45 * Yp * Y1 + s5 s48 * Yp * Y2 + s5 s34 * Yp * Y3 +
    s5 s55 * Y1 * Y1 + s5 s47 * Y1 * Y2 + s5 s37 * Y1 * Y3 +
    s5 s54 * Y2 * Y2 + s5 s39 * Y2 * Y3 + s5 s49 * Y3 * Y3
  have hQP_mul : (QP : PS (ZMod p)) * yf ^ 2 = 0 := by
    have ht1 := hth_fac 1
    have ht2 := hth_fac 2
    have ht3 := hth_fac 3
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at ht1 ht2 ht3
    rw [← hQ0]
    dsimp only [QP, Q_ps]
    rw [ht3, ht2, ht1, hyp_fac]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, s69]
    ring
  have hyf_unit : IsUnit (yf ^ 2) := by
    apply IsUnit.pow
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : PowerSeries.constantCoeff yf = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, if_pos (dvd_zero p), Nat.zero_div, s38.1]
      simp
    rw [h0]; exact isUnit_one
  have hQP_ps : (QP : PS (ZMod p)) = 0 := by
    obtain ⟨u, hu⟩ := hyf_unit
    calc (QP : PS (ZMod p)) = (QP : PS (ZMod p)) * (yf ^ 2 * ↑u⁻¹) := by rw [← hu, Units.mul_inv, mul_one]
      _ = ((QP : PS (ZMod p)) * yf ^ 2) * ↑u⁻¹ := by ring
      _ = 0 := by rw [hQP_mul, zero_mul]
  have hQP_zero : QP = 0 := by
    ext n
    have := congrArg (PowerSeries.coeff n) hQP_ps
    simpa [Polynomial.coeff_coe] using this
  have hmap_Yp : Polynomial.map f (YpZ p) = Yp := by
    simp [YpZ, Yp, f, Polynomial.map_sum]
  have hmap_QP : Polynomial.map f (QPZ p) = QP := by
    dsimp only [QPZ, QP]
    simp only [Polynomial.map_add, Polynomial.map_mul, hmap_Yp]
    dsimp only [f]
    simp only [map_s5, map_s57]
    rw [hmap_Yp]
  have hcm : ((QPZ p).coeff m : ZMod p) = (Polynomial.map f (QPZ p)).coeff m := by
    simp [Polynomial.coeff_map, f]
  rw [hcm, hmap_QP, hQP_zero, Polynomial.coeff_zero]

private lemma coeff_thPS_iter {R : Type} [CommRing R] (k : ℕ) (f : PS R) (n : ℕ) :
    PowerSeries.coeff n (thPS^[k] f) = (n : R) ^ k * PowerSeries.coeff n f := by
  induction k with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', s16, ih, pow_succ']; ring

private lemma coeff_eq_lt_mul {f1 f2 g1 g2 : PS ℤ} {N : ℕ}
    (hf : ∀ k < N, PowerSeries.coeff k f1 = PowerSeries.coeff k f2)
    (hg : ∀ k < N, PowerSeries.coeff k g1 = PowerSeries.coeff k g2) :
    ∀ k < N, PowerSeries.coeff k (f1 * g1) = PowerSeries.coeff k (f2 * g2) := by
  intro k hk
  rw [s9, s9]
  apply sum_congr rfl; intro x hx; rw [mem_range] at hx
  rw [hf x (by omega), hg (k - x) (by omega)]

private lemma coeff_eq_lt_thPS {f1 f2 : PS ℤ} {N : ℕ}
    (hf : ∀ k < N, PowerSeries.coeff k f1 = PowerSeries.coeff k f2) :
    ∀ k < N, PowerSeries.coeff k (thPS f1) = PowerSeries.coeff k (thPS f2) := by
  intro k hk; rw [s16, s16, hf k hk]

private lemma coeff_lt_L_YpZ (p : ℕ) {m : ℕ} (hm : m < p) :
    PowerSeries.coeff m (L_ps ((YpZ p : Pl ℤ) : PS ℤ)) = 0 := by
  have h0 : ∀ k < p, PowerSeries.coeff k ((YpZ p : Pl ℤ) : PS ℤ) = PowerSeries.coeff k y_ps := by
    intro k hk; rw [YpZ_coeff, if_pos hk, y_ps, PowerSeries.coeff_mk]
  have h1 := coeff_eq_lt_thPS h0
  have h2 := coeff_eq_lt_thPS h1
  have h3 := coeff_eq_lt_thPS h2
  have h4 := coeff_eq_lt_thPS h3
  have heq : PowerSeries.coeff m (L_ps ((YpZ p : Pl ℤ) : PS ℤ)) = PowerSeries.coeff m (L_ps y_ps) := by
    simp only [L_ps, map_add]
    congr 1; congr 1; congr 1; congr 1
    · exact coeff_eq_lt_mul (fun _ _ => rfl) h0 m hm
    · exact coeff_eq_lt_mul (fun _ _ => rfl) h1 m hm
    · exact coeff_eq_lt_mul (fun _ _ => rfl) h2 m hm
    · exact coeff_eq_lt_mul (fun _ _ => rfl) h3 m hm
    · exact coeff_eq_lt_mul (fun _ _ => rfl) h4 m hm
  rw [heq, s77, map_zero]

private lemma coeff_lt_QPZ (p : ℕ) {m : ℕ} (hm : m < p) :
    (QPZ p).coeff m = 0 := by
  rw [← Polynomial.coeff_coe, QPZ_coe]
  have h0 : ∀ k < p, PowerSeries.coeff k ((YpZ p : Pl ℤ) : PS ℤ) = PowerSeries.coeff k y_ps := by
    intro k hk; rw [YpZ_coeff, if_pos hk, y_ps, PowerSeries.coeff_mk]
  have h1 := coeff_eq_lt_thPS h0
  have h2 := coeff_eq_lt_thPS h1
  have h3 := coeff_eq_lt_thPS h2
  have hterm : ∀ (c : s1) (a1 a2 b1 b2 : PS ℤ),
      (∀ k < p, PowerSeries.coeff k a1 = PowerSeries.coeff k a2) →
      (∀ k < p, PowerSeries.coeff k b1 = PowerSeries.coeff k b2) →
      PowerSeries.coeff m ((s0 c : PS ℤ) * a1 * b1) = PowerSeries.coeff m ((s0 c : PS ℤ) * a2 * b2) := by
    intro c a1 a2 b1 b2 ha hb
    exact coeff_eq_lt_mul (coeff_eq_lt_mul (fun _ _ => rfl) ha) hb m hm
  have heq : PowerSeries.coeff m (Q_ps ((YpZ p : Pl ℤ) : PS ℤ)) = PowerSeries.coeff m (Q_ps y_ps) := by
    simp only [Q_ps, map_add]
    rw [hterm s58 _ _ _ _ h0 h0, hterm s45 _ _ _ _ h0 h1, hterm s48 _ _ _ _ h0 h2,
        hterm s34 _ _ _ _ h0 h3, hterm s55 _ _ _ _ h1 h1, hterm s47 _ _ _ _ h1 h2,
        hterm s37 _ _ _ _ h1 h3, hterm s54 _ _ _ _ h2 h2, hterm s39 _ _ _ _ h2 h3,
        hterm s49 _ _ _ _ h3 h3]
  rw [heq, s79, map_zero]

private lemma coeff_gt_mul {f g : PS ℤ} {A B : ℕ}
    (hf : ∀ k, A < k → PowerSeries.coeff k f = 0)
    (hg : ∀ k, B < k → PowerSeries.coeff k g = 0) :
    ∀ k, A + B < k → PowerSeries.coeff k (f * g) = 0 := by
  intro k hk
  rw [s9]
  apply sum_eq_zero; intro x hx; rw [mem_range] at hx
  by_cases hxa : A < x
  · rw [hf x hxa, zero_mul]
  · rw [hg (k - x) (by omega), mul_zero]

private lemma coeff_gt_thPS {f : PS ℤ} {A : ℕ}
    (hf : ∀ k, A < k → PowerSeries.coeff k f = 0) :
    ∀ k, A < k → PowerSeries.coeff k (thPS f) = 0 := by
  intro k hk; rw [s16, hf k hk, mul_zero]

private lemma coeff_gt_s0 (c : s1) {d : ℕ} (hd : c.length ≤ d + 1) :
    ∀ k, d < k → PowerSeries.coeff k (s0 c : PS ℤ) = 0 := by
  intro k hk
  rw [s10, Int.cast_id]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : c.length ≤ k)]

private lemma coeff_gt_L_YpZ (p : ℕ) (hp : 1 ≤ p) {m : ℕ} (hm : p + 7 < m) :
    PowerSeries.coeff m (L_ps ((YpZ p : Pl ℤ) : PS ℤ)) = 0 := by
  have h0 : ∀ k, p - 1 < k → PowerSeries.coeff k ((YpZ p : Pl ℤ) : PS ℤ) = 0 := by
    intro k hk; rw [YpZ_coeff, if_neg (by omega)]
  have h1 := coeff_gt_thPS h0
  have h2 := coeff_gt_thPS h1
  have h3 := coeff_gt_thPS h2
  have h4 := coeff_gt_thPS h3
  have hdeg : 8 + (p - 1) < m := by omega
  simp only [L_ps, map_add]
  rw [coeff_gt_mul (coeff_gt_s0 s71 (by decide)) h0 m hdeg,
      coeff_gt_mul (coeff_gt_s0 s74 (by decide)) h1 m hdeg,
      coeff_gt_mul (coeff_gt_s0 s66 (by decide)) h2 m hdeg,
      coeff_gt_mul (coeff_gt_s0 s64 (by decide)) h3 m hdeg,
      coeff_gt_mul (coeff_gt_s0 s31 (by decide)) h4 m hdeg]
  ring

private lemma coeff_gt_QPZ (p : ℕ) (hp : 1 ≤ p) {m : ℕ} (hm : 2 * p + 12 < m) :
    (QPZ p).coeff m = 0 := by
  rw [← Polynomial.coeff_coe, QPZ_coe]
  have h0 : ∀ k, p - 1 < k → PowerSeries.coeff k ((YpZ p : Pl ℤ) : PS ℤ) = 0 := by
    intro k hk; rw [YpZ_coeff, if_neg (by omega)]
  have h1 := coeff_gt_thPS h0
  have h2 := coeff_gt_thPS h1
  have h3 := coeff_gt_thPS h2
  have hdeg : 14 + (p - 1) + (p - 1) < m := by omega
  have hterm : ∀ (c : s1) (a b : PS ℤ), c.length ≤ 15 →
      (∀ k, p - 1 < k → PowerSeries.coeff k a = 0) →
      (∀ k, p - 1 < k → PowerSeries.coeff k b = 0) →
      PowerSeries.coeff m ((s0 c : PS ℤ) * a * b) = 0 := by
    intro c a b hc ha hb
    exact coeff_gt_mul (coeff_gt_mul (coeff_gt_s0 c hc) ha) hb m hdeg
  simp only [Q_ps, map_add]
  rw [hterm s58 _ _ (by decide) h0 h0, hterm s45 _ _ (by decide) h0 h1,
      hterm s48 _ _ (by decide) h0 h2, hterm s34 _ _ (by decide) h0 h3,
      hterm s55 _ _ (by decide) h1 h1, hterm s47 _ _ (by decide) h1 h2,
      hterm s37 _ _ (by decide) h1 h3, hterm s54 _ _ (by decide) h2 h2,
      hterm s39 _ _ (by decide) h2 h3, hterm s49 _ _ (by decide) h3 h3]
  ring

private lemma QPZ_eval_one (p : ℕ) :
    (QPZ p).eval 1 =
      25600 * (40 * (17 * ∑ n ∈ range p, (n : ℤ) * A0 n + 15 * ∑ n ∈ range p, (n : ℤ) ^ 2 * A0 n) ^ 2 +
        (∑ n ∈ range p, A0 n) *
          (1063 * ∑ n ∈ range p, A0 n + 7172 * ∑ n ∈ range p, (n : ℤ) * A0 n +
           6420 * ∑ n ∈ range p, (n : ℤ) ^ 2 * A0 n)) := by
  dsimp only [QPZ, YpZ]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, s43]
  have he0 := s23 0 A0 p
  have he1 := s23 1 A0 p
  have he2 := s23 2 A0 p
  simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq, pow_zero, one_mul, pow_one] at he0 he1 he2
  have hs00 : s58.sum = 25600 * 1063 := by decide
  have hs01 : s45.sum = 25600 * 7172 := by decide
  have hs02 : s48.sum = 25600 * 6420 := by decide
  have hs03 : s34.sum = 0 := by decide
  have hs11 : s55.sum = 25600 * 11560 := by decide
  have hs12 : s47.sum = 25600 * 20400 := by decide
  have hs13 : s37.sum = 0 := by decide
  have hs22 : s54.sum = 25600 * 9000 := by decide
  have hs23 : s39.sum = 0 := by decide
  have hs33 : s49.sum = 0 := by decide
  rw [hs00, hs01, hs02, hs03, hs11, hs12, hs13, hs22, hs23, hs33, he0, he1, he2]
  ring

-- Part C: Step 2 -- A0 (p + r) mod p^2 for r = 0..7

private def fallPoly (m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | i + 1 =>
    let ab := fallPoly m i
    (ab.1 * ((m : ℤ) - (i : ℤ)), ab.2 * ((m : ℤ) - (i : ℤ)) + ab.1)

private def fallPoly2 (m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | i + 1 =>
    let ab := fallPoly2 m i
    (ab.1 * ((m : ℤ) - (i : ℤ)), ab.2 * ((m : ℤ) - (i : ℤ)) + 2 * ab.1)

private lemma descFactorial_add_p (p m i : ℕ) (hi : i ≤ m) :
    (((p + m).descFactorial i : ℕ) : ZMod (p ^ 2)) =
      ((fallPoly m i).1 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((fallPoly m i).2 : ZMod (p ^ 2)) := by
  induction i with
  | zero => simp [fallPoly]
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega)]
    have hsub : ((p + m - k : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) + (((m : ℤ) - (k : ℤ) : ℤ) : ZMod (p ^ 2)) := by
      have hZ : ((p + m - k : ℕ) : ℤ) = (p : ℤ) + ((m : ℤ) - (k : ℤ)) := by omega
      have := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hZ
      simpa using this
    rw [hsub]
    simp only [fallPoly, Int.cast_add, Int.cast_mul]
    have hp2 := zmod_p_sq_zero p
    linear_combination ((fallPoly m k).2 : ZMod (p ^ 2)) * hp2

private lemma descFactorial_add_2p (p m i : ℕ) (hi : i ≤ m) :
    (((2 * p + m).descFactorial i : ℕ) : ZMod (p ^ 2)) =
      ((fallPoly2 m i).1 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((fallPoly2 m i).2 : ZMod (p ^ 2)) := by
  induction i with
  | zero => simp [fallPoly2]
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega)]
    have hsub : ((2 * p + m - k : ℕ) : ZMod (p ^ 2)) =
        2 * (p : ZMod (p ^ 2)) + (((m : ℤ) - (k : ℤ) : ℤ) : ZMod (p ^ 2)) := by
      have hZ : ((2 * p + m - k : ℕ) : ℤ) = 2 * (p : ℤ) + ((m : ℤ) - (k : ℤ)) := by omega
      have := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hZ
      simpa using this
    rw [hsub]
    simp only [fallPoly2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have hp2 := zmod_p_sq_zero p
    linear_combination (2 * ((fallPoly2 m k).2 : ZMod (p ^ 2))) * hp2

private lemma choose_middle_sq_zero {p r k : ℕ} (hp : p.Prime) (hr : r < k) (hkp : k < p) :
    (((p + r).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (((p + r).choose k : ℕ) : ZMod p) = 0 := by
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := p + r) (k := k)
    have hZ := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hl
    have h1 : (p + r) % p = r := by
      rw [show p + r = p * 1 + r by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : k % p = k := Nat.mod_eq_of_lt hkp
    rw [h1, h2, Nat.choose_eq_zero_of_lt hr] at hZ
    simpa using hZ
  have hdvd : p ∣ (p + r).choose k := (ZMod.natCast_eq_zero_iff _ p).mp hmod
  obtain ⟨c, hc⟩ := hdvd
  have hsq : p ^ 2 ∣ ((p + r).choose k) ^ 2 := ⟨c ^ 2, by rw [hc]; ring⟩
  have hz : ((((p + r).choose k) ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hsq
  simpa [Nat.cast_pow] using hz

private lemma choose_2p_p (p : ℕ) (hp : p.Prime) :
    (((2 * p).choose p : ℕ) : ZMod (p ^ 2)) = 2 := by
  have h1 := s33 p p p (le_refl p)
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) h1
  simp only [show p + p = 2 * p by ring, Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h2
  rw [h2]
  have hp1 : 1 ≤ p := hp.one_le
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  rw [show range p = range ((p - 1) + 1) by congr 1; omega, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hmid : ∑ k ∈ range (p - 1),
      ((p.choose (k + 1) : ℕ) : ZMod (p ^ 2)) * ((p.choose (k + 1) : ℕ) : ZMod (p ^ 2)) = 0 := by
    apply sum_eq_zero; intro k hk; rw [mem_range] at hk
    have hd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
    obtain ⟨c, hc⟩ := hd
    have hsq : p ^ 2 ∣ p.choose (k + 1) * p.choose (k + 1) := ⟨c * c, by rw [hc]; ring⟩
    have hz : ((p.choose (k + 1) * p.choose (k + 1) : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hsq
    simpa [Nat.cast_mul] using hz
  rw [hmid]; ring

private lemma descFactorial_mul_fact (a b : ℕ) :
    (a + b).descFactorial b * a.factorial = (a + b).factorial := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.succ_descFactorial_succ, mul_assoc, ih, Nat.factorial_succ]

private lemma choose_2p_id (p i0 j0 : ℕ) :
    (2 * p + i0 + j0).choose (p + i0) * (p + i0).descFactorial i0 * (p + j0).descFactorial j0 =
      (2 * p).choose p * (2 * p + i0 + j0).descFactorial (i0 + j0) := by
  have hpos : p.factorial * p.factorial * (2 * p).factorial ≠ 0 := by
    have := Nat.factorial_ne_zero p
    have := Nat.factorial_ne_zero (2 * p)
    positivity
  apply mul_right_cancel₀ hpos
  have h1 := descFactorial_mul_fact p i0
  have h2 := descFactorial_mul_fact p j0
  have h3 := descFactorial_mul_fact (2 * p) (i0 + j0)
  rw [show 2 * p + (i0 + j0) = 2 * p + i0 + j0 by omega] at h3
  have h4 := Nat.choose_mul_factorial_mul_factorial (show p + i0 ≤ 2 * p + i0 + j0 by omega)
  rw [show 2 * p + i0 + j0 - (p + i0) = p + j0 by omega] at h4
  have h5 := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2 * p by omega)
  rw [show 2 * p - p = p by omega] at h5
  calc
    (2 * p + i0 + j0).choose (p + i0) * (p + i0).descFactorial i0 * (p + j0).descFactorial j0 *
        (p.factorial * p.factorial * (2 * p).factorial)
      = (2 * p + i0 + j0).choose (p + i0) * ((p + i0).descFactorial i0 * p.factorial) *
          ((p + j0).descFactorial j0 * p.factorial) * (2 * p).factorial := by ring
    _ = ((2 * p + i0 + j0).choose (p + i0) * (p + i0).factorial * (p + j0).factorial) * (2 * p).factorial := by
        rw [h1, h2]
    _ = (2 * p + i0 + j0).factorial * (2 * p).factorial := by rw [h4]
    _ = (2 * p).factorial * (2 * p + i0 + j0).factorial := by ring
    _ = ((2 * p).choose p * p.factorial * p.factorial) * ((2 * p + i0 + j0).descFactorial (i0 + j0) * (2 * p).factorial) := by
        rw [h5, h3]
    _ = (2 * p).choose p * (2 * p + i0 + j0).descFactorial (i0 + j0) *
          (p.factorial * p.factorial * (2 * p).factorial) := by ring

private def mul2Z (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

private def binomPR420 (r i : ℕ) : ℤ × ℤ :=
  let f := fallPoly r i
  let d := (i.factorial : ℤ)
  (420 * f.1 / d, 420 * f.2 / d)

private def binomIJ420 (i1 i0 j1 j0 : ℕ) : ℤ × ℤ :=
  if i1 == 0 && j1 == 0 then (420 * (((i0 + j0).choose i0 : ℕ) : ℤ), 0)
  else if i1 == 0 && j1 == 1 then binomPR420 (i0 + j0) i0
  else if i1 == 1 && j1 == 0 then binomPR420 (i0 + j0) j0
  else
    let n := fallPoly2 (i0 + j0) (i0 + j0)
    let d := mul2Z (fallPoly i0 i0) (fallPoly j0 j0)
    let a := (420 * 2 * n.1) / d.1
    let b := (420 * 2 * n.2 - a * d.2) / d.1
    (a, b)

private lemma binomPR420_chk :
    (List.range 15).all (fun r =>
      (List.range (min r 7 + 1)).all (fun i =>
        let f := fallPoly r i
        let b := binomPR420 r i
        let d := (i.factorial : ℤ)
        d * b.1 == 420 * f.1 && d * b.2 == 420 * f.2)) = true := by decide

private lemma binomIJ420_chk :
    (List.range 8).all (fun i0 =>
      (List.range 8).all (fun j0 =>
        let n := fallPoly2 (i0 + j0) (i0 + j0)
        let d := mul2Z (fallPoly i0 i0) (fallPoly j0 j0)
        let b := binomIJ420 1 i0 1 j0
        d.1 == ((i0.factorial * j0.factorial : ℕ) : ℤ) &&
        b.1 * d.1 == 420 * 2 * n.1 &&
        b.1 * d.2 + b.2 * d.1 == 420 * 2 * n.2)) = true := by decide

private lemma binomPR420_eq (p r i : ℕ) (hp : p.Prime) (h11 : 11 ≤ p)
    (hr : r < 15) (hi : i ≤ r) (hi7 : i ≤ 7) :
    (420 : ZMod (p ^ 2)) * (((p + r).choose i : ℕ) : ZMod (p ^ 2)) =
      ((binomPR420 r i).1 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((binomPR420 r i).2 : ZMod (p ^ 2)) := by
  apply cancel_zmod_sq (coprime_fact hp (by omega : i < p))
  have hchk := List.all_eq_true.mp binomPR420_chk r (List.mem_range.mpr hr)
  have hchk2 := List.all_eq_true.mp hchk i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk2
  have hdesc : i.factorial * (p + r).choose i = (p + r).descFactorial i :=
    (Nat.descFactorial_eq_factorial_mul_choose (p + r) i).symm
  have hL : (i.factorial : ZMod (p ^ 2)) * ((420 : ZMod (p ^ 2)) * (((p + r).choose i : ℕ) : ZMod (p ^ 2))) =
      (420 : ZMod (p ^ 2)) * (((p + r).descFactorial i : ℕ) : ZMod (p ^ 2)) := by
    rw [← mul_assoc, mul_comm (i.factorial : ZMod (p ^ 2)) 420, mul_assoc, ← Nat.cast_mul, hdesc]
  rw [hL, descFactorial_add_p p r i hi]
  have h1 : (((i.factorial : ℤ) * (binomPR420 r i).1 : ℤ) : ZMod (p ^ 2)) =
      ((420 * (fallPoly r i).1 : ℤ) : ZMod (p ^ 2)) := congrArg Int.cast hchk2.1
  have h2 : (((i.factorial : ℤ) * (binomPR420 r i).2 : ℤ) : ZMod (p ^ 2)) =
      ((420 * (fallPoly r i).2 : ℤ) : ZMod (p ^ 2)) := congrArg Int.cast hchk2.2
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h1 h2
  linear_combination -h1 - (p : ZMod (p ^ 2)) * h2

private lemma binomIJ420_eq (p i1 i0 j1 j0 : ℕ) (hp : p.Prime) (h11 : 11 ≤ p)
    (hi1 : i1 < 2) (hj1 : j1 < 2) (hi0 : i0 ≤ 7) (hj0 : j0 ≤ 7) :
    (420 : ZMod (p ^ 2)) * ((((p * (i1 + j1) + (i0 + j0)).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2))) =
      ((binomIJ420 i1 i0 j1 j0).1 : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * ((binomIJ420 i1 i0 j1 j0).2 : ZMod (p ^ 2)) := by
  interval_cases i1 <;> interval_cases j1
  · simp [binomIJ420]
  · simp only [binomIJ420, beq_self_eq_true, Bool.and_true, ↓reduceIte, zero_add, mul_one, mul_zero]
    exact binomPR420_eq p (i0 + j0) i0 hp h11 (by omega) (by omega) hi0
  · simp only [binomIJ420, beq_self_eq_true, beq_iff_eq, one_ne_zero, Bool.and_true, ↓reduceIte, add_zero, mul_one]
    have hsym : (p + (i0 + j0)).choose (p + i0) = (p + (i0 + j0)).choose j0 := by
      rw [← Nat.choose_symm (show p + i0 ≤ p + (i0 + j0) by omega),
          show p + (i0 + j0) - (p + i0) = j0 by omega]
    rw [hsym]
    exact binomPR420_eq p (i0 + j0) j0 hp h11 (by omega) (by omega) hj0
  · have hchk := List.all_eq_true.mp binomIJ420_chk i0 (List.mem_range.mpr (by omega))
    have hchk2 := List.all_eq_true.mp hchk j0 (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk2
    set d := mul2Z (fallPoly i0 i0) (fallPoly j0 j0)
    have hcop : Nat.Coprime (i0.factorial * j0.factorial) p :=
      (coprime_fact hp (by omega)).mul_left (coprime_fact hp (by omega))
    apply cancel_zmod_sq_lin hchk2.1.1 hcop
    have hd_eq : ((d.1 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (d.2 : ZMod (p ^ 2))) =
        (((p + i0).descFactorial i0 : ℕ) : ZMod (p ^ 2)) *
          (((p + j0).descFactorial j0 : ℕ) : ZMod (p ^ 2)) := by
      rw [descFactorial_add_p p i0 i0 (le_refl i0), descFactorial_add_p p j0 j0 (le_refl j0)]
      simp only [d, mul2Z, Int.cast_add, Int.cast_mul]
      have hp2 := zmod_p_sq_zero p
      linear_combination -((fallPoly i0 i0).2 : ZMod (p ^ 2)) * ((fallPoly j0 j0).2 : ZMod (p ^ 2)) * hp2
    rw [show p * (1 + 1) + (i0 + j0) = 2 * p + i0 + j0 by ring, show p * 1 + i0 = p + i0 by ring]
    have hL : ((d.1 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (d.2 : ZMod (p ^ 2))) *
        ((420 : ZMod (p ^ 2)) * (((2 * p + i0 + j0).choose (p + i0) : ℕ) : ZMod (p ^ 2))) =
        (420 : ZMod (p ^ 2)) * 2 *
          (((fallPoly2 (i0 + j0) (i0 + j0)).1 : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * ((fallPoly2 (i0 + j0) (i0 + j0)).2 : ZMod (p ^ 2))) := by
      rw [hd_eq]
      have hid := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (choose_2p_id p i0 j0)
      simp only [Nat.cast_mul] at hid
      rw [choose_2p_p p hp] at hid
      have hdesc2 := descFactorial_add_2p p (i0 + j0) (i0 + j0) (le_refl _)
      rw [show 2 * p + (i0 + j0) = 2 * p + i0 + j0 by omega] at hdesc2
      rw [hdesc2] at hid
      linear_combination (420 : ZMod (p ^ 2)) * hid
    rw [hL]
    have h1 : (((binomIJ420 1 i0 1 j0).1 * d.1 : ℤ) : ZMod (p ^ 2)) =
        ((420 * 2 * (fallPoly2 (i0 + j0) (i0 + j0)).1 : ℤ) : ZMod (p ^ 2)) := congrArg Int.cast hchk2.1.2
    have h2 : (((binomIJ420 1 i0 1 j0).1 * d.2 + (binomIJ420 1 i0 1 j0).2 * d.1 : ℤ) : ZMod (p ^ 2)) =
        ((420 * 2 * (fallPoly2 (i0 + j0) (i0 + j0)).2 : ℤ) : ZMod (p ^ 2)) := congrArg Int.cast hchk2.2
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h1 h2
    have hp2 := zmod_p_sq_zero p
    linear_combination -h1 - (p : ZMod (p ^ 2)) * h2 -
      ((binomIJ420 1 i0 1 j0).2 : ZMod (p ^ 2)) * (d.2 : ZMod (p ^ 2)) * hp2

private abbrev R3 := ℤ × ℤ × ℤ
private def add3 (x y : R3) : R3 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
private def mul3 (x y : R3) : R3 :=
  (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2 + x.2.2 * y.1)
private def sum3 : List R3 → R3
  | [] => (0, 0, 0)
  | x :: xs => add3 x (sum3 xs)
private def pow2_3 : ℕ → ℕ → R3
  | 0, s0 => ((2 : ℤ) ^ s0, 0, 0)
  | k + 1, s0 => mul3 (2, 0, 1) (pow2_3 k s0)

private def eval3 (p : ℕ) (q2 : ℤ) (x : R3) : ZMod (p ^ 2) :=
  (x.1 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (x.2.1 : ZMod (p ^ 2)) +
    (p : ZMod (p ^ 2)) * (q2 : ZMod (p ^ 2)) * (x.2.2 : ZMod (p ^ 2))

private lemma eval3_add (p : ℕ) (q2 : ℤ) (x y : R3) :
    eval3 p q2 (add3 x y) = eval3 p q2 x + eval3 p q2 y := by
  simp only [eval3, add3, Int.cast_add]; ring

private lemma eval3_mul (p : ℕ) (q2 : ℤ) (x y : R3) :
    eval3 p q2 (mul3 x y) = eval3 p q2 x * eval3 p q2 y := by
  simp only [eval3, mul3, Int.cast_add, Int.cast_mul]
  have hp2 := zmod_p_sq_zero p
  linear_combination -(((x.2.1 : ZMod (p ^ 2)) + (q2 : ZMod (p ^ 2)) * (x.2.2 : ZMod (p ^ 2))) *
    ((y.2.1 : ZMod (p ^ 2)) + (q2 : ZMod (p ^ 2)) * (y.2.2 : ZMod (p ^ 2)))) * hp2

private lemma eval3_sum (p : ℕ) (q2 : ℤ) (xs : List R3) :
    eval3 p q2 (sum3 xs) = (xs.map (eval3 p q2)).sum := by
  induction xs with
  | nil => simp [sum3, eval3]
  | cons x xs ih => simp [sum3, eval3_add, ih]

private lemma list_sum_range_eq {R : Type} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private lemma pow2_mod_p2 (p : ℕ) (hp : p.Prime) (s1 s0 : ℕ) :
    let q2 : ℤ := ((2 : ℤ) ^ p - 2) / (p : ℤ)
    (2 : ZMod (p ^ 2)) ^ (p * s1 + s0) = eval3 p q2 (pow2_3 s1 s0) := by
  intro q2
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : (p : ℤ) ∣ (2 : ℤ) ^ p - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card (2 : ZMod p), sub_self]
  have h2pZ : (2 : ℤ) ^ p = 2 + (p : ℤ) * q2 := by
    have := Int.mul_ediv_cancel' hdvd
    linarith
  have h2p : (2 : ZMod (p ^ 2)) ^ p = eval3 p q2 (2, 0, 1) := by
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) h2pZ
    simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h
    simp only [eval3, Int.cast_ofNat, Int.cast_zero, Int.cast_one, mul_zero, add_zero, mul_one]
    exact h
  induction s1 with
  | zero =>
    simp [pow2_3, eval3]
  | succ k ih =>
    rw [show p * (k + 1) + s0 = p + (p * k + s0) by ring, pow_add, h2p, ih, ← eval3_mul]
    rfl

private def sumA420 (r : ℕ) : R3 :=
  sum3 ((List.range 2).map fun i1 =>
    sum3 ((List.range (r + 1)).map fun i0 =>
      let ci := if i1 == 0 then binomPR420 r i0 else binomPR420 r (r - i0)
      let ci2 := mul3 (ci.1, ci.2, 0) (ci.1, ci.2, 0)
      sum3 ((List.range 2).map fun j1 =>
        sum3 ((List.range (r + 1)).map fun j0 =>
          let cj := if j1 == 0 then binomPR420 r j0 else binomPR420 r (r - j0)
          let cj2 := mul3 (cj.1, cj.2, 0) (cj.1, cj.2, 0)
          let bij := binomIJ420 i1 i0 j1 j0
          mul3 (mul3 ci2 cj2) (mul3 (bij.1, bij.2, 0) (pow2_3 (i1 + j1) (i0 + j0)))))))

private def A21_table : List R3 := [
  (273, 0, 210),
  (3549, 7560, 2730),
  (120393, 320460, 92610),
  (5631717, 16154292, 4332090),
  (305585553, 909587238, 235065810),
  (18049671549, 54930574230, 13884362730),
  (1126460399337, 3479325227882, 866507999490),
  (73072886723109, 228107734383482, 56209912863930)
]

private lemma sumA420_chk :
    (List.range 8).all (fun r =>
      let s := sumA420 r
      let t := A21_table.getD r (0, 0, 0)
      s.1 == 622339200000 * t.1 &&
      s.2.1 == 622339200000 * t.2.1 &&
      s.2.2 == 622339200000 * t.2.2) = true := by decide

private lemma split_sum_ends {R : Type} [AddCommMonoid R] (p r : ℕ) (hr : r + 1 ≤ p)
    (f : ℕ → R) (hmid : ∀ k, r < k → k < p → f k = 0) :
    ∑ k ∈ range (p + r + 1), f k = ∑ b ∈ range 2, ∑ k0 ∈ range (r + 1), f (p * b + k0) := by
  have hlen : p + r + 1 = (r + 1) + (p - (r + 1)) + (r + 1) := by omega
  rw [hlen, sum_range_add, sum_range_add]
  have hz : ∑ x ∈ range (p - (r + 1)), f (r + 1 + x) = 0 := by
    apply sum_eq_zero; intro x hx; rw [mem_range] at hx
    exact hmid (r + 1 + x) (by omega) (by omega)
  rw [hz, add_zero]
  conv_rhs => rw [show (2 : ℕ) = 1 + 1 by rfl, sum_range_succ, range_one, sum_singleton]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  apply sum_congr rfl; intro x _
  rw [show r + 1 + (p - (r + 1)) + x = p + x by omega]

private lemma A0_add_p_mod_p2 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (r : ℕ) (hr : r < 8) :
    let q2 : ℤ := ((2 : ℤ) ^ p - 2) / (p : ℤ)
    (21 : ZMod (p ^ 2)) * (A0 (p + r) : ZMod (p ^ 2)) =
      eval3 p q2 (A21_table.getD r (0, 0, 0)) := by
  intro q2
  have ⟨hc2, hc3, hc5, hc7⟩ := coprime_smooth hp h11
  have hcop_scale : Nat.Coprime 622339200000 p := by
    rw [show (622339200000 : ℕ) = 2 ^ 10 * 3 ^ 4 * 5 ^ 5 * 7 ^ 4 by norm_num]
    exact (((hc2.pow_left 10).mul_left (hc3.pow_left 4)).mul_left (hc5.pow_left 5)).mul_left (hc7.pow_left 4)
  apply cancel_zmod_sq hcop_scale
  have hscale : ((622339200000 : ℕ) : ZMod (p ^ 2)) * (21 : ZMod (p ^ 2)) = (420 : ZMod (p ^ 2)) ^ 5 := by
    norm_num
  rw [← mul_assoc, hscale]
  have hA : (A0 (p + r) : ZMod (p ^ 2)) =
      ∑ i ∈ range (p + r + 1), ∑ j ∈ range (p + r + 1),
        (((p + r).choose i : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((p + r).choose j : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((i + j).choose i : ℕ) : ZMod (p ^ 2)) *
        (2 : ZMod (p ^ 2)) ^ (i + j) := by
    unfold A0 OMA.S_mo_491655.a
    push_cast
    rfl
  rw [hA]
  have hsplit_i := split_sum_ends p r (by omega) (fun i =>
    ∑ j ∈ range (p + r + 1),
      (((p + r).choose i : ℕ) : ZMod (p ^ 2)) ^ 2 *
      (((p + r).choose j : ℕ) : ZMod (p ^ 2)) ^ 2 *
      (((i + j).choose i : ℕ) : ZMod (p ^ 2)) *
      (2 : ZMod (p ^ 2)) ^ (i + j)) (by
        intro i hi1 hi2
        apply sum_eq_zero; intro j _
        rw [choose_middle_sq_zero hp hi1 hi2]; ring)
  rw [hsplit_i]
  have hsplit_j : ∀ i1 ∈ range 2, ∀ i0 ∈ range (r + 1),
      ∑ j ∈ range (p + r + 1),
        (((p + r).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((p + r).choose j : ℕ) : ZMod (p ^ 2)) ^ 2 *
        ((((p * i1 + i0) + j).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) *
        (2 : ZMod (p ^ 2)) ^ ((p * i1 + i0) + j) =
      ∑ j1 ∈ range 2, ∑ j0 ∈ range (r + 1),
        (((p + r).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((p + r).choose (p * j1 + j0) : ℕ) : ZMod (p ^ 2)) ^ 2 *
        ((((p * i1 + i0) + (p * j1 + j0)).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) *
        (2 : ZMod (p ^ 2)) ^ ((p * i1 + i0) + (p * j1 + j0)) := by
    intro i1 _ i0 _
    exact split_sum_ends p r (by omega) _ (by
      intro j hj1 hj2
      rw [choose_middle_sq_zero hp hj1 hj2]; ring)
  have hLHS : (420 : ZMod (p ^ 2)) ^ 5 *
      ∑ i1 ∈ range 2, ∑ i0 ∈ range (r + 1),
        ∑ j ∈ range (p + r + 1),
          (((p + r).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) ^ 2 *
          (((p + r).choose j : ℕ) : ZMod (p ^ 2)) ^ 2 *
          ((((p * i1 + i0) + j).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) *
          (2 : ZMod (p ^ 2)) ^ ((p * i1 + i0) + j) =
      eval3 p q2 (sumA420 r) := by
    have h4 : ∑ i1 ∈ range 2, ∑ i0 ∈ range (r + 1),
        ∑ j ∈ range (p + r + 1),
          (((p + r).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) ^ 2 *
          (((p + r).choose j : ℕ) : ZMod (p ^ 2)) ^ 2 *
          ((((p * i1 + i0) + j).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) *
          (2 : ZMod (p ^ 2)) ^ ((p * i1 + i0) + j) =
      ∑ i1 ∈ range 2, ∑ i0 ∈ range (r + 1), ∑ j1 ∈ range 2, ∑ j0 ∈ range (r + 1),
          (((p + r).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) ^ 2 *
          (((p + r).choose (p * j1 + j0) : ℕ) : ZMod (p ^ 2)) ^ 2 *
          ((((p * i1 + i0) + (p * j1 + j0)).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) *
          (2 : ZMod (p ^ 2)) ^ ((p * i1 + i0) + (p * j1 + j0)) := by
      apply sum_congr rfl; intro i1 hi1
      apply sum_congr rfl; intro i0 hi0
      exact hsplit_j i1 hi1 i0 hi0
    rw [h4, mul_sum]
    dsimp only [sumA420]
    rw [eval3_sum, List.map_map, list_sum_range_eq]
    apply sum_congr rfl; intro i1 hi1; rw [mem_range] at hi1
    rw [mul_sum]; dsimp only [Function.comp_apply]
    rw [eval3_sum, List.map_map, list_sum_range_eq]
    apply sum_congr rfl; intro i0 hi0; rw [mem_range] at hi0
    rw [mul_sum]; dsimp only [Function.comp_apply]
    rw [eval3_sum, List.map_map, list_sum_range_eq]
    apply sum_congr rfl; intro j1 hj1; rw [mem_range] at hj1
    rw [mul_sum]; dsimp only [Function.comp_apply]
    rw [eval3_sum, List.map_map, list_sum_range_eq]
    apply sum_congr rfl; intro j0 hj0; rw [mem_range] at hj0
    dsimp only [Function.comp_apply]
    have hci : (420 : ZMod (p ^ 2)) * (((p + r).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) =
        eval3 p q2 (let c := if i1 == 0 then binomPR420 r i0 else binomPR420 r (r - i0); (c.1, c.2, 0)) := by
      have h0 := binomPR420_eq p r i0 hp h11 (by omega) (by omega) (by omega)
      have h1 := binomPR420_eq p r (r - i0) hp h11 (by omega) (by omega) (by omega)
      interval_cases i1
      · simp only [beq_self_eq_true, ↓reduceIte, mul_zero, zero_add, eval3, Int.cast_zero, mul_zero, add_zero]
        exact h0
      · simp only [beq_iff_eq, one_ne_zero, ↓reduceIte, mul_one, eval3, Int.cast_zero, mul_zero, add_zero]
        have hsym : (p + r).choose (p + i0) = (p + r).choose (r - i0) := by
          rw [← Nat.choose_symm (by omega : p + i0 ≤ p + r), show p + r - (p + i0) = r - i0 by omega]
        rw [hsym]; exact h1
    have hcj : (420 : ZMod (p ^ 2)) * (((p + r).choose (p * j1 + j0) : ℕ) : ZMod (p ^ 2)) =
        eval3 p q2 (let c := if j1 == 0 then binomPR420 r j0 else binomPR420 r (r - j0); (c.1, c.2, 0)) := by
      have h0 := binomPR420_eq p r j0 hp h11 (by omega) (by omega) (by omega)
      have h1 := binomPR420_eq p r (r - j0) hp h11 (by omega) (by omega) (by omega)
      interval_cases j1
      · simp only [beq_self_eq_true, ↓reduceIte, mul_zero, zero_add, eval3, Int.cast_zero, mul_zero, add_zero]
        exact h0
      · simp only [beq_iff_eq, one_ne_zero, ↓reduceIte, mul_one, eval3, Int.cast_zero, mul_zero, add_zero]
        have hsym : (p + r).choose (p + j0) = (p + r).choose (r - j0) := by
          rw [← Nat.choose_symm (by omega : p + j0 ≤ p + r), show p + r - (p + j0) = r - j0 by omega]
        rw [hsym]; exact h1
    have hbij : (420 : ZMod (p ^ 2)) *
        ((((p * i1 + i0) + (p * j1 + j0)).choose (p * i1 + i0) : ℕ) : ZMod (p ^ 2)) =
        eval3 p q2 ((binomIJ420 i1 i0 j1 j0).1, (binomIJ420 i1 i0 j1 j0).2, 0) := by
      rw [show (p * i1 + i0) + (p * j1 + j0) = p * (i1 + j1) + (i0 + j0) by ring]
      simp only [eval3, Int.cast_zero, mul_zero, add_zero]
      exact binomIJ420_eq p i1 i0 j1 j0 hp h11 hi1 hj1 (by omega) (by omega)
    have hpw : (2 : ZMod (p ^ 2)) ^ ((p * i1 + i0) + (p * j1 + j0)) =
        eval3 p q2 (pow2_3 (i1 + j1) (i0 + j0)) := by
      rw [show (p * i1 + i0) + (p * j1 + j0) = p * (i1 + j1) + (i0 + j0) by ring]
      exact pow2_mod_p2 p hp (i1 + j1) (i0 + j0)
    simp only [eval3_mul]
    rw [← hci, ← hcj, ← hbij, ← hpw]
    ring
  rw [hLHS]
  have hchk := List.all_eq_true.mp sumA420_chk r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  simp only [eval3, hchk.1.1, hchk.1.2, hchk.2, Int.cast_mul, Int.cast_ofNat]
  ring

-- Part D: Step 3 -- p^2 ∣ coeff m (L_ps YpZ) for all m, and p^2 ∣ (QPZ p).coeff (p + 2)

private def Pj3 (j r : ℕ) : R3 :=
  let n : R3 := ((r : ℤ), 1, 0)
  let n2 := mul3 n n
  let n3 := mul3 n2 n
  let n4 := mul3 n3 n
  let sc (c : ℤ) (x : R3) : R3 := (c * x.1, c * x.2.1, c * x.2.2)
  add3 (s71.getD j 0, 0, 0)
    (add3 (sc (s74.getD j 0) n)
      (add3 (sc (s66.getD j 0) n2)
        (add3 (sc (s64.getD j 0) n3) (sc (s31.getD j 0) n4))))

private def checkL3 (k : ℕ) : R3 :=
  sum3 ((List.range (k + 1)).map fun j =>
    mul3 (Pj3 j (k - j)) (A21_table.getD (k - j) (0, 0, 0)))

private lemma checkL3_zero :
    (List.range 8).all (fun k =>
      let v := checkL3 k
      v.1 == 0 && v.2.1 == 0 && v.2.2 == 0) = true := by decide

private def Q_list : List (s1 × ℕ × ℕ) :=
  [(s58, 0, 0), (s45, 0, 1), (s48, 0, 2), (s34, 0, 3),
   (s55, 1, 1), (s47, 1, 2), (s37, 1, 3),
   (s54, 2, 2), (s39, 2, 3), (s49, 3, 3)]

private def pow3 (x : R3) : ℕ → R3
  | 0 => (1, 0, 0)
  | k + 1 => mul3 x (pow3 x k)

private def checkQ2 : R3 :=
  let A_sm : List ℤ := [1, 13, 441]
  sum3 (Q_list.map fun t =>
    let poly := t.1
    let a := t.2.1
    let b := t.2.2
    sum3 ((List.range 3).map fun d =>
      sum3 ((List.range (3 - d)).map fun r =>
        let s := 2 - d - r
        let coeff_d := poly.getD d 0
        let As := A_sm.getD s 0
        let npr : R3 := ((r : ℤ), 1, 0)
        let ns : R3 := ((s : ℤ), 0, 0)
        let pr_sum := add3 (mul3 (pow3 npr a) (pow3 ns b)) (mul3 (pow3 ns a) (pow3 npr b))
        mul3 (coeff_d * As, 0, 0) (mul3 pr_sum (A21_table.getD r (0, 0, 0))))))

private lemma checkQ2_zero :
    checkQ2.1 == 0 && checkQ2.2.1 == 0 && checkQ2.2.2 == 0 := by decide

private lemma list_mul_sum {R : Type} [Semiring R] (c : R) (xs : List R) :
    c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma eval3_pow (p : ℕ) (q2 : ℤ) (x : R3) (k : ℕ) :
    eval3 p q2 (pow3 x k) = (eval3 p q2 x) ^ k := by
  induction k with
  | zero => simp [pow3, eval3]
  | succ m ih => rw [pow3, eval3_mul, ih]; ring

private lemma eval3_Pj3 (p : ℕ) (q2 : ℤ) (j r : ℕ) :
    eval3 p q2 (Pj3 j r) =
      (s71.getD j 0 : ZMod (p ^ 2)) +
      (s74.getD j 0 : ZMod (p ^ 2)) * ((p + r : ℕ) : ZMod (p ^ 2)) +
      (s66.getD j 0 : ZMod (p ^ 2)) * ((p + r : ℕ) : ZMod (p ^ 2)) ^ 2 +
      (s64.getD j 0 : ZMod (p ^ 2)) * ((p + r : ℕ) : ZMod (p ^ 2)) ^ 3 +
      (s31.getD j 0 : ZMod (p ^ 2)) * ((p + r : ℕ) : ZMod (p ^ 2)) ^ 4 := by
  have hn : eval3 p q2 ((r : ℤ), 1, 0) = ((p + r : ℕ) : ZMod (p ^ 2)) := by
    simp only [eval3, Int.cast_natCast, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]
    push_cast; ring
  have hsc : ∀ (c a b d : ℤ), eval3 p q2 (c * a, c * b, c * d) = (c : ZMod (p ^ 2)) * eval3 p q2 (a, b, d) := by
    intro c a b d; simp only [eval3, Int.cast_mul]; ring
  dsimp only [Pj3]
  rw [eval3_add, eval3_add, eval3_add, eval3_add, hsc, hsc, hsc, hsc,
      eval3_mul, eval3_mul, eval3_mul, eval3_mul, eval3_mul, eval3_mul, hn]
  simp only [eval3, Int.cast_zero, mul_zero, add_zero]
  ring

private lemma coeff_L_YpZ_dvd_p2 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (m : ℕ) :
    (p : ℤ) ^ 2 ∣ PowerSeries.coeff m (L_ps ((YpZ p : Pl ℤ) : PS ℤ)) := by
  by_cases hlt : m < p
  · rw [coeff_lt_L_YpZ p hlt]; exact dvd_zero _
  · by_cases hgt : p + 7 < m
    · rw [coeff_gt_L_YpZ p hp.one_le hgt]; exact dvd_zero _
    · set k := m - p with hk_def
      have hm_eq : m = p + k := by omega
      have hk8 : k < 8 := by omega
      rw [hm_eq]
      let tail : PS ℤ := PowerSeries.mk fun n => if p ≤ n then A0 n else 0
      have hsplit : y_ps = ((YpZ p : Pl ℤ) : PS ℤ) + tail := by
        ext n
        rw [map_add, y_ps, PowerSeries.coeff_mk, YpZ_coeff, PowerSeries.coeff_mk]
        by_cases h : n < p
        · simp [h, show ¬ (p ≤ n) by omega]
        · simp [h, show p ≤ n by omega]
      have hL_add : L_ps y_ps = L_ps ((YpZ p : Pl ℤ) : PS ℤ) + L_ps tail := by
        rw [hsplit]
        simp only [L_ps, map_add, mul_add]
        ring
      have hneg : PowerSeries.coeff (p + k) (L_ps ((YpZ p : Pl ℤ) : PS ℤ)) =
          - PowerSeries.coeff (p + k) (L_ps tail) := by
        have h0 := congrArg (PowerSeries.coeff (p + k)) hL_add
        rw [s77, map_zero, map_add] at h0
        linarith
      rw [hneg, dvd_neg]
      have hterm : ∀ (c : s1) (a : ℕ),
          PowerSeries.coeff (p + k) ((s0 c : PS ℤ) * thPS^[a] tail) =
            ∑ j ∈ range (k + 1), c.getD j 0 * (((p + (k - j) : ℕ) : ℤ) ^ a * A0 (p + (k - j))) := by
        intro c a
        rw [s9]
        have hlen : p + k + 1 = (k + 1) + p := by omega
        rw [hlen, sum_range_add]
        have hzero : ∑ x ∈ range p, PowerSeries.coeff (k + 1 + x) (s0 c : PS ℤ) *
            PowerSeries.coeff (p + k - (k + 1 + x)) (thPS^[a] tail) = 0 := by
          apply sum_eq_zero; intro x hx; rw [mem_range] at hx
          rw [coeff_thPS_iter, PowerSeries.coeff_mk, if_neg (by omega), mul_zero, mul_zero]
        rw [hzero, add_zero]
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        rw [s10, Int.cast_id, coeff_thPS_iter, PowerSeries.coeff_mk, if_pos (by omega),
            show p + k - j = p + (k - j) by omega]
      have hL_tail : PowerSeries.coeff (p + k) (L_ps tail) =
          ∑ j ∈ range (k + 1),
            (s71.getD j 0 + s74.getD j 0 * ((p + (k - j) : ℕ) : ℤ) +
             s66.getD j 0 * ((p + (k - j) : ℕ) : ℤ) ^ 2 +
             s64.getD j 0 * ((p + (k - j) : ℕ) : ℤ) ^ 3 +
             s31.getD j 0 * ((p + (k - j) : ℕ) : ℤ) ^ 4) * A0 (p + (k - j)) := by
        have ht0 := hterm s71 0
        have ht1 := hterm s74 1
        have ht2 := hterm s66 2
        have ht3 := hterm s64 3
        have ht4 := hterm s31 4
        simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq, pow_zero, one_mul, pow_one] at ht0 ht1 ht2 ht3 ht4
        simp only [L_ps, map_add, ht0, ht1, ht2, ht3, ht4, ← sum_add_distrib]
        apply sum_congr rfl; intro j _; ring
      rw [hL_tail]
      have hcast_dvd : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; rfl
      rw [← hcast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have ⟨_, hc3, _, hc7⟩ := coprime_smooth hp h11
      apply cancel_zmod_sq (show Nat.Coprime 21 p by rw [show (21 : ℕ) = 3 * 7 by rfl]; exact hc3.mul_left hc7)
      rw [mul_zero]
      let q2 : ℤ := ((2 : ℤ) ^ p - 2) / (p : ℤ)
      have hsum : ((21 : ℕ) : ZMod (p ^ 2)) *
          ((∑ j ∈ range (k + 1),
            (s71.getD j 0 + s74.getD j 0 * ((p + (k - j) : ℕ) : ℤ) +
             s66.getD j 0 * ((p + (k - j) : ℕ) : ℤ) ^ 2 +
             s64.getD j 0 * ((p + (k - j) : ℕ) : ℤ) ^ 3 +
             s31.getD j 0 * ((p + (k - j) : ℕ) : ℤ) ^ 4) * A0 (p + (k - j)) : ℤ) : ZMod (p ^ 2)) =
          eval3 p q2 (checkL3 k) := by
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Nat.cast_ofNat]
        rw [mul_sum]
        dsimp only [checkL3]
        rw [eval3_sum, List.map_map, list_sum_range_eq]
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        dsimp only [Function.comp_apply]
        rw [eval3_mul, eval3_Pj3, ← A0_add_p_mod_p2 p hp h11 (k - j) (by omega)]
        ring
      rw [hsum]
      have hchk := List.all_eq_true.mp checkL3_zero k (List.mem_range.mpr hk8)
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      simp [eval3, hchk.1.1, hchk.1.2, hchk.2]

private lemma QPZ_coeff_p_add_2_dvd_p2 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    (p : ℤ) ^ 2 ∣ (QPZ p).coeff (p + 2) := by
  rw [← Polynomial.coeff_coe, QPZ_coe]
  let yp : PS ℤ := ((YpZ p : Pl ℤ) : PS ℤ)
  let tail : PS ℤ := PowerSeries.mk fun n => if p ≤ n then A0 n else 0
  have hsplit : y_ps = yp + tail := by
    ext n
    rw [map_add, y_ps, PowerSeries.coeff_mk, YpZ_coeff, PowerSeries.coeff_mk]
    by_cases h : n < p
    · simp [h, show ¬ (p ≤ n) by omega]
    · simp [h, show p ≤ n by omega]
  have htail_tail : ∀ (c : s1) (a b : ℕ),
      PowerSeries.coeff (p + 2) ((s0 c : PS ℤ) * thPS^[a] tail * thPS^[b] tail) = 0 := by
    intro c a b
    rw [mul_assoc, s9]
    apply sum_eq_zero; intro x hx; rw [mem_range] at hx
    rw [s9]
    have hz : ∑ y ∈ range (p + 2 - x + 1),
        PowerSeries.coeff y (thPS^[a] tail) * PowerSeries.coeff (p + 2 - x - y) (thPS^[b] tail) = 0 := by
      apply sum_eq_zero; intro y hy; rw [mem_range] at hy
      by_cases hyp : p ≤ y
      · have : ¬ (p ≤ p + 2 - x - y) := by omega
        rw [coeff_thPS_iter b, PowerSeries.coeff_mk, if_neg this, mul_zero, mul_zero]
      · rw [coeff_thPS_iter a, PowerSeries.coeff_mk, if_neg hyp, mul_zero, zero_mul]
    rw [hz, mul_zero]
  have hcross1 : ∀ (c : s1) (a b : ℕ),
      PowerSeries.coeff (p + 2) ((s0 c : PS ℤ) * thPS^[a] tail * thPS^[b] yp) =
        ∑ d ∈ range 3, ∑ r ∈ range (3 - d),
          c.getD d 0 * A0 (2 - d - r) *
            (((p + r : ℕ) : ℤ) ^ a * ((2 - d - r : ℕ) : ℤ) ^ b) * A0 (p + r) := by
    intro c a b
    rw [mul_assoc, s9]
    rw [show p + 2 + 1 = 3 + p by omega, sum_range_add]
    have hz1 : ∑ x ∈ range p, PowerSeries.coeff (3 + x) (s0 c : PS ℤ) *
        PowerSeries.coeff (p + 2 - (3 + x)) (thPS^[a] tail * thPS^[b] yp) = 0 := by
      apply sum_eq_zero; intro x hx; rw [mem_range] at hx
      rw [s9]
      have hz2 : ∑ y ∈ range (p + 2 - (3 + x) + 1),
          PowerSeries.coeff y (thPS^[a] tail) * PowerSeries.coeff (p + 2 - (3 + x) - y) (thPS^[b] yp) = 0 := by
        apply sum_eq_zero; intro y hy; rw [mem_range] at hy
        rw [coeff_thPS_iter a, PowerSeries.coeff_mk, if_neg (by omega), mul_zero, zero_mul]
      rw [hz2, mul_zero]
    rw [hz1, add_zero]
    apply sum_congr rfl; intro d hd; rw [mem_range] at hd
    rw [s10, Int.cast_id, s9, mul_sum]
    rw [show p + 2 - d + 1 = p + (3 - d) by omega, sum_range_add]
    have hz3 : ∑ y ∈ range p,
        c.getD d 0 * (PowerSeries.coeff y (thPS^[a] tail) * PowerSeries.coeff (p + 2 - d - y) (thPS^[b] yp)) = 0 := by
      apply sum_eq_zero; intro y hy; rw [mem_range] at hy
      rw [coeff_thPS_iter a, PowerSeries.coeff_mk, if_neg (by omega)]; ring
    rw [hz3, zero_add]
    apply sum_congr rfl; intro r hr; rw [mem_range] at hr
    rw [coeff_thPS_iter a, PowerSeries.coeff_mk, if_pos (by omega),
        coeff_thPS_iter b, YpZ_coeff, if_pos (by omega),
        show p + 2 - d - (p + r) = 2 - d - r by omega]
    ring
  have hcross2 : ∀ (c : s1) (a b : ℕ),
      PowerSeries.coeff (p + 2) ((s0 c : PS ℤ) * thPS^[a] yp * thPS^[b] tail) =
        ∑ d ∈ range 3, ∑ r ∈ range (3 - d),
          c.getD d 0 * A0 (2 - d - r) *
            (((2 - d - r : ℕ) : ℤ) ^ a * ((p + r : ℕ) : ℤ) ^ b) * A0 (p + r) := by
    intro c a b
    have hcomm : (s0 c : PS ℤ) * thPS^[a] yp * thPS^[b] tail =
        (s0 c : PS ℤ) * thPS^[b] tail * thPS^[a] yp := by ring
    rw [hcomm, hcross1 c b a]
    apply sum_congr rfl; intro d _
    apply sum_congr rfl; intro r _; ring
  have hterm_split : ∀ (c : s1) (a b : ℕ),
      PowerSeries.coeff (p + 2) ((s0 c : PS ℤ) * thPS^[a] y_ps * thPS^[b] y_ps) =
        PowerSeries.coeff (p + 2) ((s0 c : PS ℤ) * thPS^[a] yp * thPS^[b] yp) +
        ∑ d ∈ range 3, ∑ r ∈ range (3 - d),
          c.getD d 0 * A0 (2 - d - r) *
            (((p + r : ℕ) : ℤ) ^ a * ((2 - d - r : ℕ) : ℤ) ^ b +
             ((2 - d - r : ℕ) : ℤ) ^ a * ((p + r : ℕ) : ℤ) ^ b) * A0 (p + r) := by
    intro c a b
    have hth_add : ∀ k, thPS^[k] y_ps = thPS^[k] yp + thPS^[k] tail := by
      intro k
      induction k with
      | zero => simpa using hsplit
      | succ r ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hth_add a, hth_add b]
    have hexp : (s0 c : PS ℤ) * (thPS^[a] yp + thPS^[a] tail) * (thPS^[b] yp + thPS^[b] tail) =
        (s0 c : PS ℤ) * thPS^[a] yp * thPS^[b] yp +
        (s0 c : PS ℤ) * thPS^[a] tail * thPS^[b] yp +
        (s0 c : PS ℤ) * thPS^[a] yp * thPS^[b] tail +
        (s0 c : PS ℤ) * thPS^[a] tail * thPS^[b] tail := by ring
    rw [hexp, map_add, map_add, map_add, htail_tail, add_zero, hcross1, hcross2, add_assoc]
    congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro d _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro r _; ring
  have hQ_eq := congrArg (PowerSeries.coeff (p + 2)) s79
  rw [map_zero] at hQ_eq
  have hQ_neg : PowerSeries.coeff (p + 2) (Q_ps yp) =
      - (Q_list.map fun t =>
          ∑ d ∈ range 3, ∑ r ∈ range (3 - d),
            t.1.getD d 0 * A0 (2 - d - r) *
              (((p + r : ℕ) : ℤ) ^ t.2.1 * ((2 - d - r : ℕ) : ℤ) ^ t.2.2 +
               ((2 - d - r : ℕ) : ℤ) ^ t.2.1 * ((p + r : ℕ) : ℤ) ^ t.2.2) * A0 (p + r)).sum := by
    have h00 := hterm_split s58 0 0
    have h01 := hterm_split s45 0 1
    have h02 := hterm_split s48 0 2
    have h03 := hterm_split s34 0 3
    have h11 := hterm_split s55 1 1
    have h12 := hterm_split s47 1 2
    have h13 := hterm_split s37 1 3
    have h22 := hterm_split s54 2 2
    have h23 := hterm_split s39 2 3
    have h33 := hterm_split s49 3 3
    simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
    simp only [Q_ps, map_add] at hQ_eq ⊢
    simp only [Q_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  rw [hQ_neg, dvd_neg]
  have hcast_dvd : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ⟨_, hc3, _, hc7⟩ := coprime_smooth hp h11
  apply cancel_zmod_sq (show Nat.Coprime 21 p by rw [show (21 : ℕ) = 3 * 7 by rfl]; exact hc3.mul_left hc7)
  rw [mul_zero]
  let q2 : ℤ := ((2 : ℤ) ^ p - 2) / (p : ℤ)
  have hsum : ((21 : ℕ) : ZMod (p ^ 2)) *
      (((Q_list.map fun t =>
          ∑ d ∈ range 3, ∑ r ∈ range (3 - d),
            t.1.getD d 0 * A0 (2 - d - r) *
              (((p + r : ℕ) : ℤ) ^ t.2.1 * ((2 - d - r : ℕ) : ℤ) ^ t.2.2 +
               ((2 - d - r : ℕ) : ℤ) ^ t.2.1 * ((p + r : ℕ) : ℤ) ^ t.2.2) * A0 (p + r)).sum : ℤ) : ZMod (p ^ 2)) =
      eval3 p q2 checkQ2 := by
    dsimp only [checkQ2]
    rw [eval3_sum, List.map_map, Int.cast_list_sum, List.map_map, list_mul_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    dsimp only [Function.comp_apply]
    rw [eval3_sum, List.map_map, list_sum_range_eq]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Nat.cast_ofNat]
    rw [mul_sum]
    apply sum_congr rfl; intro d hd; rw [mem_range] at hd
    dsimp only [Function.comp_apply]
    rw [eval3_sum, List.map_map, list_sum_range_eq, mul_sum]
    apply sum_congr rfl; intro r hr; rw [mem_range] at hr
    dsimp only [Function.comp_apply]
    have hAs : A0 (2 - d - r) = ([1, 13, 441] : List ℤ).getD (2 - d - r) 0 := by
      have hs : 2 - d - r < 3 := by omega
      have ha := s38
      interval_cases (2 - d - r)
      · exact ha.1
      · exact ha.2.1
      · exact ha.2.2.1
    rw [hAs, eval3_mul, eval3_mul, eval3_add, eval3_mul, eval3_mul,
        eval3_pow, eval3_pow, eval3_pow, eval3_pow,
        ← A0_add_p_mod_p2 p hp h11 r (by omega)]
    have hnpr : eval3 p q2 ((r : ℤ), 1, 0) = ((p + r : ℕ) : ZMod (p ^ 2)) := by
      simp only [eval3, Int.cast_natCast, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]
      push_cast; ring
    have hns : eval3 p q2 (((2 - d - r : ℕ) : ℤ), 0, 0) = ((2 - d - r : ℕ) : ZMod (p ^ 2)) := by
      simp [eval3]
    rw [hnpr, hns]
    simp only [eval3, Int.cast_mul, Int.cast_zero, mul_zero, add_zero]
    ring
  rw [hsum]
  have hchk := checkQ2_zero
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  simp [eval3, hchk.1.1, hchk.1.2, hchk.2]

-- Part E: Step 4 -- p ∣ 23*A0(p-1) - 27*A0(p-2) and p^2 ∣ (QPZ p).coeff (2*p + 10)

private lemma linear_rel_top (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    (p : ℤ) ∣ 23 * A0 (p - 1) - 27 * A0 (p - 2) := by
  have hdvd := coeff_L_YpZ_dvd_p2 p hp h11 (p + 6)
  have hterm : ∀ (c : s1) (a : ℕ), c.length = 9 →
      PowerSeries.coeff (p + 6) ((s0 c : PS ℤ) * thPS^[a] ((YpZ p : Pl ℤ) : PS ℤ)) =
        c.getD 7 0 * (((p - 1 : ℕ) : ℤ) ^ a * A0 (p - 1)) +
        c.getD 8 0 * (((p - 2 : ℕ) : ℤ) ^ a * A0 (p - 2)) := by
    intro c a hlen
    rw [s9]
    have hsplit : ∑ x ∈ range (p + 6 + 1),
        PowerSeries.coeff x (s0 c : PS ℤ) * PowerSeries.coeff (p + 6 - x) (thPS^[a] ((YpZ p : Pl ℤ) : PS ℤ)) =
        ∑ x ∈ range 9,
          PowerSeries.coeff x (s0 c : PS ℤ) * PowerSeries.coeff (p + 6 - x) (thPS^[a] ((YpZ p : Pl ℤ) : PS ℤ)) := by
      symm
      apply Finset.sum_subset (range_mono (by omega))
      intro x _ hx9; rw [mem_range] at hx9
      rw [coeff_gt_s0 c (by omega : c.length ≤ 8 + 1) x (by omega), zero_mul]
    rw [hsplit, show (9 : ℕ) = 7 + 1 + 1 by rfl, sum_range_succ, sum_range_succ]
    simp only [s10, Int.cast_id, coeff_thPS_iter, YpZ_coeff]
    have hz7 : ∑ x ∈ range 7, c.getD x 0 * (((p + 6 - x : ℕ) : ℤ) ^ a * if p + 6 - x < p then A0 (p + 6 - x) else 0) = 0 := by
      apply sum_eq_zero; intro x hx; rw [mem_range] at hx
      rw [if_neg (by omega)]; ring
    rw [hz7, zero_add, if_pos (by omega), if_pos (by omega),
        show p + 6 - 7 = p - 1 by omega, show p + 6 - 8 = p - 2 by omega]
  have h0 := hterm s71 0 rfl
  have h1 := hterm s74 1 rfl
  have h2 := hterm s66 2 rfl
  have h3 := hterm s64 3 rfl
  have h4 := hterm s31 4 rfl
  simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq, pow_zero, one_mul, pow_one] at h0 h1 h2 h3 h4
  have hval : PowerSeries.coeff (p + 6) (L_ps ((YpZ p : Pl ℤ) : PS ℤ)) =
      243 * (p : ℤ) * (23 * A0 (p - 1) - 27 * A0 (p - 2)) +
        (p : ℤ) ^ 2 * ((-33453 + 80676 * (p : ℤ) - 40176 * (p : ℤ) ^ 2) * A0 (p - 1) +
          (19683 - 19683 * (p : ℤ) + 6561 * (p : ℤ) ^ 2) * A0 (p - 2)) := by
    simp only [L_ps, map_add, h0, h1, h2, h3, h4]
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hp2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
    rw [hp1, hp2]
    simp only [s71, s74, s66, s64, s31, List.getD_cons_succ, List.getD_cons_zero]
    ring
  rw [hval] at hdvd
  have h243 : (p : ℤ) ^ 2 ∣ 243 * (p : ℤ) * (23 * A0 (p - 1) - 27 * A0 (p - 2)) :=
    (dvd_add_left (dvd_mul_right ((p : ℤ) ^ 2) _)).mp hdvd
  rw [pow_two, mul_comm (243 : ℤ) (p : ℤ), mul_assoc] at h243
  have h243' : (p : ℤ) ∣ 243 * (23 * A0 (p - 1) - 27 * A0 (p - 2)) :=
    Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) h243
  have pz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases pz.dvd_or_dvd h243' with hbad | hgood
  · exfalso
    have hnat : p ∣ 243 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hbad)
    have hpow : p ∣ 3 ^ 5 := by simpa [show (243 : ℕ) = 3 ^ 5 by norm_num] using hnat
    have h3 : p ∣ 3 := hp.dvd_of_dvd_pow hpow
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  · exact hgood

private lemma QPZ_coeff_2p_add_10_dvd_p2 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    (p : ℤ) ^ 2 ∣ (QPZ p).coeff (2 * p + 10) := by
  rw [← Polynomial.coeff_coe, QPZ_coe]
  let yp : PS ℤ := ((YpZ p : Pl ℤ) : PS ℤ)
  have hterm : ∀ (c : s1) (a b : ℕ), c.length = 15 →
      PowerSeries.coeff (2 * p + 10) ((s0 c : PS ℤ) * thPS^[a] yp * thPS^[b] yp) =
        c.getD 12 0 * (((p - 1 : ℕ) : ℤ) ^ a * A0 (p - 1) * (((p - 1 : ℕ) : ℤ) ^ b * A0 (p - 1))) +
        c.getD 13 0 * (((p - 2 : ℕ) : ℤ) ^ a * A0 (p - 2) * (((p - 1 : ℕ) : ℤ) ^ b * A0 (p - 1)) +
                       ((p - 1 : ℕ) : ℤ) ^ a * A0 (p - 1) * (((p - 2 : ℕ) : ℤ) ^ b * A0 (p - 2))) +
        c.getD 14 0 * (((p - 3 : ℕ) : ℤ) ^ a * A0 (p - 3) * (((p - 1 : ℕ) : ℤ) ^ b * A0 (p - 1)) +
                       ((p - 2 : ℕ) : ℤ) ^ a * A0 (p - 2) * (((p - 2 : ℕ) : ℤ) ^ b * A0 (p - 2)) +
                       ((p - 1 : ℕ) : ℤ) ^ a * A0 (p - 1) * (((p - 3 : ℕ) : ℤ) ^ b * A0 (p - 3))) := by
    intro c a b hlen
    rw [mul_assoc, s9]
    have htop : ∑ d ∈ range (2 * p + 10 + 1),
        PowerSeries.coeff d (s0 c : PS ℤ) * PowerSeries.coeff (2 * p + 10 - d) (thPS^[a] yp * thPS^[b] yp) =
        ∑ d ∈ range 15,
          PowerSeries.coeff d (s0 c : PS ℤ) * PowerSeries.coeff (2 * p + 10 - d) (thPS^[a] yp * thPS^[b] yp) := by
      symm
      apply Finset.sum_subset (range_mono (by omega))
      intro d _ hd15; rw [mem_range] at hd15
      rw [coeff_gt_s0 c (by omega : c.length ≤ 14 + 1) d (by omega), zero_mul]
    rw [htop, show (15 : ℕ) = 12 + 1 + 1 + 1 by rfl, sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [s10, Int.cast_id]
    have hz12 : ∑ d ∈ range 12,
        c.getD d 0 * PowerSeries.coeff (2 * p + 10 - d) (thPS^[a] yp * thPS^[b] yp) = 0 := by
      apply sum_eq_zero; intro d hd; rw [mem_range] at hd
      rw [s9]
      have hz_in : ∑ y ∈ range (2 * p + 10 - d + 1),
          PowerSeries.coeff y (thPS^[a] yp) * PowerSeries.coeff (2 * p + 10 - d - y) (thPS^[b] yp) = 0 := by
        apply sum_eq_zero; intro y hy; rw [mem_range] at hy
        by_cases hyp : y < p
        · rw [coeff_thPS_iter b, YpZ_coeff, if_neg (by omega), mul_zero, mul_zero]
        · rw [coeff_thPS_iter a, YpZ_coeff, if_neg hyp, mul_zero, zero_mul]
      rw [hz_in, mul_zero]
    rw [hz12, zero_add]
    have hinner : ∀ (s : ℕ) (hs : s ≤ 2),
        PowerSeries.coeff (2 * p - 2 - s) (thPS^[a] yp * thPS^[b] yp) =
          ∑ k ∈ range (s + 1),
            (((p - 1 - s + k : ℕ) : ℤ) ^ a * A0 (p - 1 - s + k)) *
            (((p - 1 - k : ℕ) : ℤ) ^ b * A0 (p - 1 - k)) := by
      intro s hs
      rw [s9]
      rw [show 2 * p - 2 - s + 1 = (p - 1 - s) + (s + 1) + (p - 1 - s) by omega,
          sum_range_add, sum_range_add]
      have hzL : ∑ y ∈ range (p - 1 - s),
          PowerSeries.coeff y (thPS^[a] yp) * PowerSeries.coeff (2 * p - 2 - s - y) (thPS^[b] yp) = 0 := by
        apply sum_eq_zero; intro y hy; rw [mem_range] at hy
        rw [coeff_thPS_iter b, YpZ_coeff, if_neg (by omega), mul_zero, mul_zero]
      have hzR : ∑ y ∈ range (p - 1 - s),
          PowerSeries.coeff (p - 1 - s + (s + 1) + y) (thPS^[a] yp) *
          PowerSeries.coeff (2 * p - 2 - s - (p - 1 - s + (s + 1) + y)) (thPS^[b] yp) = 0 := by
        apply sum_eq_zero; intro y hy; rw [mem_range] at hy
        rw [coeff_thPS_iter a, YpZ_coeff, if_neg (by omega), mul_zero, zero_mul]
      rw [hzL, zero_add, hzR, add_zero]
      apply sum_congr rfl; intro k hk; rw [mem_range] at hk
      rw [coeff_thPS_iter a, YpZ_coeff, if_pos (by omega),
          coeff_thPS_iter b, YpZ_coeff, if_pos (by omega),
          show 2 * p - 2 - s - (p - 1 - s + k) = p - 1 - k by omega]
    have hd12 : 2 * p + 10 - 12 = 2 * p - 2 - 0 := by omega
    have hd13 : 2 * p + 10 - 13 = 2 * p - 2 - 1 := by omega
    have hd14 : 2 * p + 10 - 14 = 2 * p - 2 - 2 := by omega
    rw [hd12, hd13, hd14, hinner 0 (by omega), hinner 1 (by omega), hinner 2 (by omega)]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero, add_zero,
        show p - 1 - 1 = p - 2 by omega, show p - 1 - 2 = p - 3 by omega,
        show p - 2 + 1 = p - 1 by omega, show p - 3 + 1 = p - 2 by omega, show p - 3 + 2 = p - 1 by omega]
  have ht00 := hterm s58 0 0 rfl
  have ht01 := hterm s45 0 1 rfl
  have ht02 := hterm s48 0 2 rfl
  have ht03 := hterm s34 0 3 rfl
  have ht11 := hterm s55 1 1 rfl
  have ht12 := hterm s47 1 2 rfl
  have ht13 := hterm s37 1 3 rfl
  have ht22 := hterm s54 2 2 rfl
  have ht23 := hterm s39 2 3 rfl
  have ht33 := hterm s49 3 3 rfl
  simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq] at ht00 ht01 ht02 ht03 ht11 ht12 ht13 ht22 ht23 ht33
  set a1 := A0 (p - 1)
  set a2 := A0 (p - 2)
  set a3 := A0 (p - 3)
  have hval : PowerSeries.coeff (2 * p + 10) (Q_ps yp) =
      (23 * a1 - 27 * a2) * (6561 * (23 * a1 - 27 * a2) + (p : ℤ) * (-1806462 * a1 + 1062882 * a2)) +
      (p : ℤ) ^ 2 *
        ((210411999 - 585529884 * (p : ℤ) + 1006252551 * (p : ℤ) ^ 2 - 920320218 * (p : ℤ) ^ 3 + 353192481 * (p : ℤ) ^ 4) * a1 ^ 2 +
         (-268200558 + 741655440 * (p : ℤ) - 1006313058 * (p : ℤ) ^ 2 + 616471560 * (p : ℤ) ^ 3 - 140536620 * (p : ℤ) ^ 4) * (a1 * a2) +
         (-76527504 * (p : ℤ) + 114791256 * (p : ℤ) ^ 2 - 57395628 * (p : ℤ) ^ 3 + 9565938 * (p : ℤ) ^ 4) * (a1 * a3) +
         (71744535 - 95659380 * (p : ℤ) + 71744535 * (p : ℤ) ^ 2 - 28697814 * (p : ℤ) ^ 3 + 4782969 * (p : ℤ) ^ 4) * a2 ^ 2) := by
    simp only [Q_ps, map_add, ht00, ht01, ht02, ht03, ht11, ht12, ht13, ht22, ht23, ht33]
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hp2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
    have hp3 : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
    rw [hp1, hp2, hp3]
    simp only [s58, s45, s48, s34, s55, s47, s37, s54, s39, s49, List.getD_cons_succ, List.getD_cons_zero]
    ring
  rw [hval]
  obtain ⟨w, hw⟩ := linear_rel_top p hp h11
  refine dvd_add ?_ (dvd_mul_right _ _)
  refine ⟨w * (6561 * w + (-1806462 * a1 + 1062882 * a2)), ?_⟩
  rw [hw]; ring

-- Part F: Step 5 -- ODE recurrence kills R_p m for all m, completing H2

private def c_table : List ℤ := [36, 24, -2408, 60, 41661, -28620, -27378, 11664, 6561]

private lemma c_table_chk :
    (List.range 8).all (fun t =>
      let k : ℤ := (t : ℤ) + 3
      (6 * k - 12) * c_table.getD (t + 1) 0 ==
        ((List.range 8).map (fun j =>
          if j ≤ t then
            (s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * (k - ((j + 1 : ℕ) : ℤ))) *
              c_table.getD (t - j) 0
          else 0)).sum) = true := by decide

private lemma QPZ_coeff_dvd_p2_all (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    ∀ m, (p : ℤ) ^ 2 ∣ (QPZ p).coeff m := by
  have : Fact p.Prime := ⟨hp⟩
  let R_coeff : ℕ → ℤ := fun m => (QPZ p).coeff m / (p : ℤ)
  let R_ps : PS ℤ := PowerSeries.mk R_coeff
  let R_p : ℕ → ZMod p := fun m => (R_coeff m : ZMod p)
  have hQ_fac : ((QPZ p : Pl ℤ) : PS ℤ) = PowerSeries.C (p : ℤ) * R_ps := by
    ext m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (Int.mul_ediv_cancel' (QPZ_coeff_dvd_p p hp m)).symm
  have hrec_raw : ∀ m : ℕ,
      ((6 * (m : ℤ) - 12 : ℤ) : ZMod p) * R_p m =
        ∑ j ∈ range 8, if j + 1 ≤ m then
          ((s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * ((m - (j + 1) : ℕ) : ℤ) : ℤ) : ZMod p) *
            R_p (m - (j + 1))
        else 0 := by
    intro m
    have hode := congrArg (PowerSeries.coeff m) (s140 ((YpZ p : Pl ℤ) : PS ℤ))
    rw [← QPZ_coe] at hode
    have hRHS_dvd : (p : ℤ) ^ 2 ∣
        PowerSeries.coeff m
          ((s0 s111 * ((YpZ p : Pl ℤ) : PS ℤ) +
            s0 s116 * thPS ((YpZ p : Pl ℤ) : PS ℤ) +
            s0 s112 * thPS (thPS ((YpZ p : Pl ℤ) : PS ℤ)) +
            s0 s110 * thPS (thPS (thPS ((YpZ p : Pl ℤ) : PS ℤ)))) *
            L_ps ((YpZ p : Pl ℤ) : PS ℤ)) := by
      rw [s9]
      apply Finset.dvd_sum; intro x _
      exact dvd_mul_of_dvd_right (coeff_L_YpZ_dvd_p2 p hp h11 (m - x)) _
    rw [← hode, hQ_fac] at hRHS_dvd
    have hth_C : thPS (PowerSeries.C (p : ℤ) * R_ps) = PowerSeries.C (p : ℤ) * thPS R_ps := by
      ext n; rw [s16, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, s16]; ring
    rw [hth_C] at hRHS_dvd
    have hpull : PowerSeries.coeff m (s0 s31 * (PowerSeries.C (p : ℤ) * thPS R_ps) -
        s0 s137 * (PowerSeries.C (p : ℤ) * R_ps)) =
        (p : ℤ) * PowerSeries.coeff m (s0 s31 * thPS R_ps - s0 s137 * R_ps) := by
      have : s0 s31 * (PowerSeries.C (p : ℤ) * thPS R_ps) - s0 s137 * (PowerSeries.C (p : ℤ) * R_ps) =
          PowerSeries.C (p : ℤ) * (s0 s31 * thPS R_ps - s0 s137 * R_ps) := by ring
      rw [this, PowerSeries.coeff_C_mul]
    rw [hpull, pow_two] at hRHS_dvd
    have hdvd_p : (p : ℤ) ∣ PowerSeries.coeff m (s0 s31 * thPS R_ps - s0 s137 * R_ps) :=
      Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) hRHS_dvd
    have hz : ((PowerSeries.coeff m (s0 s31 * thPS R_ps - s0 s137 * R_ps) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
    have hexp : PowerSeries.coeff m (s0 s31 * thPS R_ps - s0 s137 * R_ps) =
        ∑ j ∈ range 9, if j ≤ m then
          (s31.getD j 0 * ((m - j : ℕ) : ℤ) - s137.getD j 0) * R_coeff (m - j)
        else 0 := by
      rw [map_sub, s9, s9, ← sum_sub_distrib]
      have h1 : ∑ x ∈ range (m + 1),
          (PowerSeries.coeff x (s0 s31 : PS ℤ) * PowerSeries.coeff (m - x) (thPS R_ps) -
           PowerSeries.coeff x (s0 s137 : PS ℤ) * PowerSeries.coeff (m - x) R_ps) =
          ∑ x ∈ range (max (m + 1) 9), if x ≤ m then
            (s31.getD x 0 * ((m - x : ℕ) : ℤ) - s137.getD x 0) * R_coeff (m - x)
          else 0 := by
        rw [← Finset.sum_subset (range_mono (le_max_left (m + 1) 9))]
        · apply sum_congr rfl; intro x hx; rw [mem_range] at hx
          rw [if_pos (by omega), s10, s10, s16, PowerSeries.coeff_mk]
          simp only [Int.cast_id]; ring
        · intro x _ hxm; rw [mem_range] at hxm; rw [if_neg (by omega)]
      have h2 : ∑ x ∈ range 9, (if x ≤ m then
            (s31.getD x 0 * ((m - x : ℕ) : ℤ) - s137.getD x 0) * R_coeff (m - x) else 0) =
          ∑ x ∈ range (max (m + 1) 9), if x ≤ m then
            (s31.getD x 0 * ((m - x : ℕ) : ℤ) - s137.getD x 0) * R_coeff (m - x) else 0 := by
        apply Finset.sum_subset (range_mono (le_max_right (m + 1) 9))
        intro x _ hx9; rw [mem_range] at hx9
        have hs1 : s31.getD x 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show s31.length ≤ x; simp [s31]; omega)]
        have hs2 : s137.getD x 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show s137.length ≤ x; simp [s137]; omega)]
        split_ifs
        · rw [hs1, hs2]; ring
        · rfl
      rw [h1, h2]
    rw [hexp, show (9 : ℕ) = 8 + 1 by rfl, sum_range_succ'] at hz
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, s31, s137, List.getD_cons_zero] at hz
    push_cast at hz
    have hmove : ((6 * (m : ℤ) - 12 : ℤ) : ZMod p) * R_p m =
        - ∑ x ∈ range 8, if x + 1 ≤ m then
            (((s31.getD (x + 1) 0 * ((m - (x + 1) : ℕ) : ℤ) - s137.getD (x + 1) 0 : ℤ) : ZMod p) *
              R_p (m - (x + 1)))
          else 0 := by
      have hsplit0 : ((6 * (m : ℤ) - 12 : ℤ) : ZMod p) * R_p m +
          (∑ x ∈ range 8, if x + 1 ≤ m then
            (((s31.getD (x + 1) 0 * ((m - (x + 1) : ℕ) : ℤ) - s137.getD (x + 1) 0 : ℤ) : ZMod p) *
              R_p (m - (x + 1)))
          else 0) = 0 := by
        simpa [R_p, s31, s137, apply_ite, add_comm] using hz
      exact eq_neg_of_add_eq_zero_left hsplit0
    rw [hmove, ← sum_neg_distrib]
    apply sum_congr rfl; intro j _
    split_ifs <;> simp; ring
  have hRp_eq : ∀ m, (p : ℤ) ^ 2 ∣ (QPZ p).coeff m ↔ R_p m = 0 := by
    intro m
    constructor
    · intro h
      have hfac : (QPZ p).coeff m = (p : ℤ) * R_coeff m := (Int.mul_ediv_cancel' (QPZ_coeff_dvd_p p hp m)).symm
      rw [hfac, pow_two] at h
      have hd : (p : ℤ) ∣ R_coeff m := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    · intro h0
      have hd : (p : ℤ) ∣ R_coeff m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      obtain ⟨c, hc⟩ := hd
      have hfac : (QPZ p).coeff m = (p : ℤ) * R_coeff m := (Int.mul_ediv_cancel' (QPZ_coeff_dvd_p p hp m)).symm
      exact ⟨c, by rw [hfac, hc]; ring⟩
  have hRp_lt_p : ∀ m, m < p → R_p m = 0 := by
    intro m hm; exact (hRp_eq m).mp (by rw [coeff_lt_QPZ p hm]; exact dvd_zero _)
  have hRp_gt : ∀ m, 2 * p + 12 < m → R_p m = 0 := by
    intro m hm; exact (hRp_eq m).mp (by rw [coeff_gt_QPZ p hp.one_le hm]; exact dvd_zero _)
  have hRp_p2 : R_p (p + 2) = 0 := (hRp_eq (p + 2)).mp (QPZ_coeff_p_add_2_dvd_p2 p hp h11)
  have hRp_2p10 : R_p (2 * p + 10) = 0 := (hRp_eq (2 * p + 10)).mp (QPZ_coeff_2p_add_10_dvd_p2 p hp h11)
  have ⟨hc2, hc3, hc5, hc7⟩ := coprime_smooth hp h11
  have hRp_le_2p1 : ∀ m, m ≤ 2 * p + 1 → R_p m = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hlt : m < p
      · exact hRp_lt_p m hlt
      · by_cases heq : m = p + 2
        · rw [heq]; exact hRp_p2
        · have hr := hrec_raw m
          have hsum0 : ∑ j ∈ range 8, (if j + 1 ≤ m then
              ((s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * ((m - (j + 1) : ℕ) : ℤ) : ℤ) : ZMod p) *
                R_p (m - (j + 1)) else 0) = 0 := by
            apply sum_eq_zero; intro j _
            split_ifs with hjm
            · rw [ih (m - (j + 1)) (by omega) (by omega), mul_zero]
            · rfl
          rw [hsum0] at hr
          have hnz : ((6 * (m : ℤ) - 12 : ℤ) : ZMod p) ≠ 0 := by
            have hfac : ((6 * (m : ℤ) - 12 : ℤ) : ZMod p) = (6 : ZMod p) * (((m - 2 : ℕ) : ZMod p)) := by
              have hZ : 6 * (m : ℤ) - 12 = 6 * ((m - 2 : ℕ) : ℤ) := by omega
              have := congrArg (Int.cast : ℤ → ZMod p) hZ
              simpa using this
            rw [hfac]
            apply mul_ne_zero
            · exact zmod_p_ne_zero_of_coprime (show Nat.Coprime 6 p by rw [show (6 : ℕ) = 2 * 3 by rfl]; exact hc2.mul_left hc3)
            · intro h0
              have hd : p ∣ m - 2 := (ZMod.natCast_eq_zero_iff (m - 2) p).mp h0
              obtain ⟨q, hq⟩ := hd
              rcases q with _ | _ | q
              · omega
              · omega
              · have : 2 * p ≤ m - 2 := by nlinarith
                omega
          exact (mul_eq_zero.mp hr).resolve_left hnz
  have hrec_2p : ∀ k : ℕ, 3 ≤ k →
      ((6 * (k : ℤ) - 12 : ℤ) : ZMod p) * R_p (2 * p + k) =
        ∑ j ∈ range 8,
          ((s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) : ℤ) : ZMod p) *
            R_p (2 * p + k - (j + 1)) := by
    intro k hk
    have hr := hrec_raw (2 * p + k)
    have hL : ((6 * ((2 * p + k : ℕ) : ℤ) - 12 : ℤ) : ZMod p) = ((6 * (k : ℤ) - 12 : ℤ) : ZMod p) := by
      push_cast; simp
    rw [hL] at hr
    rw [hr]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    rw [if_pos (by omega)]
    have hsub : (((2 * p + k - (j + 1) : ℕ) : ℤ) : ZMod p) = (((k : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ZMod p) := by
      have hZ : ((2 * p + k - (j + 1) : ℕ) : ℤ) = 2 * (p : ℤ) + ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) := by omega
      rw [hZ]; push_cast; simp
    congr 1
    push_cast at hsub ⊢
    rw [hsub]
  set u := R_p (2 * p + 2)
  have hprop : ∀ t, t ≤ 8 → (36 : ZMod p) * R_p (2 * p + 2 + t) = (c_table.getD t 0 : ZMod p) * u := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      cases t with
      | zero => simp [c_table, u]
      | succ s =>
        have hchk := List.all_eq_true.mp c_table_chk s (List.mem_range.mpr (by omega))
        simp only [beq_iff_eq] at hchk
        have hchkZ := congrArg (Int.cast : ℤ → ZMod p) hchk
        rw [Int.cast_list_sum, List.map_map, list_sum_range_eq] at hchkZ
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] at hchkZ
        have hr := hrec_2p (s + 3) (by omega)
        have hmul := congrArg (fun z => (36 : ZMod p) * z) hr
        have hsum_eq : (36 : ZMod p) *
            ∑ j ∈ range 8,
              ((s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * (((s + 3 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) : ℤ) : ZMod p) *
                R_p (2 * p + (s + 3) - (j + 1)) =
            (∑ j ∈ range 8,
              ((if j ≤ s then
                (s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * (((s : ℤ) + 3) - ((j + 1 : ℕ) : ℤ))) *
                  c_table.getD (s - j) 0
              else 0 : ℤ) : ZMod p)) * u := by
          rw [mul_sum, sum_mul]
          apply sum_congr rfl; intro j hj; rw [mem_range] at hj
          by_cases hjs : j ≤ s
          · rw [if_pos hjs]
            have hidx : 2 * p + (s + 3) - (j + 1) = 2 * p + 2 + (s - j) := by omega
            rw [hidx]
            have hih := ih (s - j) (by omega) (by omega)
            have hcast : (((s + 3 : ℕ) : ℤ) : ZMod p) = (s : ZMod p) + 3 := by push_cast; ring
            push_cast at hcast ⊢
            linear_combination ((s137.getD (j + 1) 0 : ZMod p) - (s31.getD (j + 1) 0 : ZMod p) * ((s : ZMod p) + 3 - ((j : ZMod p) + 1))) * hih
          · rw [if_neg hjs]
            rw [hRp_le_2p1 (2 * p + (s + 3) - (j + 1)) (by omega)]
            simp
        have heq_mul : ((6 * (((s : ℤ) + 3)) - 12 : ℤ) : ZMod p) * ((36 : ZMod p) * R_p (2 * p + 2 + (s + 1))) =
            ((6 * (((s : ℤ) + 3)) - 12 : ℤ) : ZMod p) * ((c_table.getD (s + 1) 0 : ZMod p) * u) := by
          have hsum_eq' : (36 : ZMod p) *
              ∑ j ∈ range 8,
                ((s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * (((s + 3 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) : ℤ) : ZMod p) *
                  R_p (2 * p + (s + 3) - (j + 1)) =
              ((6 * ((s : ℤ) + 3) - 12 : ℤ) : ZMod p) * ((c_table.getD (s + 1) 0 : ZMod p) * u) := by
            rw [hsum_eq]
            have hchkZ' : (∑ x ∈ range 8,
                ((if x ≤ s then
                  (s137.getD (x + 1) 0 - s31.getD (x + 1) 0 * ((s : ℤ) + 3 - ((x + 1 : ℕ) : ℤ))) *
                    c_table.getD (s - x) 0
                else 0 : ℤ) : ZMod p)) =
                ((6 * ((s : ℤ) + 3) - 12 : ℤ) : ZMod p) * (c_table.getD (s + 1) 0 : ZMod p) := by
              simpa [Function.comp_apply] using hchkZ.symm
            rw [hchkZ']; ring
          rw [hsum_eq'] at hmul
          rw [show 2 * p + (s + 3) = 2 * p + 2 + (s + 1) by omega] at hmul
          push_cast at hmul ⊢
          linear_combination hmul
        have hnz : ((6 * ((s : ℤ) + 3) - 12 : ℤ) : ZMod p) ≠ 0 := by
          have hfac : ((6 * ((s : ℤ) + 3) - 12 : ℤ) : ZMod p) = ((6 * (s + 1) : ℕ) : ZMod p) := by
            push_cast; ring
          rw [hfac]
          exact zmod_p_ne_zero_of_coprime
            ((show Nat.Coprime 6 p by rw [show (6 : ℕ) = 2 * 3 by rfl]; exact hc2.mul_left hc3).mul_left
              (coprime_small hp (Nat.succ_pos s) (by omega)))
        exact mul_left_cancel₀ hnz heq_mul
  have hu0 : u = 0 := by
    have h10 := hprop 8 (le_refl 8)
    rw [show 2 * p + 2 + 8 = 2 * p + 10 by omega, hRp_2p10, mul_zero] at h10
    have hc8 : (c_table.getD 8 0 : ZMod p) = (6561 : ZMod p) := by simp [c_table]
    rw [hc8] at h10
    have hnz : (6561 : ZMod p) ≠ 0 :=
      zmod_p_ne_zero_of_coprime (show Nat.Coprime 6561 p by rw [show (6561 : ℕ) = 3 ^ 8 by norm_num]; exact hc3.pow_left 8)
    exact (mul_eq_zero.mp h10.symm).resolve_left hnz
  have h36nz : (36 : ZMod p) ≠ 0 :=
    zmod_p_ne_zero_of_coprime (show Nat.Coprime 36 p by rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num]; exact (hc2.pow_left 2).mul_left (hc3.pow_left 2))
  have hRp_2p10_all : ∀ m, m ≤ 2 * p + 10 → R_p m = 0 := by
    intro m hm
    by_cases h1 : m ≤ 2 * p + 1
    · exact hRp_le_2p1 m h1
    · have h := hprop (m - (2 * p + 2)) (by omega)
      rw [show 2 * p + 2 + (m - (2 * p + 2)) = m by omega, hu0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h36nz
  have hRp_2p11 : R_p (2 * p + 11) = 0 := by
    have hr := hrec_2p 11 (by omega)
    simp only [Nat.cast_ofNat] at hr
    have hsum0 : ∑ j ∈ range 8,
        ((s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * ((11 : ℤ) - ((j + 1 : ℕ) : ℤ)) : ℤ) : ZMod p) *
          R_p (2 * p + 11 - (j + 1)) = 0 := by
      apply sum_eq_zero; intro j _
      rw [hRp_2p10_all (2 * p + 11 - (j + 1)) (by omega), mul_zero]
    rw [hsum0] at hr
    have hnz : ((6 * (11 : ℤ) - 12 : ℤ) : ZMod p) ≠ 0 := by
      rw [show ((6 * (11 : ℤ) - 12 : ℤ) : ZMod p) = ((54 : ℕ) : ZMod p) by norm_num]
      exact zmod_p_ne_zero_of_coprime (show Nat.Coprime 54 p by rw [show (54 : ℕ) = 2 * 3 ^ 3 by norm_num]; exact hc2.mul_left (hc3.pow_left 3))
    exact (mul_eq_zero.mp hr).resolve_left hnz
  have hRp_2p12 : R_p (2 * p + 12) = 0 := by
    have hr := hrec_2p 12 (by omega)
    simp only [Nat.cast_ofNat] at hr
    have hsum0 : ∑ j ∈ range 8,
        ((s137.getD (j + 1) 0 - s31.getD (j + 1) 0 * ((12 : ℤ) - ((j + 1 : ℕ) : ℤ)) : ℤ) : ZMod p) *
          R_p (2 * p + 12 - (j + 1)) = 0 := by
      apply sum_eq_zero; intro j hj; rw [mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0; rw [show 2 * p + 12 - (0 + 1) = 2 * p + 11 by omega, hRp_2p11, mul_zero]
      · rw [hRp_2p10_all (2 * p + 12 - (j + 1)) (by omega), mul_zero]
    rw [hsum0] at hr
    have hnz : ((6 * (12 : ℤ) - 12 : ℤ) : ZMod p) ≠ 0 := by
      rw [show ((6 * (12 : ℤ) - 12 : ℤ) : ZMod p) = ((60 : ℕ) : ZMod p) by norm_num]
      exact zmod_p_ne_zero_of_coprime (show Nat.Coprime 60 p by rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by norm_num]; exact ((hc2.pow_left 2).mul_left hc3).mul_left hc5)
    exact (mul_eq_zero.mp hr).resolve_left hnz
  intro m
  rw [hRp_eq]
  by_cases h1 : m ≤ 2 * p + 10
  · exact hRp_2p10_all m h1
  · by_cases h2 : m = 2 * p + 11
    · rw [h2]; exact hRp_2p11
    · by_cases h3 : m = 2 * p + 12
      · rw [h3]; exact hRp_2p12
      · exact hRp_gt m (by omega)

theorem piece_H2 : OMA.R_mo_491655_R1_H1_R1.H2 := by
  intro p hp h11
  dsimp only
  have hev_dvd : (p : ℤ) ^ 2 ∣ (QPZ p).eval 1 := by
    rw [Polynomial.eval_eq_sum]
    apply Finset.dvd_sum; intro m _
    dsimp only
    rw [one_pow, mul_one]
    exact QPZ_coeff_dvd_p2_all p hp h11 m
  rw [QPZ_eval_one] at hev_dvd
  have ⟨hc2, _, hc5, _⟩ := coprime_smooth hp h11
  have hcop : Nat.Coprime 25600 (p ^ 2) := by
    rw [show (25600 : ℕ) = 2 ^ 10 * 5 ^ 2 by norm_num]
    exact ((hc2.pow_left 10).mul_left (hc5.pow_left 2)).pow_right 2
  have hcopZ : IsCoprime ((p : ℤ) ^ 2) (25600 : ℤ) := by
    have := (Nat.isCoprime_iff_coprime.mpr hcop).symm
    simpa [Nat.cast_pow] using this
  exact hcopZ.dvd_of_dvd_mul_left hev_dvd

end MO491655H1H2

theorem OMA.solution : OMA.R_mo_491655_R1_H1_R1.H2 :=
  MO491655H1H2.piece_H2

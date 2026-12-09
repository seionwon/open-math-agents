import Mathlib

/-! Finite entropy estimates for MO 302342. Credit: @seionwon.
All logarithms in the general counting bounds are natural. Dividing by log 2
gives bits. The estimates allow arbitrary tie-breaking and a bad event. -/

open Finset Real
open scoped BigOperators Classical

namespace RunEntropy

theorem point_lower {p q g δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hcap : q ≤ δ) (hg : 0 < g) (hd : 0 < δ) :
    q * log (g/δ) ≤ -(p * log p) + g*p - q := by
  by_cases hq0 : q = 0
  · subst q
    have hneg := Real.log_nonpos hp hp1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp hneg, mul_nonneg hg.le hp]
  have hq' := lt_of_le_of_ne hq (Ne.symm hq0)
  have hp' := hq'.trans_le hqp
  have hlog : log (g*p/δ) ≤ log (g*p/q) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hq' hcap
  have j := Real.log_le_sub_one_of_pos (show 0 < g*p/q by positivity)
  have mult := mul_le_mul_of_nonneg_left (hlog.trans j) hq
  have eq : q * (g*p/q-1) = g*p-q := by field_simp
  rw [eq,Real.log_div (by positivity) hd.ne', Real.log_mul hg.ne' hp'.ne'] at mult
  rw [Real.log_div hg.ne' hd.ne']
  have hpq : (p-q) * log p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqp) (Real.log_nonpos hp hp1)
  linarith only [mult, hpq, mul_add q (log g) (log p), mul_sub q (log g + log p) (log δ),
    mul_sub q (log g) (log δ), sub_mul p q (log p)]

theorem entropy_fiber_lower {α : Type*} [Fintype α] (p q : α → ℝ) {g δ : ℝ}
    (hn : ∑ i, p i = 1) (hgood : ∑ i, q i = g) (hg : 0 < g) (hd : 0 < δ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hqp : ∀ i, q i ≤ p i) (cap : ∀ i, q i ≤ δ) :
    g*log (g/δ) ≤ ∑ i, -(p i * log (p i)) := by
  have hp1 (i : α) : p i ≤ 1 := hn ▸ Finset.single_le_sum (fun a _ => hp a) (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    point_lower (hp i) (hp1 i) (hq i) (hqp i) (cap i) hg hd)
  simpa only [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hn,hgood,mul_one,add_sub_cancel_right] using h

theorem entropy_finite_upper {α : Type*} [Fintype α] (S : Finset α) (p : α → ℝ)
    (hn : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i) (hs : ∀ i ∉ S, p i = 0) :
    ∑ i, -(p i * log (p i)) ≤ log S.card := by
  classical
  have hsum : ∑ i ∈ S, p i = 1 := by
    rw [← hn]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hs i hi
  have hM : 0 < (S.card:ℝ) := by
    by_contra! h
    have hz : S = ∅ := by
      apply Finset.card_eq_zero.mp
      exact_mod_cast (le_antisymm h (by positivity) : (S.card:ℝ) = 0)
    simp [hz] at hsum
  have term (i : α) : -(p i * log (p i)) ≤ p i * log S.card + 1/S.card - p i := by
    by_cases hn0 : p i = 0
    · simp [hn0, hM.le]
    have hi := lt_of_le_of_ne (hp i) (Ne.symm hn0)
    have ppos : 0 < (S.card:ℝ)*p i := by positivity
    have b := Real.log_le_sub_one_of_pos (show 0 < ((S.card:ℝ)*p i)⁻¹ by positivity)
    rw [Real.log_inv,Real.log_mul hM.ne' hi.ne'] at b
    have b' := mul_le_mul_of_nonneg_left b hi.le
    have hh : p i * (((S.card:ℝ)*p i)⁻¹-1) = 1/S.card-p i := by field_simp
    rw [hh] at b'
    linarith only [b', mul_neg (p i) (log S.card+log (p i)), mul_add (p i) (log S.card) (log (p i))]
  calc ∑ i, -(p i * log (p i)) = ∑ i ∈ S, -(p i * log (p i)) := by
         symm
         exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hs i hi])
       _ ≤ _ := Finset.sum_le_sum fun i _ => term i
       _ = log S.card := by
         rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul]
         simp [nsmul_eq_mul, hM.ne']

/-- Binary words matching a prescribed mask, with every other bit free. -/
noncomputable def masked {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (v : α → Bool) :
    Finset (α → Bool) := Fintype.piFinset fun i => if i ∈ A then {v i} else univ

theorem mem_masked {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (v w : α → Bool) :
    w ∈ masked A v ↔ ∀ i ∈ A, w i = v i := by
  classical
  simp only [masked,Fintype.mem_piFinset]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i ∈ A <;> simp [hi,h]

theorem card_masked {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (v : α → Bool) :
    (masked A v).card = 2^(Fintype.card α - A.card) := by
  classical
  rw [masked,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_singleton,card_univ,Fintype.card_bool]
  rw [Finset.prod_ite]
  simp [← Finset.sdiff_eq_filter,Finset.card_sdiff_of_subset (Finset.subset_univ A)]

variable {n : ℕ} [NeZero n]

def block (t : ℕ) (i : ZMod n) : Finset (ZMod n) :=
  (range (t+1)).image fun a : ℕ => i + (a:ZMod n)

def marker (i : ZMod n) (z : ZMod n) : Bool := decide (z=i)

def marked (t : ℕ) (w : ZMod n → Bool) (i : ZMod n) : Prop :=
  w i = true ∧ ∀ a : ℕ, 0 < a → a ≤ t → w (i+a) = false

omit [NeZero n] in
theorem offsets_injective (t : ℕ) (ht : t < n) (i : ZMod n) :
    Set.InjOn (fun a : ℕ => i+(a:ZMod n)) (↑(range (t+1)) : Set ℕ) := by
  intro a ha b hb heq
  have hab := congrArg ZMod.val (add_left_cancel heq)
  have av : a < n := (Nat.lt_succ_iff.mp (mem_range.mp ha)).trans_lt ht
  have bv : b < n := (Nat.lt_succ_iff.mp (mem_range.mp hb)).trans_lt ht
  simpa only [ZMod.val_natCast_of_lt av,ZMod.val_natCast_of_lt bv] using hab

omit [NeZero n] in
theorem card_block (t : ℕ) (ht : t < n) (i : ZMod n) : (block t i).card = t+1 := by
  rw [block, Finset.card_image_of_injOn (offsets_injective t ht i),card_range]

omit [NeZero n] in
theorem mem_block_self (t : ℕ) (i : ZMod n) : i ∈ block t i :=
  Finset.mem_image.mpr ⟨0,by simp,by simp⟩

theorem marked_iff_masked (t : ℕ) (ht : t < n) (w : ZMod n → Bool) (i : ZMod n) :
    marked t w i ↔ w ∈ masked (block t i) (marker i) := by
  rw [mem_masked]
  constructor
  · rintro ⟨hw,ha⟩ z hz
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hz
    by_cases ha0 : a=0
    · simp [ha0,marker,hw]
    have hneq : i+(a:ZMod n) ≠ i := by
      intro he
      apply ha0
      exact offsets_injective t ht i h (by simp) (by simpa using he : i+(a:ZMod n)=i+((0:ℕ):ZMod n))
    simp [marker,hneq,ha a (Nat.pos_of_ne_zero ha0) (Nat.lt_succ_iff.mp (mem_range.mp h))]
  · intro h
    refine ⟨by simpa [marker] using h i (mem_block_self t i), ?_⟩
    intro a ha hb
    have hmem : a ∈ range (t+1) := mem_range.mpr (by omega)
    have hneq : i+(a:ZMod n) ≠ i := by
      intro he
      have := offsets_injective t ht i hmem (by simp) (by simpa using he : i+(a:ZMod n)=i+((0:ℕ):ZMod n))
      omega
    simpa [marker,hneq] using h _ (Finset.mem_image.mpr ⟨a,hmem,rfl⟩)

omit [NeZero n] in
theorem marked_separated (t : ℕ) (w : ZMod n → Bool) (i j : ZMod n) (hne : i ≠ j)
    (hi : marked t w i) (hj : marked t w j) : Disjoint (block t i) (block t j) := by
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  obtain ⟨a,ha,ia⟩ := Finset.mem_image.mp hzi
  obtain ⟨b,hb,jb⟩ := Finset.mem_image.mp hzj
  have hav := mem_range.mp ha
  have hbv := mem_range.mp hb
  have step {x y : ZMod n} {u v : ℕ} (hxy : x ≠ y) (hx : marked t w x) (hy : marked t w y)
      (hvu : v ≤ u) (hut : u ≤ t) (he : x+(u:ZMod n)=y+v) : False := by
    have eq : x+((u-v:ℕ):ZMod n)=y := by rw [Nat.cast_sub hvu]; linear_combination he
    have hpos : 0 < u-v := by
      by_contra! hz
      have sz : u-v=0 := by omega
      simp [sz] at eq
      exact hxy eq
    have hh := hx.2 (u-v) hpos (by omega)
    rw [eq,hy.1] at hh
    exact Bool.noConfusion hh
  rcases le_total a b with hab|hba
  · exact step hne.symm hj hi hab (by omega) (jb.trans ia.symm)
  · exact step hne hi hj hba (by omega) (ia.trans jb.symm)

omit [NeZero n] in
theorem exactly_fits {t : ℕ} (ht : t<n) (U : Finset (ZMod n)) (w : ZMod n → Bool)
    (hm : ∀ i ∈ U, marked t w i) :
    (U.biUnion (block t)).card = U.card*(t+1) := by
  rw [Finset.card_biUnion]
  · simp [card_block t ht]
  · intro i hi j hj hij
    exact marked_separated t w i j hij (hm i hi) (hm j hj)

theorem fixed_markers_count {t : ℕ} (ht : t<n) (U : Finset (ZMod n)) :
    (Finset.univ.filter fun w : ZMod n → Bool => ∀ i ∈ U, marked t w i).card ≤ 2^(n - U.card*(t+1)) := by
  classical
  let E := Finset.univ.filter fun w : ZMod n → Bool => ∀ i ∈ U, marked t w i
  change E.card ≤ _
  by_cases he : E.Nonempty
  · obtain ⟨v,hv⟩ := he
    have hv' := (Finset.mem_filter.mp hv).2
    have sub : E ⊆ masked (U.biUnion (block t)) v := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      apply (mem_masked _ _ _).mpr
      intro z hz
      obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hz
      have h1 := (mem_masked _ _ _).mp ((marked_iff_masked t ht w i).mp (hw' i hi)) z hzi
      have h2 := (mem_masked _ _ _).mp ((marked_iff_masked t ht v i).mp (hv' i hi)) z hzi
      exact h1.trans h2.symm
    apply (Finset.card_le_card sub).trans
    rw [card_masked,exactly_fits ht U v hv',ZMod.card]
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem one_marker_count {t : ℕ} (ht : t<n) (i : ZMod n) :
    (univ.filter fun w : ZMod n → Bool => marked t w i).card = 2^(n-(t+1)) := by
  have : (univ.filter fun w : ZMod n → Bool => marked t w i) = masked (block t i) (marker i) := by
    ext w
    simp [marked_iff_masked t ht]
  rw [this,card_masked,card_block t ht,ZMod.card]

theorem pair_marker_count {t : ℕ} (ht : t<n) {i j : ZMod n} (hij : i ≠ j) :
    (univ.filter fun w : ZMod n → Bool => marked t w i ∧ marked t w j).card ≤ 2^(n-2*(t+1)) := by
  simpa [hij] using fixed_markers_count ht ({i,j}:Finset (ZMod n))

theorem good_fiber_count {t r : ℕ} (ht : t<n)
    (select : (ZMod n → Bool) → Finset (ZMod n)) (G : Finset (ZMod n → Bool))
    (S : Finset (ZMod n)) (hg : ∀ w ∈ G, ∃ U ⊆ select w, U.card = r ∧ ∀ i ∈ U, marked t w i) :
    (G.filter (fun w => select w = S)).card ≤ S.card.choose r * 2^(n-r*(t+1)) := by
  classical
  let E := fun U : Finset (ZMod n) => univ.filter fun w : ZMod n → Bool => ∀ i ∈ U, marked t w i
  have sub : (G.filter (fun w => select w=S)) ⊆ (S.powersetCard r).biUnion E := by
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨U,hu,hr,hw⟩ := hg w hw
    exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨he ▸ hu,hr⟩,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  apply (card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  calc ∑ U ∈ S.powersetCard r, (E U).card ≤ ∑ _U ∈ S.powersetCard r, 2^(n-r*(t+1)) := by
         apply sum_le_sum
         intro U hU
         simpa only [(mem_powersetCard.mp hU).2] using fixed_markers_count ht U
       _ = _ := by simp [card_powersetCard]

/-- Fixed-cardinality unordered outputs give at most log(choose(n,m)) nats. -/
theorem entropy_set_upper {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (p : Finset α → ℝ) (hn : ∑ s, p s = 1) (hp : ∀ s, 0 ≤ p s)
    (hm : ∀ s, s.card ≠ m → p s = 0) :
    ∑ s, -(p s * log (p s)) ≤ log ((Fintype.card α).choose m) := by
  apply (entropy_finite_upper (univ.powersetCard m) p hn hp _).trans_eq
  · simp [card_powersetCard]
  · intro s hs
    apply hm s
    simpa using hs

noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_sum {α : Type*} [Fintype α] (P : α → Prop) :
    ∑ x, flag (P x) = ((univ.filter P).card : ℝ) := by simp [flag]

theorem flag_mul (P Q : Prop) : flag P * flag Q = flag (P ∧ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [flag,p,q]

noncomputable def hits (t : ℕ) (w : ZMod n → Bool) : ℝ := ∑ i, flag (marked t w i)

theorem sum_hits {t : ℕ} (ht : t<n) :
    (∑ w : ZMod n → Bool, hits t w) = n * (2:ℝ)^(n-(t+1)) := by
  unfold hits
  rw [sum_comm]
  simp only [flag_sum,one_marker_count ht,Nat.cast_pow,Nat.cast_ofNat,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul]

theorem sum_hits_sq {t : ℕ} (ht : t<n) :
    (∑ w : ZMod n → Bool, (hits t w)^2) ≤ n*(2:ℝ)^(n-(t+1)) + n^2*(2:ℝ)^(n-2*(t+1)) := by
  let A : ℝ := 2^(n-(t+1))
  let B : ℝ := 2^(n-2*(t+1))
  have vertex (i j : ZMod n) : (∑ w, flag (marked t w i) * flag (marked t w j)) ≤
      (if i=j then A else 0) + B := by
    simp only [flag_mul,flag_sum]
    by_cases h : i=j
    · subst j
      simp [A, B,one_marker_count ht]
    · simp only [if_neg h,zero_add]
      dsimp [B]
      have hh := Nat.cast_le (α:=ℝ) |>.mpr (pair_marker_count ht h)
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hh
      apply le_trans _ hh
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro w hw
      simpa only [Finset.mem_filter] using hw
  have expand (w : ZMod n → Bool) : (hits t w)^2 =
      ∑ i, ∑ j, flag (marked t w i)*flag (marked t w j) := by
    simp only [hits,pow_two,Finset.sum_mul,Finset.mul_sum]
    exact sum_comm
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ j, ∑ w, flag (marked t w i)*flag (marked t w j) :=
      sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i : ZMod n, ∑ j : ZMod n, ((if i=j then A else 0)+B) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => vertex i j
    _ = _ := by simp [A,B,Finset.sum_add_distrib,nsmul_eq_mul,ZMod.card]; ring

theorem word_count : Fintype.card (ZMod n → Bool) = 2^n := by simp [ZMod.card]

theorem centered_hits {t : ℕ} (ht : 2*(t+1) ≤ n) :
    let μ := (n:ℝ)/2^(t+1)
    (∑ w : ZMod n → Bool, (hits t w-μ)^2) ≤ μ*(2:ℝ)^n := by
  intro μ
  have ht' : t < n := by omega
  have a : (2:ℝ)^(n-(t+1))*2^(t+1) = 2^n := by rw [← pow_add]; congr 1; omega
  have b : (2:ℝ)^(n-2*(t+1))*(2^(t+1))^2 = 2^n := by rw [← pow_mul,← pow_add]; congr 1; omega
  have h1 : (∑ w : ZMod n → Bool, hits t w) = μ*2^n := by
    rw [sum_hits ht',← a]
    dsimp [μ]
    field_simp
  have h2 : (∑ w : ZMod n → Bool, (hits t w)^2) ≤ (μ+μ^2)*2^n := by
    apply (sum_hits_sq ht').trans_eq
    dsimp [μ]
    rw [add_mul]
    congr 1
    · rw [← a]; field_simp
    · rw [← b]; field_simp
  have term (w : ZMod n → Bool) : (hits t w-μ)^2 = (hits t w)^2-2*μ*hits t w+μ^2 := by ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h1,sum_const,card_univ,word_count]
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith only [h2]

theorem too_few {t : ℕ} (ht : 2*(t+1) ≤ n) :
    let μ := (n:ℝ)/2^(t+1)
    ((univ.filter fun w : ZMod n → Bool => hits t w < μ/2).card : ℝ) / (2^n) ≤ 4/μ := by
  intro μ
  have hμ : 0 < μ := by dsimp [μ]; exact div_pos (Nat.cast_pos.mpr (NeZero.pos _)) (by positivity)
  have hs (w : ZMod n → Bool) : (μ/2)^2 * flag (hits t w < μ/2) ≤ (hits t w-μ)^2 := by
    by_cases h : hits t w < μ/2
    · rw [flag,if_pos h,mul_one]
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr h) (show hits t w - 3*μ/2 < 0 by linarith)]
    · simp [flag,h,sq_nonneg]
  have bound := (Finset.sum_le_sum (s:=univ) fun w _ => hs w).trans (centered_hits ht)
  rw [← Finset.mul_sum,flag_sum] at bound
  apply (div_le_div_iff₀ (by positivity) hμ).mpr
  let M : ℝ := ((univ.filter fun w : ZMod n → Bool => hits t w < μ/2).card : ℝ)
  change (μ/2)^2*M ≤ μ*(2:ℝ)^n at bound
  change M*μ ≤ 4*(2:ℝ)^n
  apply (mul_le_mul_iff_right₀ hμ).mp
  nlinarith only [bound]

/-- Counting collisions in fibers of a uniform finite experiment. -/
theorem fibers_card {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β) :
    ∑ b : β, (s.filter (fun a => f a=b)).card = s.card :=
  (Finset.card_eq_sum_card_fiberwise (f:=f) (t:=univ) (fun _ _ => mem_univ _)).symm

noncomputable def prob {α β : Type*} [Fintype α] [DecidableEq β] (G : Finset α)
    (f : α → β) (b : β) : ℝ := ((G.filter fun a => f a = b).card : ℝ)/(Fintype.card α)

theorem sum_prob {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (G : Finset α) (f : α → β) : ∑ b, prob G f b = G.card/(Fintype.card α:ℝ) := by
  unfold prob
  rw [← Finset.sum_div,← Nat.cast_sum,fibers_card]

theorem uniform_entropy_lower {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (G : Finset α) (hg : G.Nonempty) (f : α → β) {K : ℕ} (hK : 0<K)
    (bound : ∀ b, (G.filter fun a => f a=b).card ≤ K) :
    (G.card / (Fintype.card α:ℝ)) * log ((G.card:ℝ)/K) ≤ ∑ b, -(prob univ f b * log (prob univ f b)) := by
  let N : ℝ := Fintype.card α
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hcap : 0 < (K:ℝ) := by exact_mod_cast hK
  have hG : 0 < (G.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hg
  have eg := entropy_fiber_lower (prob univ f) (prob G f) (g:=(G.card:ℝ)/N) (δ:=(K:ℝ)/N)
    (by rw [sum_prob,card_univ,div_self hN.ne']) (sum_prob G f) (div_pos hG hN)
    (div_pos hcap hN) (fun _ => by unfold prob; positivity) (fun _ => by unfold prob; positivity)
    (fun b => by
      apply div_le_div_of_nonneg_right _ hN.le
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter (fun a => f a=b)
        (Finset.subset_univ G))))
    (fun b => div_le_div_of_nonneg_right (Nat.cast_le.mpr (bound b)) hN.le)
  simpa only [div_div_div_cancel_right₀ hN.ne'] using eg

/-- Positions are recorded immediately before the zero prefix. Adding one to
    every position is a fixed bijection onto the first-zero convention. -/
def long (t : ℕ) (w : ZMod n → Bool) (i : ZMod n) : Prop :=
  ∀ j ∈ range t, w ((i+1)+(j:ZMod n))=false

omit [NeZero n] in
theorem marked_long {t : ℕ} {w : ZMod n → Bool} {i : ZMod n} (h : marked t w i) : long t w i := by
  intro j hj
  have hv := mem_range.mp hj
  have hd := h.2 (j+1) (by omega) (by omega)
  convert hd using 2
  push_cast
  ring

theorem long_count {t : ℕ} (ht : t ≤ n) (i : ZMod n) :
    (univ.filter fun w : ZMod n → Bool => long t w i).card = 2^(n-t) := by
  cases t with
  | zero => simp [long]
  | succ t =>
    have h : (univ.filter fun w : ZMod n → Bool => long (t+1) w i) =
        masked (block t (i+1)) (fun _ => false) := by
      ext w
      simp only [mem_filter,mem_univ,true_and,mem_masked]
      constructor
      · intro h z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact h j hj
      · intro h j hj
        exact h _ (mem_image.mpr ⟨j,hj,rfl⟩)
    rw [h,card_masked,card_block t (by omega),ZMod.card]

noncomputable def longSet (t : ℕ) (w : ZMod n → Bool) := univ.filter (long t w)

theorem total_long {t : ℕ} (ht : t ≤ n) :
    (∑ w : ZMod n → Bool, ((longSet t w).card:ℝ)) = n*(2:ℝ)^(n-t) := by
  have h (w : ZMod n → Bool) : ((longSet t w).card:ℝ) = ∑ i,flag (long t w i) := (flag_sum _).symm
  simp_rw [h]
  rw [sum_comm]
  simp only [flag_sum,long_count ht,Nat.cast_pow,Nat.cast_ofNat,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem many_long {t m : ℕ} (ht : t ≤ n) (hm : 0 < m) :
    ((univ.filter fun w : ZMod n → Bool => m < (longSet t w).card).card:ℝ) / (2^n) ≤
       (n:ℝ)/(m*2^t) := by
  let B := univ.filter fun w : ZMod n → Bool => m < (longSet t w).card
  have term (w : ZMod n → Bool) :
      (m:ℝ)*flag (m<(longSet t w).card) ≤ ((longSet t w).card:ℝ) := by
    by_cases h : m < (longSet t w).card
    · simpa [flag,h] using (show (m:ℝ) ≤ (longSet t w).card by exact_mod_cast h.le)
    · simp [flag,h]
  have hh := Finset.sum_le_sum (s:=univ) fun w _ => term w
  rw [← Finset.mul_sum,flag_sum,total_long ht] at hh
  change (B.card:ℝ)/_ ≤ _
  have eq : @Finset.filter (ZMod n → Bool) (fun w => m < (longSet t w).card)
      (fun _ => Classical.propDecidable _) univ = B := by ext w; simp [B]
  rw [eq] at hh
  have mh : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have a : (2:ℝ)^(n-t)*2^t=2^n := by rw [← pow_add,Nat.sub_add_cancel ht]
  rw [← a]
  nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^t by positivity)]

theorem typical_certificates {t m r : ℕ} (ht : 2*(t+1) ≤ n) (hm : 0 < m)
    (hr : (r:ℝ) ≤ (n:ℝ)/2^(t+1)/2)
    (select : (ZMod n → Bool) → Finset (ZMod n))
    (ranked : ∀ w, (longSet t w).card ≤ m → ∀ i, marked t w i → i ∈ select w) :
    ∃ G : Finset (ZMod n → Bool),
      1 - (n:ℝ)/(m*2^t) - 4/((n:ℝ)/2^(t+1)) ≤ (G.card:ℝ)/2^n ∧
      ∀ w ∈ G, ∃ U ⊆ select w, U.card = r ∧ ∀ i ∈ U, marked t w i := by
  let μ := (n:ℝ)/2^(t+1)
  let B₁ := univ.filter fun w : ZMod n → Bool => m < (longSet t w).card
  let B₂ := univ.filter fun w : ZMod n → Bool => hits t w < μ/2
  let G := univ \ (B₁ ∪ B₂)
  refine ⟨G,?_,?_⟩
  · have h1 : (B₁.card:ℝ)/2^n ≤ (n:ℝ)/(m*2^t) := many_long (by omega) hm
    have h2 : (B₂.card:ℝ)/2^n ≤ 4/μ := too_few ht
    have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B₁ ∪ B₂))
    have h4 := Finset.card_union_le B₁ B₂
    have total : 2^n ≤ G.card+B₁.card+B₂.card := by
      change G.card+(B₁ ∪ B₂).card = _ at h3
      rw [card_univ,word_count] at h3
      omega
    have total' : (2:ℝ)^n ≤ (G.card:ℝ)+B₁.card+B₂.card := by exact_mod_cast total
    have frac := div_le_div_of_nonneg_right total' (show (0:ℝ)≤2^n by positivity)
    rw [div_self (by positivity),add_div,add_div] at frac
    change 1-_ - 4/μ ≤ _
    linarith
  · intro w hw
    have hb := (Finset.mem_sdiff.mp hw).2
    have hw1 : (longSet t w).card ≤ m := by
      by_contra! h
      exact hb (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hw2 : μ/2 ≤ hits t w := by
      by_contra! h
      exact hb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    let M := univ.filter fun i : ZMod n => marked t w i
    have eM : hits t w = (M.card:ℝ) := flag_sum _
    have enough : r ≤ M.card := Nat.cast_le.mp ((hr.trans hw2).trans_eq eM)
    obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq enough
    refine ⟨U,?_,hu,fun i hi => (mem_filter.mp (hU hi)).2⟩
    intro i hi
    exact ranked w hw1 i ((mem_filter.mp (hU hi)).2)

/-- Entropy under a fixed-cardinality threshold-consistent choice, in nats.
    The returned g is the probability of the good event. Both bounds are finite. -/
theorem entropy_top_locations {t m r : ℕ} (ht : 2*(t+1) ≤ n) (hm : 0 < m) (hrm : r ≤ m)
    (hr : (r:ℝ) ≤ (n:ℝ)/2^(t+1)/2)
    (hg : 0 < 1 - (n:ℝ)/(m*2^t) - 4/((n:ℝ)/2^(t+1)))
    (select : (ZMod n → Bool) → Finset (ZMod n)) (hc : ∀ w, (select w).card=m)
    (ranked : ∀ w, (longSet t w).card ≤ m → ∀ i, marked t w i → i ∈ select w) :
    let H := ∑ s, -(prob univ select s * log (prob univ select s))
    (∃ g : ℝ, 1 - (n:ℝ)/(m*2^t) - 4/((n:ℝ)/2^(t+1)) ≤ g ∧
      g*log (g*2^n/(m.choose r * (2:ℝ)^(n-r*(t+1)))) ≤ H) ∧
      H ≤ log (n.choose m) := by
  intro H
  obtain ⟨G,gm,certs⟩ := typical_certificates ht hm hr select ranked
  let g := (G.card:ℝ)/2^n
  have pos : 0 < g := hg.trans_le gm
  have hG : G.Nonempty := by
    by_contra! h
    simp [g,h] at pos
  let K := m.choose r * 2^(n-r*(t+1))
  have hK : 0<K := Nat.mul_pos (Nat.choose_pos hrm) (by positivity)
  have cap (S : Finset (ZMod n)) : (G.filter (fun w => select w=S)).card ≤ K := by
    by_cases hh : S.card=m
    · simpa only [K,hh] using good_fiber_count (by omega : t<n) select G S certs
    · have empty : G.filter (fun w => select w=S) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hh ((mem_filter.mp hw).2 ▸ hc w)
      simp [empty]
  constructor
  · refine ⟨g,gm,?_⟩
    have p := uniform_entropy_lower G hG select hK cap
    simp only [word_count,Nat.cast_pow,Nat.cast_ofNat] at p
    have he : g*2^n=(G.card:ℝ) := div_mul_cancel₀ _ (by positivity)
    simpa only [he,K,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using p
  · have hp : ∑ s, prob univ select s = 1 := by rw [sum_prob,card_univ,div_self (by positivity)]
    have zero : ∀ s : Finset (ZMod n), s.card ≠ m → prob univ select s=0 := by
      intro s hn
      have empty : (univ.filter fun w => select w=s) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hn ((mem_filter.mp hw).2 ▸ hc w)
      simp [prob,empty]
    simpa only [ZMod.card] using entropy_set_upper m (prob univ select) hp
      (fun _ => by unfold prob; positivity) zero

end RunEntropy

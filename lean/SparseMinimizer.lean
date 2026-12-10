import OMAReductions.R_mo_243757_R1

/-!
# A finite tail bound and a comparison criterion for sparse coordinate recovery

Source: https://mathoverflow.net/questions/243757
Credit: @seionwon
The finite averaging lemmas are from the signed proof of mo-243757.R1.H1,
https://github.com/seionwon/open-math-agents/blob/e1cbee26c4/proofs/mo-243757.R1.H1.lean.
The comparison theorem takes two probabilistic estimates as hypotheses.
The accompanying mathematical argument establishes those estimates using
a Fourier bound and the random 3-XORSAT core theorem.
-/

namespace OMA.SparseTime
open Finset Submodule Module OMA.S_mo_243757
open scoped BigOperators ENNReal
noncomputable section

abbrev K := ZMod 2
abbrev Draw (n k : ℕ) := ↥(ball n k)
abbrev Sample (n k t : ℕ) := Fin t → Draw n k

theorem zero_in_ball (n k : ℕ) : (0 : Vec n) ∈ ball n k := by
  classical
  simp [ball]

instance drawNonempty (n k : ℕ) : Nonempty (Draw n k) := ⟨⟨0,zero_in_ball n k⟩⟩

def average {α : Type*} [Fintype α] (f : α → ℝ) := (∑ x, f x) / Fintype.card α

theorem avg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x,f x≤g x) :
    average f ≤ average g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c)=c := by
  simp [average,Fintype.card_ne_zero]

theorem avg_ite {α : Type*} [Fintype α] (P : α→Prop) [DecidablePred P] (c : ℝ) :
    average (fun x => if P x then c else 0) =
      (((Finset.univ : Finset α).filter P).card:ℝ)/Fintype.card α*c := by
  rw [average,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

def space {n k t : ℕ} (f : Sample n k t) :=
  Submodule.span K (Set.range fun i => (f i : Vec n))

def extend {n k : ℕ} (U : Submodule K (Vec n)) (b : Draw n k) :=
  U ⊔ Submodule.span K {(b:Vec n)}

theorem space_cons {n k t : ℕ} (b : Draw n k) (f : Sample n k t) :
    space (Fin.cons (α:=fun _ : Fin (t+1) => Draw n k) b f) = extend (space f) b := by
  have es : Set.range (fun i => ((Fin.cons (α:=fun _ : Fin (t+1) => Draw n k) b f i : Draw n k):Vec n)) =
      {(b:Vec n)} ∪ Set.range (fun i => (f i:Vec n)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inl (by simp)
      · exact Or.inr ⟨j,by simp⟩
    · rintro (hz|⟨j,rfl⟩)
      · exact ⟨0,by simpa using hz.symm⟩
      · exact ⟨j.succ,by simp⟩
  rw [space,es,Submodule.span_union,sup_comm]
  rfl

theorem sample_succ {n k t : ℕ} (g : Submodule K (Vec n)→ℝ) :
    average (fun f : Sample n k (t+1) => g (space f)) =
      average (fun f : Sample n k t => average (fun b : Draw n k => g (extend (space f) b))) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (t+1) => Draw n k)
  have h := e.sum_comp (fun f => g (space f))
  have H : (∑ f : Sample n k (t+1), g (space f)) =
      ∑ f : Sample n k t, ∑ b : Draw n k, g (extend (space f) b) := by
    rw [← h,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro b _
    change g (space (Fin.cons (α:=fun _ : Fin (t+1) => Draw n k) b f)) = _
    rw [space_cons]
  unfold average
  rw [H,← Finset.sum_div]
  simp only [Fintype.card_fun,Fintype.card_fin,pow_succ,Nat.cast_mul,Nat.cast_pow,mul_inv_rev,div_eq_mul_inv]
  ring

def mass {n : ℕ} (U : Submodule K (Vec n)) : ℝ :=
  by classical exact if target n∈U then 0 else 1

theorem failure_as_average (n k t : ℕ) :
    (failure n k t).toReal = average (fun f : Sample n k t => mass (space f)) := by
  classical
  have h : average (fun f : Sample n k t => mass (space f)) =
      average (fun f : Sample n k t => if target n ∉ space f then (1:ℝ) else 0) := by
    congr 1
    funext f
    by_cases h : target n ∈ space f <;> simp [mass,h]
  rw [h,avg_ite,mul_one]
  simp [space,OMA.S_mo_243757.failure,ENNReal.toReal_div,ENNReal.toReal_pow,K]
  rfl

theorem failure_finite (n k t : ℕ) : failure n k t ≠ ⊤ := by
  classical
  have b : (ball n k).card ≠ 0 := (Finset.card_pos.mpr ⟨_,zero_in_ball n k⟩).ne'
  unfold OMA.S_mo_243757.failure
  apply ENNReal.div_ne_top
  · simp
  · exact pow_ne_zero _ (by exact_mod_cast b)

theorem target_in_ball {n k : ℕ} (hn : 0<n) (hk : 0<k) : target n ∈ ball n k := by
  classical
  let i : Fin n := ⟨0,hn⟩
  have hsub : (univ.filter fun j : Fin n => target n j ≠ 0) ⊆ {i} := by
    intro j hj
    apply mem_singleton.mpr
    apply Fin.ext
    by_contra h
    exact (mem_filter.mp hj).2 (if_neg h)
  exact mem_filter.mpr ⟨mem_univ _, (card_le_card hsub).trans (by rw [card_singleton]; omega)⟩

def missFactor (n k : ℕ) : ℝ :=
  (Fintype.card (Draw n k)-1 : ℕ) / (Fintype.card (Draw n k) : ℝ)

theorem missFactor_mem (n k : ℕ) : 0 ≤ missFactor n k ∧ missFactor n k < 1 := by
  have h := Fintype.card_pos (α:=Draw n k)
  constructor
  · unfold missFactor; positivity
  · unfold missFactor
    rw [div_lt_one (by exact_mod_cast h)]
    exact_mod_cast (show Fintype.card (Draw n k)-1<Fintype.card (Draw n k) by omega)

theorem direct_hit_step {n k : ℕ} (hn : 0<n) (hk : 0<k) (t : ℕ) :
    (failure n k (t+1)).toReal ≤ missFactor n k*(failure n k t).toReal := by
  classical
  let a : Draw n k := ⟨target n,target_in_ball hn hk⟩
  rw [failure_as_average,failure_as_average,sample_succ]
  have factor : ∀ f : Sample n k t,
      average (fun b : Draw n k => mass (extend (space f) b)) ≤ missFactor n k * mass (space f) := by
    intro f
    calc
      _ ≤ average (fun b : Draw n k => if b ≠ a then mass (space f) else 0) := by
        apply avg_mono
        intro b
        by_cases hb : b=a
        · subst b
          have he : target n ∈ extend (space f) a :=
            (le_sup_right : Submodule.span K {(a:Vec n)} ≤ extend (space f) a)
              (Submodule.subset_span (Set.mem_singleton _))
          simp [mass,he]
        · simp only [if_pos hb]
          by_cases hh : target n ∈ space f
          · have he : target n ∈ extend (space f) b := (le_sup_left : space f ≤ extend (space f) b) hh
            simp [mass,hh,he]
          · by_cases he : target n ∈ extend (space f) b <;> simp [mass,hh,he]
      _ = _ := by
        rw [avg_ite]
        have eq : (univ.filter fun b : Draw n k => b ≠ a) = univ.erase a := by ext b;simp
        simp [eq,missFactor]
  calc
    _ ≤ average (fun f : Sample n k t => missFactor n k * mass (space f)) := avg_mono factor
    _ = _ := by simp only [average,← Finset.mul_sum];ring

theorem no_direct_hit {n k : ℕ} (hn : 0<n) (hk : 0<k) (t : ℕ) :
    (failure n k t).toReal ≤ missFactor n k^t := by
  induction t with
  | zero =>
    rw [pow_zero,failure_as_average,←avg_const (α:=Sample n k 0) 1]
    apply avg_mono
    intro f
    classical
    by_cases h : target n ∈ space f <;> simp [mass,h]
  | succ t ih =>
    rw [pow_succ']
    exact (direct_hit_step hn hk t).trans (mul_le_mul_of_nonneg_left ih (missFactor_mem n k).1)

theorem mean_finite {n k : ℕ} (hk : 0<k) (hkn : k≤n) : mean n k ≠ ⊤ := by
  obtain ⟨h0,h1⟩ := missFactor_mem n k
  have hs := summable_geometric_of_lt_one h0 h1
  have hb : mean n k ≤ ENNReal.ofReal (∑' t : ℕ, missFactor n k^t) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun t : ℕ => pow_nonneg h0 t) hs]
    unfold mean
    apply ENNReal.tsum_le_tsum
    intro t
    rw [← ENNReal.ofReal_toReal (failure_finite n k t)]
    exact ENNReal.ofReal_le_ofReal (no_direct_hit (hk.trans_le hkn) hk t)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

end
end OMA.SparseTime

namespace OMA.SparseTime
open Filter Finset OMA.S_mo_243757
open scoped BigOperators Asymptotics ENNReal

theorem failure_antitone (n k : ℕ) : Antitone fun t => (failure n k t).toReal := by
  apply antitone_nat_of_succ_le
  intro t
  rw [failure_as_average,failure_as_average,sample_succ]
  apply avg_mono
  intro f
  rw [← avg_const (α:=Draw n k) (mass (space f))]
  apply avg_mono
  intro b
  classical
  by_cases h : target n ∈ space f
  · have h' : target n ∈ extend (space f) b := (le_sup_left : space f ≤ extend (space f) b) h
    simp [mass,h,h']
  · by_cases h' : target n ∈ extend (space f) b <;> simp [mass,h,h']

theorem tail_lower_mean {n k : ℕ} (hk : 0<k) (hkn : k≤n) (t : ℕ) :
    ((t:ℝ)+1)*(failure n k t).toReal ≤ (mean n k).toReal := by
  have h := Finset.sum_le_sum (s:=range (t+1)) (f:=fun _ => (failure n k t).toReal)
    (g:=fun j => (failure n k j).toReal)
    fun j hj => failure_antitone n k (show j≤t by simpa using Finset.mem_range.mp hj)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at h
  have hb : ∑ j ∈ range (t+1), failure n k j ≤ mean n k :=
    ENNReal.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have hf := ne_top_of_le_ne_top (mean_finite hk hkn) hb
  have bound := (ENNReal.toReal_le_toReal hf (mean_finite hk hkn)).mpr hb
  rw [ENNReal.toReal_sum (fun j _ => failure_finite n k j)] at bound
  exact h.trans bound

/-- The failure probability after floor(0.999 n) draws suffices. -/
theorem compare_three
    (logs : ∀ k : ℕ → ℕ,
      (fun n => (k n:ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      ∀ᶠ n : ℕ in atTop, (999/1000:ℝ) ≤ (failure n (k n) (999*n/1000)).toReal)
    (triples : ∀ᶠ n : ℕ in atTop, (mean n 3).toReal ≤ (987/1000:ℝ)*n) :
    ¬ OMA.R_mo_243757_R1.H2 := by
  rintro ⟨k,hmin,hθ⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((logs k hθ).and triples)
  let n := max N 3
  have hn : 3 ≤ n := le_max_right _ _
  have hn0 : 0<n := by omega
  obtain ⟨hk,hkn,optimal⟩ := hmin n hn0
  obtain ⟨hf,hu⟩ := hN n (le_max_left _ _)
  have hm : (mean n (k n)).toReal ≤ (mean n 3).toReal :=
    (ENNReal.toReal_le_toReal (mean_finite hk hkn) (mean_finite (by decide : 0<3) hn)).mpr
      (optimal 3 (by decide) hn)
  have hs := tail_lower_mean hk hkn (999*n/1000)
  have hi : 999*n < (999*n/1000+1)*1000 := by omega
  have hi' : (999:ℝ)*n < (((999*n/1000:ℕ):ℝ)+1)*1000 := by exact_mod_cast hi
  have hpositive : 0<(n:ℝ) := by exact_mod_cast hn0
  have hg := mul_le_mul_of_nonneg_left hf (show 0≤((999*n/1000:ℕ):ℝ)+1 by positivity)
  nlinarith

/-- Excluding all diverging admissible sequences bounds every minimizing radius. -/
theorem bounded_all_minimizers
    (growing : ∀ (d k : ℕ → ℕ), Tendsto d atTop atTop → Tendsto k atTop atTop →
      (∀ i, 0<k i ∧ k i≤d i) →
      ∀ᶠ i : ℕ in atTop, (999/1000:ℝ) ≤
        (failure (d i) (k i) (999*d i/1000)).toReal)
    (triples : ∀ᶠ n : ℕ in atTop, (mean n 3).toReal ≤ (987/1000:ℝ)*n) :
    ∃ K : ℕ, ∀ n k : ℕ, 0<k → k≤n →
      (∀ j : ℕ, 1≤j → j≤n → mean n k ≤ mean n j) → k≤K := by
  classical
  by_contra! h
  choose d k hk hkn opt above using h
  have tk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with i hi
    exact hi.trans (above i).le
  have td : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with i hi
    exact (hi.trans (above i).le).trans (hkn i)
  have event := (growing d k td tk (fun i => ⟨hk i,hkn i⟩)).and (td.eventually triples)
  obtain ⟨i,hi,ht⟩ := (event.and (td.eventually_ge_atTop 3)).exists
  obtain ⟨hf,hu⟩ := hi
  have hm : (mean (d i) (k i)).toReal ≤ (mean (d i) 3).toReal :=
    (ENNReal.toReal_le_toReal (mean_finite (hk i) (hkn i)) (mean_finite (by decide : 0<3) ht)).mpr
      (opt i 3 (by decide) ht)
  have hs := tail_lower_mean (hk i) (hkn i) (999*d i/1000)
  have rounded : 999*d i < (999*d i/1000+1)*1000 := by omega
  have hr : (999:ℝ)*d i < (((999*d i/1000:ℕ):ℝ)+1)*1000 := by exact_mod_cast rounded
  have hn : 0<(d i:ℝ) := by exact_mod_cast (hk i).trans_le (hkn i)
  have hg := mul_le_mul_of_nonneg_left hf (show 0≤((999*d i/1000:ℕ):ℝ)+1 by positivity)
  nlinarith

theorem root_of_no_minimizer (h : ¬ OMA.R_mo_243757_R1.H2) :
    ¬ (type_of% @OMA.S_mo_243757.main) := by
  rintro ⟨_,_,k,hm,hlog,_⟩
  exact h ⟨k,hm,hlog⟩

end OMA.SparseTime

import WalkExitProcess

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def window (a b n : ℕ) : Finset ℤ :=
  Finset.Icc (1-(n : ℤ)-a) ((n : ℤ)+b-1)

theorem sub_max {p : PMF ℤ} {a b n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (g : ℤ → ℝ) (B : ℝ)
    (hl : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), g x ≤ B)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), g x ≤ B)
    (hi : ∀ x ∈ Ioo (-(n : ℤ)) n, g x ≤ ∑ j ∈ band a b, (p j).toReal*g (x+j)) :
    ∀ x ∈ window a b n, g x≤B := by
  classical
  let I := window a b n
  have hzI : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image I g ⟨0,hzI⟩
  let J := I.filter (fun i => g i = g u)
  have huJ : u∈J := Finset.mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨w,hw,hlast⟩ := Finset.exists_max_image J id ⟨u,huJ⟩
  obtain ⟨hwI,hew⟩ := Finset.mem_filter.mp hw
  have hwab := Finset.mem_Icc.mp hwI
  suffices hB : g w ≤ B by
    intro x hx
    exact (hmax x hx).trans (hew ▸ hB)
  by_contra! hB
  have hwi : w ∈ Ioo (-(n : ℤ)) n := by
    constructor
    · by_contra! h
      exact (not_le_of_gt hB) (hl w ⟨hwab.1,h⟩)
    · by_contra! h
      exact (not_le_of_gt hB) (hr w ⟨h,hwab.2⟩)
  have hwl := hwi.1
  have hwr := hwi.2
  have hnext : ∀ j ∈ band a b, w+j ∈ I := by
    intro j hj
    have hjs := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hle : ∀ j ∈ band a b, g (w+j)≤g w := fun j hj => hew ▸ hmax _ (hnext j hj)
  have hbl : (b : ℤ)∈band a b := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hlt : g (w+b)<g w := by
    apply lt_of_le_of_ne (hle _ hbl)
    intro h
    have hnJ : w+b∈J := Finset.mem_filter.mpr ⟨hnext _ hbl,h.trans hew⟩
    have hbound : w+(b : ℤ)≤w := hlast _ hnJ
    omega
  have hgt := Finset.sum_lt_sum (s:=band a b) (f:=fun j => (p j).toReal*g (w+j))
    (g:=fun j => (p j).toReal*g w)
    (fun j hj => mul_le_mul_of_nonneg_left (hle j hj) ENNReal.toReal_nonneg)
    ⟨(b : ℤ),hbl,mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos hpb (p.apply_ne_top _))⟩
  rw [←Finset.sum_mul,band_total hp,one_mul] at hgt
  exact (not_lt_of_ge (hi w hwi)) hgt

theorem harmonic_unique {a b n : ℕ} {p : PMF ℤ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (h : ℤ → ℝ)
    (hl : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), h x= -1)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), h x=1)
    (hi : ∀ x ∈ Ioo (-(n : ℤ)) n, h x=∑ j ∈ band a b, (p j).toReal*h (x+j)) :
    ∀ x ∈ window a b n, h x=signed p n x := by
  have hs := fun x (hx : x ∈ Ioo (-(n : ℤ)) n) => signed_step hp hx.1 hx.2
  have hle (f g : ℤ → ℝ)
      (hf : ∀ x ∈ Ioo (-(n : ℤ)) n, f x=∑ j ∈ band a b, (p j).toReal*f (x+j))
      (hg : ∀ x ∈ Ioo (-(n : ℤ)) n, g x=∑ j ∈ band a b, (p j).toReal*g (x+j))
      (h₁ : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), f x=g x)
      (h₂ : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), f x=g x) :
      ∀ x ∈ window a b n, f x ≤ g x := by
    have he := sub_max hn hb hp hpb (fun x => f x-g x) 0
      (fun x hx => by simp [h₁ x hx]) (fun x hx => by simp [h₂ x hx]) (by
        intro x hx
        simp only [mul_sub,Finset.sum_sub_distrib,←hf x hx,←hg x hx,le_refl])
    exact fun x hx => sub_nonpos.mp (he x hx)
  have he₁ := fun x (hx : x∈Icc (1-(n : ℤ)-a) (-(n : ℤ))) =>
    (hl x hx).trans (signed_left hn p hx.2).symm
  have he₂ := fun x (hx : x∈Icc (n : ℤ) ((n : ℤ)+b-1)) =>
    (hr x hx).trans (signed_right hn p hx.1).symm
  intro x hx
  exact le_antisymm (hle _ _ hi hs he₁ he₂ x hx)
    (hle _ _ hs hi (fun i h => (he₁ i h).symm) (fun i h => (he₂ i h).symm) x hx)

theorem signed_zero_iff (p : PMF ℤ) (n : ℕ) :
    signed p n 0=0 ↔ law p (event n 1 0)=law p (event n (-1) 0) := by
  rw [signed,sub_eq_zero,ENNReal.toReal_eq_toReal_iff' (prob_ne_top _ _ _ _) (prob_ne_top _ _ _ _)]
  rfl

/-- The finite boundary data suffice to identify the two infinite-path exit measures. -/
theorem fair_of_dirichlet {a b n : ℕ} {p : PMF ℤ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (h : ℤ → ℝ)
    (hl : ∀ x ∈ Icc (1-(n : ℤ)-a) (-(n : ℤ)), h x= -1)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ)+b-1), h x=1)
    (hi : ∀ x ∈ Ioo (-(n : ℤ)) n, h x=∑ j ∈ band a b, (p j).toReal*h (x+j))
    (h0 : h 0=0) : law p (event n 1 0)=law p (event n (-1) 0) := by
  apply (signed_zero_iff p n).1
  have hh := harmonic_unique hn hb hp hpb h hl hr hi 0 (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  exact hh.symm.trans h0

end OMA.IntervalWalk

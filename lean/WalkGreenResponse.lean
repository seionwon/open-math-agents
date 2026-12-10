import WalkExitDirichlet

namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped BigOperators ENNReal

abbrev OpenSite (n : ℕ) := ↥(Finset.Ioo (-(n : ℤ)) n)
abbrev SiteValues (n : ℕ) := OpenSite n → ℝ

noncomputable def siteAt (n : ℕ) (z : ℤ) : SiteValues n →ₗ[ℝ] ℝ :=
  if hz : z∈Finset.Ioo (-(n : ℤ)) n then LinearMap.proj ⟨z,hz⟩ else 0

theorem at_inside {n : ℕ} (x : OpenSite n) (v : SiteValues n) : siteAt n x v=v x := by
  simp [siteAt,x.property]

theorem at_outside {n : ℕ} {z : ℤ} (v : SiteValues n) (h : z ≤ -(n : ℤ) ∨ (n : ℤ) ≤ z) :
    siteAt n z v=0 := by
  have hout : z∉Finset.Ioo (-(n : ℤ)) n := by simp only [Finset.mem_Ioo]; omega
  simp [siteAt,hout]

noncomputable def killed (p : PMF ℤ) (a b n : ℕ) : SiteValues n →ₗ[ℝ] SiteValues n :=
  LinearMap.pi fun i => (LinearMap.proj i : SiteValues n →ₗ[ℝ] ℝ) -
    ∑ j ∈ band a b, (p j).toReal • siteAt n ((i : ℤ)+j)

theorem killed_apply (p : PMF ℤ) (a b n : ℕ) (v : SiteValues n) (x : OpenSite n) :
    killed p a b n v x=v x-∑ j ∈ band a b, (p j).toReal*siteAt n ((x : ℤ)+j) v := by
  simp [killed,smul_eq_mul]

theorem killed_injective {p : PMF ℤ} {a b n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) :
    Function.Injective (killed p a b n) := by
  suffices h : ∀ v : SiteValues n, killed p a b n v=0 → v=0 by
    intro u v huv
    exact sub_eq_zero.mp (h (u-v) (by rw [map_sub,huv,sub_self]))
  intro v hv
  let g z := siteAt n z v
  have hl (z : ℤ) (hz : z ≤ -(n : ℤ)) : g z=0 := at_outside v (Or.inl hz)
  have hr (z : ℤ) (hz : (n : ℤ) ≤ z) : g z=0 := at_outside v (Or.inr hz)
  have harm (z : ℤ) (hz : z∈Ioo (-(n : ℤ)) n) :
      g z=∑ j ∈ band a b, (p j).toReal*g (z+j) := by
    let x : OpenSite n := ⟨z,Finset.mem_Ioo.mpr hz⟩
    have he:=congrFun hv x
    rw [killed_apply] at he
    have hx : g z=v x := at_inside x v
    rw [hx]; exact sub_eq_zero.mp he
  have hle:=sub_max hn hb hp hpb g 0 (fun z h => (hl z h.2).le) (fun z h => (hr z h.1).le)
    (fun z h => (harm z h).le)
  have hge:=sub_max hn hb hp hpb (fun z => -g z) 0 (fun z h => by simp [hl z h.2])
    (fun z h => by simp [hr z h.1]) (fun z h => by simp only [mul_neg,Finset.sum_neg_distrib,←harm z h,le_refl])
  funext x
  have hsite:=Finset.mem_Ioo.mp x.property
  have hw : (x : ℤ)∈window a b n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  exact (at_inside x v).symm.trans (le_antisymm (hle _ hw) (neg_nonpos.mp (hge _ hw)))

noncomputable def greenAtZero {p : PMF ℤ} {a b n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) : SiteValues n →ₗ[ℝ] ℝ :=
  let e := LinearEquiv.ofBijective (killed p a b n) ⟨killed_injective hn hb hp hpb,
    LinearMap.injective_iff_surjective.mp (killed_injective hn hb hp hpb)⟩
  (LinearMap.proj ⟨0,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩⟩).comp e.symm.toLinearMap

theorem green_killed {p : PMF ℤ} {a b n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (v : SiteValues n) :
    greenAtZero hn hb hp hpb (killed p a b n v)=v ⟨0,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩⟩ := by
  let e := LinearEquiv.ofBijective (killed p a b n) ⟨killed_injective hn hb hp hpb,
    LinearMap.injective_iff_surjective.mp (killed_injective hn hb hp hpb)⟩
  exact congrFun (e.symm_apply_apply v) _

/-- The killed inverse converts a pointwise Dirichlet residual into the
difference from the true signed exit law at the origin. -/
theorem green_residual {p : PMF ℤ} {a b n : ℕ} (hn : 0<n) (hb : 0<b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hpb : p b≠0) (f : ℤ → ℝ)
    (hl : ∀ z, z ≤ -(n : ℤ) → f z= -1) (hr : ∀ z, (n : ℤ) ≤ z → f z=1) :
    greenAtZero hn hb hp hpb (fun x => (∑ j ∈ band a b, (p j).toReal*f ((x : ℤ)+j))-f x)
      = signed p n 0-f 0 := by
  let v (x : OpenSite n) := signed p n x-f x
  have hext (z : ℤ) : siteAt n z v=signed p n z-f z := by
    by_cases h : z∈Finset.Ioo (-(n : ℤ)) n
    · exact at_inside ⟨z,h⟩ v
    · have hs : z ≤ -(n : ℤ) ∨ (n : ℤ) ≤ z := by simp only [Finset.mem_Ioo] at h; omega
      rw [at_outside v hs]
      rcases hs with hh|hh
      · rw [signed_left hn p hh,hl z hh,sub_self]
      · rw [signed_right hn p hh,hr z hh,sub_self]
  have he : killed p a b n v = fun x : OpenSite n => (∑ j ∈ band a b, (p j).toReal*f ((x : ℤ)+j))-f x := by
    funext x
    have hsite:=Finset.mem_Ioo.mp x.property
    rw [killed_apply]
    simp_rw [hext,mul_sub,Finset.sum_sub_distrib]
    dsimp only [v]
    rw [←signed_step hp hsite.1 hsite.2]
    ring
  rw [←he,green_killed]

end OMA.IntervalWalk

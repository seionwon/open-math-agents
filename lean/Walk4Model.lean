import Mathlib

namespace OMA.Walk4

structure Law where
  p₁ : ℝ
  p₂ : ℝ
  p₃ : ℝ
  p₄ : ℝ
  q₁ : ℝ
  q₂ : ℝ
  q₃ : ℝ
  q₄ : ℝ

namespace Law
def mass (v : Law) := v.p₁+v.p₂+v.p₃+v.p₄+v.q₁+v.q₂+v.q₃+v.q₄
def nonneg (v : Law) := 0 ≤ v.p₁ ∧ 0 ≤ v.p₂ ∧ 0 ≤ v.p₃ ∧ 0 ≤ v.p₄ ∧
  0 ≤ v.q₁ ∧ 0 ≤ v.q₂ ∧ 0 ≤ v.q₃ ∧ 0 ≤ v.q₄
def mean (v : Law) := v.p₁-v.q₁+2*(v.p₂-v.q₂)+3*(v.p₃-v.q₃)+4*(v.p₄-v.q₄)
def step (v : Law) (h : ℤ → ℝ) (x : ℤ) :=
  v.p₁*h (x+1)+v.p₂*h (x+2)+v.p₃*h (x+3)+v.p₄*h (x+4)+
  v.q₁*h (x-1)+v.q₂*h (x-2)+v.q₃*h (x-3)+v.q₄*h (x-4)

/-- A harmonic signed-exit function vanishes at the starting point. -/
def FairAt (v : Law) (n : ℤ) : Prop :=
  ∃ h : ℤ → ℝ, h 0=0 ∧ (∀ x, x ≤ -n → h x = -1) ∧ (∀ x, n ≤ x → h x = 1) ∧
    ∀ x, -n < x → x < n → v.mass*h x = v.step h x

def flip (v : Law) : Law := ⟨v.q₁,v.q₂,v.q₃,v.q₄,v.p₁,v.p₂,v.p₃,v.p₄⟩
@[simp] theorem flip_flip (v : Law) : v.flip.flip = v := rfl
@[simp] theorem mass_flip (v : Law) : v.flip.mass = v.mass := by simp only [flip,mass]; ring
@[simp] theorem mean_flip (v : Law) : v.flip.mean = -v.mean := by simp only [flip,mean]; ring
theorem nonneg_flip {v : Law} (hv : v.nonneg) : v.flip.nonneg := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := hv
  exact ⟨e,f,g,h,a,b,c,d⟩

theorem fair_flip {v : Law} {n : ℤ} (hv : v.FairAt n) : v.flip.FairAt n := by
  obtain ⟨h,h₀,hl,hr,hs⟩ := hv
  refine ⟨fun x => -h (-x),by simp [h₀],?_,?_,?_⟩
  · intro x hx; simp [hr (-x) (by omega)]
  · intro x hx; simp [hl (-x) (by omega)]
  · intro x hx hy
    have he := hs (-x) (by omega) (by omega)
    rw [mass_flip]
    simp only [step,flip,neg_add,neg_sub] at *
    convert congrArg Neg.neg he using 1 <;> ring_nf

end Law
end OMA.Walk4

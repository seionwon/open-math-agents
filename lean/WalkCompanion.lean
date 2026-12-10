import Mathlib

/-! A reversible companion map realizes all integer shifts of a finite harmonic recurrence. -/
namespace OMA.IntervalWalk.Companion
open scoped BigOperators

variable {d : ℕ} [NeZero d]
abbrev V (d : ℕ) := Fin d → ℝ

def shift (c : V d) : V d →ₗ[ℝ] V d := (LinearRecurrence.mk d c).tupleSucc

omit [NeZero d] in
theorem shift_low (c x : V d) (i : Fin d) (h : i.val+1<d) :
    shift c x i = x ⟨i.val+1,h⟩ := by simp [shift,LinearRecurrence.tupleSucc,h]
omit [NeZero d] in
theorem shift_high (c x : V d) (i : Fin d) (h : d ≤ i.val+1) :
    shift c x i=∑ j, c j*x j := by simp [shift,LinearRecurrence.tupleSucc,not_lt.mpr h]

def lastIndex (d : ℕ) [NeZero d] : Fin d := ⟨d-1,by have := NeZero.pos d; omega⟩

theorem injective_shift (c : V d) (hc : c 0≠0) : Function.Injective (shift c) := by
  intro x y h
  have he (i : Fin d) (hi : i≠0) : x i=y i := by
    have hpos : 0 < i.val := by
      by_contra! hp; exact hi (Fin.ext (by simpa using hp))
    let j : Fin d := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : j.val+1<d := by dsimp [j]; have := i.isLt; omega
    have hh := congrFun h j
    rw [shift_low _ _ _ hj,shift_low _ _ _ hj] at hh
    have hi' : (⟨j.val+1,hj⟩ : Fin d)=i := Fin.ext (by dsimp [j]; omega)
    simpa only [hi'] using hh
  have hd := NeZero.pos d
  have hh := congrFun h (lastIndex d)
  have hlast : d ≤ (lastIndex d).val+1 := by dsimp [lastIndex]; omega
  rw [shift_high _ _ _ hlast,shift_high _ _ _ hlast] at hh
  have hzero : ∑ i, c i*(x i-y i)=0 := by simpa [mul_sub,Finset.sum_sub_distrib] using sub_eq_zero.mpr hh
  have hz : c 0*(x 0-y 0)=0 := by
    rw [←hzero]
    symm
    apply Finset.sum_eq_single 0
    · intro i _ hi; simp [he i hi]
    · simp
  have hp := (mul_eq_zero.mp hz).resolve_left hc
  funext i
  by_cases hi : i=0
  · simpa [hi] using sub_eq_zero.mp hp
  · exact he i hi

noncomputable def transfer (c : V d) (hc : c 0≠0) : V d ≃ₗ[ℝ] V d :=
  LinearEquiv.ofBijective (shift c) ⟨injective_shift c hc,
    (LinearMap.injective_iff_surjective (f := shift c)).mp (injective_shift c hc)⟩

theorem navigate (c : V d) (hc : c 0≠0) (x : V d) (k : ℕ) (i : Fin d)
    (h : i.val+k<d) :
    ((transfer c hc)^k) x i = x ⟨i.val+k,h⟩ := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',LinearEquiv.mul_apply]
    change shift c _ i=_
    have hi : i.val+1<d := by omega
    rw [shift_low _ _ _ hi,ih ⟨i.val+1,hi⟩ (by dsimp; omega)]
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- The solution evaluated at an integer site, as a linear form on its d initial coordinates. -/
noncomputable def eval (c : V d) (hc : c 0≠0) (z : ℤ) : V d →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0).comp ((transfer c hc)^z).toLinearMap

theorem eval_add (c : V d) (hc : c 0≠0) (z : ℤ) (i : Fin d) (x : V d) :
    eval c hc (z+i.val) x=((transfer c hc)^z) x i := by
  change ((transfer c hc)^(z+i.val)) x 0=_
  rw [add_comm,zpow_add,LinearEquiv.mul_apply,zpow_natCast]
  have h := navigate c hc (((transfer c hc)^z) x) i.val 0 (by simp)
  simpa only [Fin.val_zero,zero_add,Fin.eta] using h

theorem eval_recurrence (c : V d) (hc : c 0≠0) (z : ℤ) (x : V d) :
    eval c hc (z+d) x = ∑ i : Fin d, c i*eval c hc (z+i.val) x := by
  have hd := NeZero.pos d
  have ht : z+(d : ℤ)=(z+1)+(lastIndex d).val := by dsimp [lastIndex]; omega
  rw [ht,eval_add,add_comm z 1,zpow_add,zpow_one,LinearEquiv.mul_apply]
  change shift c _ (lastIndex d)=_
  rw [shift_high _ _ _ (by dsimp [lastIndex]; omega)]
  simp_rw [eval_add]

theorem eval_translate (c : V d) (hc : c 0≠0) (z s : ℤ) (x : V d) :
    eval c hc (z+s) x = eval c hc z (((transfer c hc)^s) x) := by
  change ((transfer c hc)^(z+s)) x 0=_
  rw [zpow_add,LinearEquiv.mul_apply]; rfl

end OMA.IntervalWalk.Companion

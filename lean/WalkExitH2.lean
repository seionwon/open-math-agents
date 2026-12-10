import OMAReductions.R_mo_195198_R1
import WalkFiniteTests

/-- The integer-shift determinant test in the proposed reduction of MathOverflow 195198. -/
theorem OMA.IntervalWalk.reduction_H2 : OMA.R_mo_195198_R1.H2 := by
  intro p a b ha hb hp hpa hpb
  exact OMA.IntervalWalk.finite_test ha hb hp hpa hpb

#print axioms OMA.IntervalWalk.reduction_H2
#print axioms OMA.IntervalWalk.eventual_fair_all

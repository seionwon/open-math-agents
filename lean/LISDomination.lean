import LISPrepend
import LISTableau

/-! The uniform integrable bound for the positive survival functions of
the smallest starting value of a longest increasing subsequence. -/
theorem OMA.LISTableaux.domination : OMA.R_mo_510614_R1.H2 :=
  OMA.R_mo_510614_R1_H2_R1.main OMA.LISPrefixes.pairs_bound OMA.LISTableaux.tableaux_bound

#print axioms OMA.LISPrefixes.pairs_bound
#print axioms OMA.LISTableaux.tableaux_bound
#print axioms OMA.LISTableaux.domination

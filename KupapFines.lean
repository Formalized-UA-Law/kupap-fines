import KupapFines.Basic
import KupapFines.Generated

open KupapFines.Generated

/-
`lake build` elaborates every theorem.
These commands record the axioms of one theorem of each kind.
`tools/verify.py` prints the axioms of every theorem.
-/

#print axioms ranges_ordered
#print axioms fixed_equal
#print axioms maxima_wf
#print axioms ceilings_wf
#print axioms rates_wf
#print axioms range_count

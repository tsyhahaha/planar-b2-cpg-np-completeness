import SourceCNFBridge
import FullDegreeBound

/-! The computed augmented graph for an arbitrary actual SAT input:
every CPG representation implies satisfiability of that input, and the graph
is simple with maximum degree ten. This is the reverse implication only. -/

set_option autoImplicit false

namespace CPGSourceCNF
open Complexity.SAT

theorem full_drawing_implies_sat (f : CNF)
    (D : CPGSATCore.FullDrawing (normalized f)) : Satisfiable f :=
  (normalized_satisfiable_iff f).mp D.source_satisfiable

theorem full_degree_le_ten (f : CNF) (x : (normalized f).FullVertex) :
    (Finset.univ.filter (fun y => (normalized f).fullAdj x y = true)).card ≤ 10 :=
  (normalized f).full_degree_le_ten x

theorem full_no_loop (f : CNF) (x : (normalized f).FullVertex) :
    (normalized f).fullAdj x x = false := (normalized f).full_no_loop x

theorem full_symmetric (f : CNF) (x y : (normalized f).FullVertex) :
    (normalized f).fullAdj x y = (normalized f).fullAdj y x :=
  (normalized f).full_symmetric x y

#print axioms full_drawing_implies_sat
#print axioms full_degree_le_ten
#print axioms full_no_loop
#print axioms full_symmetric

end CPGSourceCNF

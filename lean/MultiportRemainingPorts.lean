import MultiportOrbits

/-! Replacing one node preserves the complete ordered port interface of any
other source node. This supplies the interface needed for repeated replacement.
No new assumption on a later node's rotation is introduced. -/

set_option autoImplicit false

namespace CPGMultiportRemainingPorts
open Complexity Complexity.Planar CPGMultiportBoundary CPGMultiportSplice

variable {n m r s : Nat} (G : Hypermap n) (Q : Hypermap m)
  (A : NodePorts G r) (B : LeafPorts Q r) (D : NodePorts G s)
  (he : Function.Involutive G.edge) (hq : Function.Involutive Q.edge)
  (hd : ∀ i j, A.dart i≠D.dart j)

include hd in
theorem old_selected_none (i : Fin r) : D.index (A.dart i)=none := by
  cases h : D.index (A.dart i) with
  | none => rfl
  | some j => exact False.elim (hd i j (D.toPorts.dart_of_index h).symm)

include hd in
theorem other_selected_none (j : Fin s) : A.index (D.dart j)=none := by
  cases h : A.index (D.dart j) with
  | none => rfl
  | some i => exact False.elim (hd i j (A.toPorts.dart_of_index h))

def preserved : NodePorts (splice G Q A B he hq) s where
  dart := fun i => Fin.castAdd m (D.dart i)
  index := Fin.addCases D.index (fun _ => none)
  index_spec := by
    intro x i
    induction x using Fin.addCases with
    | left x => simp [D.toPorts.index_spec]
    | right y =>
      simp
      intro h
      have hv := congrArg Fin.val h
      have hi := (D.dart i).isLt
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
  order := D.order
  root := D.root
  same := by
    intro i
    exact CPGMultiportOrbits.old_node_orbit G Q A B he hq
      (other_selected_none G A D hd D.root) (D.same i)
  rotate := by
    intro x
    induction x using Fin.addCases with
    | left x =>
      cases hx : A.index x with
      | none => simp only [node_old,hx,Fin.addCases_left,D.rotate]
      | some i =>
        have hi := A.toPorts.dart_of_index hx
        have ho := old_selected_none G A D hd i
        rw [hi] at ho
        simp [hx,ho]
    | right y =>
      cases hy : B.index y with
      | none => simp [hy]
      | some i => simp [hy,old_selected_none G A D hd i]

@[simp] theorem preserved_dart (i : Fin s) :
    (preserved G Q A B D he hq hd).dart i=Fin.castAdd m (D.dart i) := rfl

@[simp] theorem preserved_order : (preserved G Q A B D he hq hd).order=D.order := rfl

#print axioms preserved
#print axioms preserved_dart
#print axioms preserved_order

end CPGMultiportRemainingPorts

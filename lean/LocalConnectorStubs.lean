import CoreTemplatePorts

/-! Exact finite node-window scaffolds. Each port has a length-100 outward
stub; a one-port may additionally carry either unit tail. This checks all
three-port choices and all eight template symmetries. Extending this local
certificate to the actual global routes is a separate obligation. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

namespace CPGLocalConnectorStubs
open CPGCoordinateCertificate CPGCorePortGeometry CPGCoreTemplatePorts
open CPGCoreTemplateCoverage CPGCoreTemplateSymmetry

def outer (i : Fin 6) (j : Fin 3) (s : Fin 8) : Point :=
  let p := tip i j s
  match (direction s (baseDirection i j)).val with
  | 0 => (p.1,p.2-100)
  | 1 => (p.1+100,p.2)
  | 2 => (p.1,p.2+100)
  | _ => (p.1-100,p.2)

def stub (i : Fin 6) (j : Fin 3) (s : Fin 8) (c : Fin 3) : Path :=
  if c = 0 then [outer i j s,tip i j s]
  else [outer i j s,tip i j s,
    tail (direction s (baseDirection i j)) (tip i j s) (decide (c = 2))]

def Allowed (i : Fin 6) (c : Fin 3 → Fin 3) : Prop := ∀ j, c j = 0 ∨ value i j = true

instance (i : Fin 6) (c : Fin 3 → Fin 3) : Decidable (Allowed i c) := by
  unfold Allowed
  infer_instance

def paths (i : Fin 6) (s : Fin 8) (c : Fin 3 → Fin 3) : List Path :=
  CPGCoreTemplateSymmetry.paths i s ++ List.ofFn (fun j => stub i j s (c j))

def edges (i : Fin 6) : List (Nat × Nat) :=
  CPGLocalCoreTemplates.edges i ++ List.ofFn (fun j : Fin 3 =>
    (term i j,(CPGLocalCoreTemplates.paths i).length+j.val))

theorem all_checked : ∀ i : Fin 6, ∀ s : Fin 8, ∀ c : Fin 3 → Fin 3,
    Allowed i c → drawingCheck (paths i s c) (edges i) = true := by decide

theorem active_tails_free : ∀ i : Fin 6, ∀ s : Fin 8, ∀ c : Fin 3 → Fin 3,
    Allowed i c → ∀ j, c j ≠ 0 →
      lastFree (paths i s c) ((CPGLocalCoreTemplates.paths i).length+j.val) = true := by decide

#print axioms all_checked
#print axioms active_tails_free

end CPGLocalConnectorStubs

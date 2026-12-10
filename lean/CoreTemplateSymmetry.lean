import LocalCoreTemplates

/-! All eight square symmetries are checked on the six concrete local
templates. These finite checks do not assume a generic drawing theorem. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace CPGCoreTemplateSymmetry

open CPGCoordinateCertificate CPGCorePortGeometry

def point (s : Fin 8) (p : Point) : Point :=
  match s.val with
  | 0 => p
  | 1 => (-p.2,p.1)
  | 2 => (-p.1,-p.2)
  | 3 => (p.2,-p.1)
  | 4 => (-p.1,p.2)
  | 5 => (-p.2,-p.1)
  | 6 => (p.1,-p.2)
  | _ => (p.2,p.1)

def direction (s : Fin 8) (d : Fin 4) : Fin 4 :=
  ⟨(s.val%4 + if s.val < 4 then d.val else (4-d.val)%4)%4, Nat.mod_lt _ (by decide)⟩

def paths (i : Fin 6) (s : Fin 8) : List Path :=
  (CPGLocalCoreTemplates.paths i).map (fun p => p.map (point s))

def exits (i : Fin 6) (s : Fin 8) : List (Nat × Point × Point) :=
  (CPGLocalCoreTemplates.zeroExits i).map (fun e => (e.1,point s e.2.1,point s e.2.2))

theorem all_valid : ∀ i : Fin 6, ∀ s : Fin 8,
    drawingCheck (paths i s) (CPGLocalCoreTemplates.edges i) = true := by decide

theorem all_free : ∀ i : Fin 6, ∀ s : Fin 8,
    (CPGLocalCoreTemplates.freeVertices i).all (lastFree (paths i s)) = true := by decide

theorem all_exits : ∀ i : Fin 6, ∀ s : Fin 8,
    (exits i s).all (fun e => exitCheck (paths i s) e.1 e.2.1 e.2.2) = true := by decide

theorem all_short : ∀ i : Fin 6, ∀ s : Fin 8, ∀ p ∈ paths i s, p.length ≤ 3 := by decide

theorem all_inside : ∀ i : Fin 6, ∀ s : Fin 8, ∀ p ∈ paths i s, ∀ q ∈ p,
    -20 ≤ q.1 ∧ q.1 ≤ 20 ∧ -20 ≤ q.2 ∧ q.2 ≤ 20 := by decide

#print axioms all_valid
#print axioms all_free
#print axioms all_exits
#print axioms all_inside

end CPGCoreTemplateSymmetry

import SATCoreGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Degree bounds for the exact core graph, using distinct local neighbour
codes. No geometric representation is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CPGSATCore.Instance

variable {nv nc no : Nat} (I : Instance nv nc no)

def neighborCode : I.Vertex → I.Vertex → Nat
  | .inl (_,a), .inl (_,b) => if a = 4 then b.val%6 else if b = 4 then 0 else 1+b.val/2
  | .inl (_,a), .inr (.inr (.inl (o,_))) => if (I.variablePort o).val = a.val then 3 else 4
  | .inr (.inl (_,a)), .inr (.inl (_,b)) => if a = 6 then b.val%6 else if b = 6 then 0 else 1
  | .inr (.inl _), .inr (.inr (.inl _)) => 2
  | .inr (.inl _), .inr (.inr (.inr _)) => 2
  | .inr (.inr (.inl (_,a))), .inr (.inr (.inl (_,b))) => if b.val < a.val then 0 else 1
  | .inr (.inr (.inl (o,_))), .inl (_,b) => if b.val = (I.variablePort o).val then 2 else 3
  | .inr (.inr (.inl _)), .inr (.inl (_,b)) => 2+b.val%2
  | .inr (.inr (.inr _)), .inr (.inl (_,b)) => b.val%2
  | _, _ => 0

theorem neighborCode_lt (x y : I.Vertex) : I.neighborCode x y < 6 := by
  rcases x with ⟨v,a⟩ | ⟨c,a⟩ | ⟨o,a⟩ | d <;>
    rcases y with ⟨w,b⟩ | ⟨e,b⟩ | ⟨p,b⟩ | f <;>
    simp only [neighborCode]
  all_goals try split_ifs
  all_goals omega

theorem neighborCode_injective (x y z : I.Vertex)
    (hy : I.adj x y = true) (hz : I.adj x z = true)
    (he : I.neighborCode x y = I.neighborCode x z) : y = z := by
  have vi : ∀ o p : Fin no, I.var o = I.var p → I.variablePort o = I.variablePort p → o = p :=
    fun o p hv hp => I.variable_slots (Prod.ext hv hp)
  have ci : ∀ o p : Fin no, I.clause o = I.clause p → I.clausePort o = I.clausePort p → o = p :=
    fun o p hc hp => I.clause_slots (Prod.ext hc hp)
  rcases x with ⟨v,a⟩ | ⟨c,a⟩ | ⟨o,a⟩ | d <;>
    rcases y with ⟨w,b⟩ | ⟨e,b⟩ | ⟨p,b⟩ | f <;>
    rcases z with ⟨w',b'⟩ | ⟨e',b'⟩ | ⟨p',b'⟩ | f'
  all_goals simp only [adj,wheelAdj,clauseAdj,connectorVariable,connectorClause,
    terminatorClause,CPGConnector.adjacent,Bool.and_eq_true,decide_eq_true_eq] at hy hz
  all_goals try contradiction
  all_goals simp only [neighborCode] at he
  all_goals try split_ifs at he
  all_goals try omega
  all_goals simp_all
  all_goals try have hop : p = p' := vi p p' (by omega) (Fin.ext (by omega))
  all_goals try have hop : p = p' := ci p p' (by omega) (Fin.ext (by omega))
  all_goals simp_all only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Subtype.ext_iff,Fin.ext_iff]
  all_goals try omega
  all_goals try { apply Prod.ext <;> apply Fin.ext <;> omega }
  case inr.inl.inr.inr.inl.inr.inr.inr =>
    apply f'.property p
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  case inr.inl.inr.inr.inr.inr.inr.inl =>
    apply f.property p'
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

theorem core_degree_le_six (x : I.Vertex) :
    (Finset.univ.filter (fun y => I.adj x y = true)).card ≤ 6 := by
  let f : {y : I.Vertex // I.adj x y = true} → Fin 6 :=
    fun y => ⟨I.neighborCode x y.val,I.neighborCode_lt x y.val⟩
  have hi : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    exact I.neighborCode_injective x y.val z.val y.property z.property (congrArg Fin.val h)
  have h := Fintype.card_le_of_injective f hi
  simpa [Fintype.card_subtype] using h

#print axioms neighborCode_injective
#print axioms core_degree_le_six

end CPGSATCore.Instance

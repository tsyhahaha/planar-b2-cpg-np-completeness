import AttachmentFamilyShape

/-! Restrict the natural gadget labels to the exact 52-vertex type, without
merging any vertices occurring in the constructed graph. -/

set_option autoImplicit false

namespace CPGFiniteAttachmentFamily
open Complexity CPGAttachmentFamilyPlanarity CPGAttachmentFamilyShape CPGPlanarGraphRelabel

theorem edge_map_retract {V W : Type} (es : List (V × V)) (f : V → W) (g : W → V)
    (right : ∀ x, f (g x) = x) (left : ∀ v, Used es v → g (f v) = v) (x y : W) :
    Edge (es.map (fun e => (f e.1,f e.2))) x y ↔ Edge es (g x) (g y) := by
  have forward {x y : W} (h : (x,y) ∈ es.map (fun e => (f e.1,f e.2))) : (g x,g y) ∈ es := by
    obtain ⟨e,he,heq⟩ := List.mem_map.mp h
    have h1 : e.1 = g x := (left e.1 ⟨e,he,Or.inl rfl⟩).symm.trans (congrArg g (congrArg Prod.fst heq))
    have h2 : e.2 = g y := (left e.2 ⟨e,he,Or.inr rfl⟩).symm.trans (congrArg g (congrArg Prod.snd heq))
    simpa [←h1,←h2] using he
  constructor
  · rintro (h|h)
    · exact Or.inl (forward h)
    · exact Or.inr (forward h)
  · rintro (h|h)
    · exact Or.inl (List.mem_map.mpr ⟨(g x,g y),h,by simp [right]⟩)
    · exact Or.inr (List.mem_map.mpr ⟨(g y,g x),h,by simp [right]⟩)

variable {V A : Type}
abbrev FiniteVertex (V A : Type) := V ⊕ (A × Fin 52)

def toFinite : Vertex V A → FiniteVertex V A
  | .inl x => .inl x
  | .inr (a,n) => .inr (a,⟨n%52,Nat.mod_lt _ (by decide)⟩)

def toNat : FiniteVertex V A → Vertex V A
  | .inl x => .inl x
  | .inr (a,n) => .inr (a,n.val)

theorem toFinite_toNat (x : FiniteVertex V A) : toFinite (toNat x) = x := by
  rcases x with x|⟨a,n⟩
  · rfl
  · simp only [toNat,toFinite]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt n.isLt)

theorem toNat_toFinite_used (es : List (V × V)) (root : A → V) (as : List A)
    (x : Vertex V A) (h : Used (familyEdges es root as) x) : toNat (toFinite x) = x := by
  rcases x with x|⟨a,n⟩
  · rfl
  · have hn := family_support_bound es root as a n h
    simp [toNat,toFinite,Nat.mod_eq_of_lt hn]

def finiteEdges (es : List (V × V)) (root : A → V) (as : List A) : List (FiniteVertex V A × FiniteVertex V A) :=
  (familyEdges es root as).map (fun e => (toFinite e.1,toFinite e.2))

theorem finiteEdges_shape (es : List (V × V)) (root : A → V) (as : List A) (x y : FiniteVertex V A) :
    Edge (finiteEdges es root as) x y ↔ Edge (familyEdges es root as) (toNat x) (toNat y) :=
  edge_map_retract _ toFinite toNat toFinite_toNat (toNat_toFinite_used es root as) x y

theorem planar_finite_family (es : List (V × V)) (root : A → V) (as : List A)
    (hn : as.Nodup) (hi : ∀ a ∈ as, Incident es (root a)) (hp : PlanarGraph es) :
    PlanarGraph (finiteEdges es root as) := by
  apply planar_map_on_used (familyEdges es root as) toFinite
  · intro x hx y hy h
    have he := congrArg toNat h
    rw [toNat_toFinite_used es root as x hx,toNat_toFinite_used es root as y hy] at he
    exact he
  · exact planar_family es root as hn hi hp

#print axioms edge_map_retract
#print axioms toNat_toFinite_used
#print axioms finiteEdges_shape
#print axioms planar_finite_family

end CPGFiniteAttachmentFamily

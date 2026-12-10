import GadgetBridgeGraph

/-! Graph relabeling needs injectivity only on vertices occurring in the edge
list. This permits fresh finite gadget names in a fixed ambient vertex type. -/

set_option autoImplicit false

namespace CPGPlanarGraphRelabel
open Complexity Complexity.Planar CPGGadgetBridgeGraph

def Used {V : Type} (es : List (V × V)) (v : V) : Prop :=
  ∃ e ∈ es, v = e.1 ∨ v = e.2

def Incident {V : Type} (es : List (V × V)) (v : V) : Prop :=
  ∃ d : Fin (2*es.length), halfEdgeEnd es d.val = some v

theorem used_of_end {V : Type} {es : List (V × V)} {d : Nat} {v : V}
    (h : halfEdgeEnd es d = some v) : Used es v := by
  obtain ⟨e,he,hv⟩ := Option.map_eq_some_iff.mp h
  refine ⟨e,List.mem_of_getElem? he,?_⟩
  cases hb : Nat.beq (d%2) 0 <;> simp only [hb,Bool.cond_false,Bool.cond_true] at hv
  · exact Or.inr hv.symm
  · exact Or.inl hv.symm

theorem incident_of_used {V : Type} {es : List (V × V)} {v : V} (h : Used es v) : Incident es v := by
  obtain ⟨e,he,hv⟩ := h
  obtain ⟨i,hi,hei⟩ := List.getElem_of_mem he
  have hget : es[i]? = some e := by rw [List.getElem?_eq_getElem hi,hei]
  have ends := halfEdgeEnd_of_getElem? es i e.1 e.2 hget
  rcases hv with h|h
  · exact ⟨⟨2*i,by omega⟩,by simpa [h] using ends.1⟩
  · exact ⟨⟨2*i+1,by omega⟩,by simpa [h] using ends.2⟩

theorem incident_iff_used {V : Type} (es : List (V × V)) (v : V) : Incident es v ↔ Used es v :=
  ⟨fun ⟨_,h⟩ => used_of_end h,incident_of_used⟩

theorem used_append {V : Type} (es fs : List (V × V)) (v : V) :
    Used (es ++ fs) v ↔ Used es v ∨ Used fs v := by
  simp only [Used,List.mem_append,or_and_right,exists_or]

theorem used_map {V W : Type} (es : List (V × V)) (f : V → W) (w : W) :
    Used (es.map (fun e => (f e.1,f e.2))) w ↔ ∃ v, Used es v ∧ f v = w := by
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    rcases hv with h|h
    · exact ⟨p.1,⟨p,hp,Or.inl rfl⟩,h.symm⟩
    · exact ⟨p.2,⟨p,hp,Or.inr rfl⟩,h.symm⟩
  · rintro ⟨v,⟨e,he,hv⟩,rfl⟩
    refine ⟨(f e.1,f e.2),List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases hv with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem map_ends_injective {V W : Type} (es : List (V × V)) (f : V → W)
    (hi : ∀ x, Used es x → ∀ y, Used es y → f x = f y → x = y) (a b : Nat)
    (h : (halfEdgeEnd es a).map f = (halfEdgeEnd es b).map f) :
    halfEdgeEnd es a = halfEdgeEnd es b := by
  cases ha : halfEdgeEnd es a <;> cases hb : halfEdgeEnd es b
  all_goals simp only [ha,hb,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at h ⊢
  exact hi _ (used_of_end ha) _ (used_of_end hb) h

theorem planar_map_on_used {V W : Type} (es : List (V × V)) (f : V → W)
    (hi : ∀ x, Used es x → ∀ y, Used es y → f x = f y → x = y)
    (hp : PlanarGraph es) : PlanarGraph (es.map (fun e => (f e.1,f e.2))) := by
  obtain ⟨G,he,hn,hg⟩ := hp
  unfold PlanarGraph
  rw [List.length_map]
  refine ⟨G,he,?_,hg⟩
  intro d d'
  rw [halfEdgeEnd_map,halfEdgeEnd_map,hn]
  exact ⟨congrArg (Option.map f),map_ends_injective es f hi d.val d'.val⟩

theorem planar_map {V W : Type} (es : List (V × V)) (f : V → W)
    (hi : Function.Injective f) (hp : PlanarGraph es) :
    PlanarGraph (es.map (fun e => (f e.1,f e.2))) :=
  planar_map_on_used es f (fun _ _ _ _ h => hi h) hp

#print axioms incident_iff_used
#print axioms used_map
#print axioms planar_map_on_used
#print axioms planar_map

end CPGPlanarGraphRelabel

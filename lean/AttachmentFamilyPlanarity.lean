import PlanarGraphRelabel

/-! Iterated F52 attachments with distinct names in one fixed vertex type.
Every attachment root is an original core vertex. Zero attachments are allowed. -/

set_option autoImplicit false

namespace CPGAttachmentFamilyPlanarity
open Complexity CPGCoordinateCertificate CPGGadgetBridgeGraph CPGPlanarGraphRelabel

variable {V A : Type}
abbrev Vertex (V A : Type) := V ⊕ (A × Nat)

def patchEdges (root : A → V) (a : A) : List (Vertex V A × Vertex V A) :=
  (Sum.inl (root a),Sum.inr (a,0)) ::
    gadgetEdges.map (fun e => (Sum.inr (a,e.1),Sum.inr (a,e.2)))

def familyEdges (es : List (V × V)) (root : A → V) : List A → List (Vertex V A × Vertex V A)
  | [] => es.map (fun e => (Sum.inl e.1,Sum.inl e.2))
  | a :: as => familyEdges es root as ++ patchEdges root a

theorem used_patch_name (root : A → V) (a b : A) (n : Nat)
    (h : Used (patchEdges root a) (Sum.inr (b,n))) : a = b := by
  obtain ⟨e,he,hv⟩ := h
  rcases List.mem_cons.mp he with rfl|he
  · rcases hv with h|h
    · contradiction
    · exact (congrArg Prod.fst (Sum.inr.inj h)).symm
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    rcases hv with h|h <;> exact (congrArg Prod.fst (Sum.inr.inj h)).symm

theorem used_family_name (es : List (V × V)) (root : A → V) (as : List A) (a : A) (n : Nat)
    (h : Used (familyEdges es root as) (Sum.inr (a,n))) : a ∈ as := by
  induction as with
  | nil =>
    obtain ⟨v,_,hv⟩ := (used_map es Sum.inl (Sum.inr (a,n))).mp h
    contradiction
  | cons b bs ih =>
    rcases (used_append _ _ _).mp h with h|h
    · exact List.mem_cons_of_mem b (ih h)
    · exact List.mem_cons.mpr (Or.inl (used_patch_name root b a n h).symm)

theorem used_family_core (es : List (V × V)) (root : A → V) (as : List A) {v : V}
    (h : Used es v) : Used (familyEdges es root as) (Sum.inl v) := by
  induction as with
  | nil => exact (used_map es Sum.inl (Sum.inl v)).mpr ⟨v,h,rfl⟩
  | cons a as ih => exact (used_append _ _ _).mpr (Or.inl ih)

theorem used_attach_old {W : Type} (es : List (W × W)) (root : W) (hr : Used es root) (w : W)
    (h : Used (attachEdges es root) (Sum.inl w)) : Used es w := by
  rw [attachEdges_exact] at h
  rcases (used_append _ _ _).mp h with h|h
  · rcases (used_append _ _ _).mp h with h|h
    · obtain ⟨v,hv,he⟩ := (used_map es Sum.inl (Sum.inl w)).mp h
      exact Sum.inl.inj he ▸ hv
    · obtain ⟨e,he,hv⟩ := h
      have he' : e = (Sum.inl root,Sum.inr 0) := List.mem_singleton.mp he
      subst e
      rcases hv with hv|hv
      · exact (Sum.inl.inj hv).symm ▸ hr
      · contradiction
  · obtain ⟨v,_,hv⟩ := (used_map gadgetEdges Sum.inr (Sum.inl w)).mp h
    contradiction

def install (a : A) : Sum (Vertex V A) Nat → Vertex V A
  | .inl x => x
  | .inr n => .inr (a,n)

theorem install_injective_on_used (es : List (V × V)) (root : A → V) (as : List A) (a : A)
    (ha : a ∉ as) (hr : Used es (root a)) :
    ∀ x, Used (attachEdges (familyEdges es root as) (Sum.inl (root a))) x →
    ∀ y, Used (attachEdges (familyEdges es root as) (Sum.inl (root a))) y →
    install a x = install a y → x = y := by
  have hroot := used_family_core es root as hr
  intro x hx y hy h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl h
    | inr m =>
      change x = Sum.inr (a,m) at h
      have hu := used_attach_old _ _ hroot x hx
      rw [h] at hu
      exact False.elim (ha (used_family_name es root as a m hu))
  | inr m =>
    cases y with
    | inl y =>
      change Sum.inr (a,m) = y at h
      have hu := used_attach_old _ _ hroot y hy
      rw [←h] at hu
      exact False.elim (ha (used_family_name es root as a m hu))
    | inr n =>
      change Sum.inr (a,m) = Sum.inr (a,n) at h
      exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj h))

theorem install_edges (es : List (V × V)) (root : A → V) (as : List A) (a : A) :
    (attachEdges (familyEdges es root as) (Sum.inl (root a))).map
      (fun e => (install a e.1,install a e.2)) = familyEdges es root (a::as) := by
  rw [attachEdges_exact]
  simp [familyEdges,patchEdges,List.map_map,Function.comp_def,install,List.append_assoc]

theorem planar_family (es : List (V × V)) (root : A → V) (as : List A)
    (hn : as.Nodup) (hi : ∀ a ∈ as, Incident es (root a)) (hp : PlanarGraph es) :
    PlanarGraph (familyEdges es root as) := by
  induction as with
  | nil => exact planar_map es Sum.inl Sum.inl_injective hp
  | cons a as ih =>
    have nd := List.nodup_cons.mp hn
    have hold := ih nd.2 (fun b hb => hi b (List.mem_cons_of_mem a hb))
    have hr : Used es (root a) := (incident_iff_used _ _).mp (hi a List.mem_cons_self)
    obtain ⟨d,hd⟩ := incident_of_used (used_family_core es root as hr)
    have attached := planar_of_incident (familyEdges es root as) (Sum.inl (root a)) d hd hold
    have mapped := planar_map_on_used _ (install a) (install_injective_on_used es root as a nd.1 hr) attached
    rw [install_edges] at mapped
    exact mapped

#print axioms used_family_name
#print axioms install_injective_on_used
#print axioms install_edges
#print axioms planar_family

end CPGAttachmentFamilyPlanarity

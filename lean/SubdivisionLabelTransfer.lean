import SingleDartSubdivision
/-! Ordinary subdivision with a fresh label in the fixed original vertex type.
The label restoration is injective on the actual endpoint image, and every
nonfixed old dart remains nonfixed after the split. -/

set_option autoImplicit false
namespace CPGSubdivisionLabelTransfer
open Complexity Complexity.Planar CPGVertexSplitRotation

theorem old_nonfixed {n : Nat} (G : Hypermap n) (a b : Fin n)
    (he : Function.Involutive G.edge) (hne : a≠b) (x : Fin n) (hx : x≠G.node x) :
    Fin.castAdd 2 x ≠ (splitMap G a b he hne).node (Fin.castAdd 2 x) := by
  rw [node_old]
  split_ifs
  · intro h
    have hh := congrArg Fin.val h
    have hi := x.isLt
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero] at hh
    omega
  · intro h
    have hh := congrArg Fin.val h
    have hi := x.isLt
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_one] at hh
    omega
  · exact fun h => hx (Fin.castAdd_inj.mp h)

open CPGVertexSplitGraph CPGPermutationCut

theorem target_support {n : Nat} {V : Type} (G : Hypermap n) (a b : Fin n)
    (C : Cut G.node a b) (source : Fin n → V) (x : Fin (n+2)) (v : V)
    (h : target G a b C source x=Sum.inl v) : ∃ d, source d=v := by
  cases ht : CPGVertexSplitPlanarity.nodeLabel G a b C x with
  | inl d =>
    exact ⟨d,Sum.inl.inj (by simpa only [target,ht,Sum.map_inl] using h)⟩
  | inr u => simp [target,ht] at h

def restore {V : Type} (w : V) : V ⊕ Unit → V
  | .inl v => v
  | .inr _ => w

theorem restore_eq_iff {X V : Type} (T : X → V ⊕ Unit) (w : V)
    (hf : ∀ x v, T x=Sum.inl v → v≠w) (x y : X) :
    restore w (T x)=restore w (T y) ↔ T x=T y := by
  cases hx : T x with
  | inl a =>
    cases hy : T y with
    | inl b => simp [restore]
    | inr b => simp [restore,hf x a hx]
  | inr a =>
    cases hy : T y with
    | inl b => simp [restore,Ne.symm (hf y b hy)]
    | inr b => cases a; cases b; simp


open CPGSingleDartSubdivision CPGPlanarNodeOrbits

variable {n : Nat} {V : Type} (G : Hypermap n) (a : Fin n) (ha : a≠G.node a)
    (source : Fin n → V)

noncomputable def label (w : V) (x : Fin (n+2)) : V :=
  restore w (target G a (G.node a) (singletonCut G a ha) source x)

theorem label_orbit (he : Function.Involutive G.edge)
    (hs : ∀ x y, Orbit G.node x y ↔ source x=source y)
    (w : V) (hf : ∀ d, source d≠w) (x y : Fin (n+2)) :
    Orbit (splitMap G a (G.node a) he ha).node x y ↔ label G a ha source w x=label G a ha source w y := by
  have hr := restore_eq_iff (target G a (G.node a) (singletonCut G a ha) source) w
    (fun x v hv => by
      obtain ⟨d,hd⟩ := target_support G a (G.node a) (singletonCut G a ha) source x v hv
      rw [←hd]
      exact hf d) x y
  exact (CPGVertexSplitOrbits.node_orbit_iff G a (G.node a) he ha (singletonCut G a ha) x y).trans
    ((target_eq_iff G a (G.node a) (singletonCut G a ha) source hs x y).symm.trans hr.symm)

theorem label_old (hs : ∀ x y, Orbit G.node x y ↔ source x=source y) (w : V) (x : Fin n) :
    label G a ha source w (Fin.castAdd 2 x)=(if x=a then w else source x) := by
  rw [label,old_endpoint G a ha source hs]
  by_cases hx : x=a <;> simp [retarget,hx,restore]

theorem label_fresh (hs : ∀ x y, Orbit G.node x y ↔ source x=source y) (w : V) (y : Fin 2) :
    label G a ha source w (Fin.natAdd n y)=(if y=0 then source a else w) := by
  have hn : source (G.node a)=source a := ((hs a (G.node a)).mp ⟨1,rfl⟩).symm
  rw [label,target_fresh G a (G.node a) (singletonCut G a ha) source hs]
  by_cases hy : y=0 <;> simp [hy,restore,hn]

theorem label_support (w : V) (x : Fin (n+2)) :
    label G a ha source w x=w ∨ ∃ d : Fin n, source d=label G a ha source w x := by
  cases ht : target G a (G.node a) (singletonCut G a ha) source x with
  | inl v =>
    right
    obtain ⟨d,hd⟩ := target_support G a (G.node a) (singletonCut G a ha) source x v ht
    exact ⟨d,by simpa only [label,ht,restore] using hd⟩
  | inr u => exact Or.inl (by simp [label,ht,restore])

#print axioms old_nonfixed
#print axioms target_support
#print axioms restore_eq_iff
#print axioms label_orbit
#print axioms label_old
#print axioms label_fresh
#print axioms label_support

end CPGSubdivisionLabelTransfer

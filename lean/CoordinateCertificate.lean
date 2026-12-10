import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-!
Finite coordinate checks for the proposed planar B2 endpoint gadget.
This file does NOT yet prove a universal endpoint theorem, reduction, or
complexity theorem. It checks the exact segment predicates below by kernel
reduction. The bridge from these predicates to a general geometric CPG model
is a separate formalization obligation.

Run with the existing benchmark Lean 4.33.0 / pinned Mathlib environment.
No native_decide, admitted statements, or custom axioms are used.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace CPGCoordinateCertificate

abbrev Point := Int × Int
abbrev Segment := Point × Point
abbrev Path := List Point

inductive Hit where
  | none
  | point (p : Point)
  | overlap
  deriving DecidableEq, Repr

def between (x a b : Int) : Bool := decide (min a b ≤ x ∧ x ≤ max a b)

def onSegment (p : Point) (s : Segment) : Bool :=
  between p.1 s.1.1 s.2.1 && between p.2 s.1.2 s.2.2

def intersection (s t : Segment) : Hit := Id.run do
  let (a,b) := s
  let (c,d) := t
  let h := a.2 == b.2
  let hh := c.2 == d.2
  if h != hh then
    let p := if h then (c.1,a.2) else (a.1,c.2)
    return if onSegment p s && onSegment p t then .point p else .none
  else if h then
    if a.2 != c.2 then return .none
    let lo := max (min a.1 b.1) (min c.1 d.1)
    let hi := min (max a.1 b.1) (max c.1 d.1)
    return if lo > hi then .none else if lo < hi then .overlap else .point (lo,a.2)
  else
    if a.1 != c.1 then return .none
    let lo := max (min a.2 b.2) (min c.2 d.2)
    let hi := min (max a.2 b.2) (max c.2 d.2)
    return if lo > hi then .none else if lo < hi then .overlap else .point (a.1,lo)

def segments (p : Path) : List Segment := p.zip p.tail

def ends (p : Path) : List Point := [p.headD (0,0), p.getLastD (0,0)]

def axial (s : Segment) : Bool :=
  ((s.1.1 == s.2.1) != (s.1.2 == s.2.2))

def pathCheck (p : Path) : Bool :=
  decide (2 ≤ p.length ∧ p.length ≤ 4) && (segments p).all axial &&
  (List.range (segments p).length).all fun i =>
    (List.range (segments p).length).all fun j =>
      if i < j then
        let hit := intersection ((segments p).getD i ((0,0),(0,0)))
          ((segments p).getD j ((0,0),(0,0)))
        if j == i+1 then hit == .point (p.getD j (0,0)) else hit == .none
      else true

def pairSafe (p q : Path) : Bool :=
  (segments p).all fun a => (segments q).all fun b =>
    match intersection a b with
    | .none => true
    | .point x => (ends p ++ ends q).contains x
    | .overlap => false

def contact (p q : Path) : Bool :=
  (segments p).any fun a => (segments q).any fun b => intersection a b != .none

def drawingCheck (ps : List Path) (es : List (Nat × Nat)) : Bool :=
  ps.all pathCheck &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j =>
    if i < j then
      let p := ps.getD i []
      let q := ps.getD j []
      pairSafe p q && (contact p q == es.contains (i,j))
    else true

def edgeListCheck (n : Nat) (es : List (Nat × Nat)) : Bool :=
  es.all (fun (u,v) => decide (u < v ∧ v < n)) &&
  (es.eraseDups.length == es.length)

def degree (es : List (Nat × Nat)) (v : Nat) : Nat :=
  (es.filter (fun (a,b) => a == v || b == v)).length

def freeFirst (ps : List Path) (v : Nat) : Bool :=
  let point := (ps.getD v []).headD (0,0)
  (List.range ps.length).all fun w =>
    w == v || !(segments (ps.getD w [])).any (onSegment point)

def meetsUpwardRay (point : Point) (s : Segment) : Bool :=
  between point.1 s.1.1 s.2.1 && decide (max s.1.2 s.2.2 > point.2)

def exposedPoint (ps : List Path) (v : Nat) (point : Point) : Bool :=
  let p := ps.getD v []
  (segments p).any (fun s => s.1.2 == point.2 && s.2.2 == point.2 &&
    decide (min s.1.1 s.2.1 < point.1 ∧ point.1 < max s.1.1 s.2.1)) &&
  (List.range ps.length).all (fun w =>
    w == v || !(segments (ps.getD w [])).any (onSegment point)) &&
  ps.all (fun q => !(segments q).any (meetsUpwardRay point))

end CPGCoordinateCertificate

namespace CPGCoordinateCertificate

def basePaths : List Path := [
  [(0, 48), (3, 48), (3, 4), (4, 4)],
  [(50, 4), (50, 50), (3, 50), (3, 48)],
  [(3, 48), (5, 48), (5, 4), (49, 4)],
  [(50, 4), (50, 0), (2, 0), (2, 48)],
  [(50, 4), (49, 4), (49, 2), (4, 2)],
  [(5, 4), (4, 4), (4, 2), (2, 2)],
  [(4, 50), (4, 51), (2, 51), (2, 48)],
  [(5, 5), (4, 5), (4, 4)],
  [(1, 48), (1, 2), (2, 2)],
  [(3, 49), (49, 49), (49, 4)],
  [(51, 7), (51, 4), (50, 4)],
  [(49, 3), (5, 3), (5, 4)],
  [(50, 1), (4, 1), (4, 2)]
]

def baseEdges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 6), (1, 9), (1, 10), (2, 4), (2, 5), (2, 7), (2, 9), (2, 11), (3, 4), (3, 5), (3, 6), (3, 8), (3, 10), (3, 12), (4, 5), (4, 9), (4, 10), (4, 11), (4, 12), (5, 7), (5, 8), (5, 11), (5, 12)]

def gadgetPaths : List Path := [
  [(-212, 0), (268, 0), (268, -44), (269, -44)],
  [(315, -44), (315, 2), (268, 2), (268, 0)],
  [(268, 0), (270, 0), (270, -44), (314, -44)],
  [(315, -44), (315, -48), (267, -48), (267, 0)],
  [(315, -44), (314, -44), (314, -46), (269, -46)],
  [(270, -44), (269, -44), (269, -46), (267, -46)],
  [(269, 2), (269, 3), (267, 3), (267, 0)],
  [(270, -43), (269, -43), (269, -44)],
  [(266, 0), (266, -46), (267, -46)],
  [(268, 1), (314, 1), (314, -44)],
  [(316, -41), (316, -44), (315, -44)],
  [(314, -45), (270, -45), (270, -44)],
  [(315, -47), (269, -47), (269, -46)],
  [(-212, -212), (-212, 268), (-168, 268), (-168, 269)],
  [(-168, 315), (-214, 315), (-214, 268), (-212, 268)],
  [(-212, 268), (-212, 270), (-168, 270), (-168, 314)],
  [(-168, 315), (-164, 315), (-164, 267), (-212, 267)],
  [(-168, 315), (-168, 314), (-166, 314), (-166, 269)],
  [(-168, 270), (-168, 269), (-166, 269), (-166, 267)],
  [(-214, 269), (-215, 269), (-215, 267), (-212, 267)],
  [(-169, 270), (-169, 269), (-168, 269)],
  [(-212, 266), (-166, 266), (-166, 267)],
  [(-213, 268), (-213, 314), (-168, 314)],
  [(-171, 316), (-168, 316), (-168, 315)],
  [(-167, 314), (-167, 270), (-168, 270)],
  [(-165, 315), (-165, 269), (-166, 269)],
  [(0, -212), (-480, -212), (-480, -168), (-481, -168)],
  [(-527, -168), (-527, -214), (-480, -214), (-480, -212)],
  [(-480, -212), (-482, -212), (-482, -168), (-526, -168)],
  [(-527, -168), (-527, -164), (-479, -164), (-479, -212)],
  [(-527, -168), (-526, -168), (-526, -166), (-481, -166)],
  [(-482, -168), (-481, -168), (-481, -166), (-479, -166)],
  [(-481, -214), (-481, -215), (-479, -215), (-479, -212)],
  [(-482, -169), (-481, -169), (-481, -168)],
  [(-478, -212), (-478, -166), (-479, -166)],
  [(-480, -213), (-526, -213), (-526, -168)],
  [(-528, -171), (-528, -168), (-527, -168)],
  [(-526, -167), (-482, -167), (-482, -168)],
  [(-527, -165), (-481, -165), (-481, -166)],
  [(0, 0), (0, -480), (-44, -480), (-44, -481)],
  [(-44, -527), (2, -527), (2, -480), (0, -480)],
  [(0, -480), (0, -482), (-44, -482), (-44, -526)],
  [(-44, -527), (-48, -527), (-48, -479), (0, -479)],
  [(-44, -527), (-44, -526), (-46, -526), (-46, -481)],
  [(-44, -482), (-44, -481), (-46, -481), (-46, -479)],
  [(2, -481), (3, -481), (3, -479), (0, -479)],
  [(-43, -482), (-43, -481), (-44, -481)],
  [(0, -478), (-46, -478), (-46, -479)],
  [(1, -480), (1, -526), (-44, -526)],
  [(-41, -528), (-44, -528), (-44, -527)],
  [(-45, -526), (-45, -482), (-44, -482)],
  [(-47, -527), (-47, -481), (-46, -481)]
]

def gadgetEdges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (0, 13), (0, 39), (1, 2), (1, 3), (1, 4), (1, 6), (1, 9), (1, 10), (2, 4), (2, 5), (2, 7), (2, 9), (2, 11), (3, 4), (3, 5), (3, 6), (3, 8), (3, 10), (3, 12), (4, 5), (4, 9), (4, 10), (4, 11), (4, 12), (5, 7), (5, 8), (5, 11), (5, 12), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (13, 20), (13, 21), (13, 26), (14, 15), (14, 16), (14, 17), (14, 19), (14, 22), (14, 23), (15, 17), (15, 18), (15, 20), (15, 22), (15, 24), (16, 17), (16, 18), (16, 19), (16, 21), (16, 23), (16, 25), (17, 18), (17, 22), (17, 23), (17, 24), (17, 25), (18, 20), (18, 21), (18, 24), (18, 25), (26, 27), (26, 28), (26, 29), (26, 31), (26, 32), (26, 33), (26, 34), (26, 39), (27, 28), (27, 29), (27, 30), (27, 32), (27, 35), (27, 36), (28, 30), (28, 31), (28, 33), (28, 35), (28, 37), (29, 30), (29, 31), (29, 32), (29, 34), (29, 36), (29, 38), (30, 31), (30, 35), (30, 36), (30, 37), (30, 38), (31, 33), (31, 34), (31, 37), (31, 38), (39, 40), (39, 41), (39, 42), (39, 44), (39, 45), (39, 46), (39, 47), (40, 41), (40, 42), (40, 43), (40, 45), (40, 48), (40, 49), (41, 43), (41, 44), (41, 46), (41, 48), (41, 50), (42, 43), (42, 44), (42, 45), (42, 47), (42, 49), (42, 51), (43, 44), (43, 48), (43, 49), (43, 50), (43, 51), (44, 46), (44, 47), (44, 50), (44, 51)]

theorem base_coordinate_check : drawingCheck basePaths baseEdges = true := by decide
theorem base_free_first : freeFirst basePaths 0 = true := by decide
theorem gadget_coordinate_check : drawingCheck gadgetPaths gadgetEdges = true := by decide
theorem gadget_exposed_point : exposedPoint gadgetPaths 0 (106, 0) = true := by decide

theorem base_combinatorics :
    edgeListCheck 13 baseEdges = true ∧ basePaths.length = 13 ∧
    baseEdges.length = 33 ∧
    (List.range 13).map (degree baseEdges) = [7,7,7,8,8,8,3,3,3,3,3,3,3] := by decide

theorem gadget_combinatorics :
    edgeListCheck 52 gadgetEdges = true ∧ gadgetPaths.length = 52 ∧
    gadgetEdges.length = 136 ∧ degree gadgetEdges 0 = 9 := by decide

#print axioms base_coordinate_check
#print axioms base_free_first
#print axioms gadget_coordinate_check
#print axioms gadget_exposed_point
#print axioms base_combinatorics
#print axioms gadget_combinatorics

end CPGCoordinateCertificate

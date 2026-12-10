import ConnectorWindowTransport

/-! Express the transported connector views as a length-100 outward stub
with no tail or one of the two perpendicular unit tails. Modes are computed,
and coordinate exchange preserves the mode. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace CPGPortStub
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGRouteSubdivision CPGRoutePerturbation CPGConnectorChain

def path (d : Fin 4) (p : Int × Int) (mode : Fin 3) : Path :=
  if mode = 0 then [step d p 100,p] else [step d p 100,p,tail d p (decide (mode = 2))]

theorem swap_path (v : Bool) (d : Fin 4) (p : Int × Int) (mode : Fin 3) :
    (swapFrame v).path (path d p mode) = path (flipDir v d) (flipPoint v p) mode := by
  cases v <;> fin_cases d <;> fin_cases mode
  all_goals simp [path,Frame.path,swapFrame_point,flipPoint,AxisSwap.point,flipDir,step,tail]

#print axioms swap_path

end CPGPortStub

namespace CPGRoutePerturbation.Form
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGConnectorChain CPGRouteSubdivision CPGVariableCyclePaths

def startMode (f : Form) (rev : Bool) : Fin 3 :=
  if rev then 0 else match f with
  | .line _ _ _ => 2
  | .corner _ _ y z => if z < y then 2 else 1
  | .detour _ _ _ y z => if z < y then 2 else 1

def finishMode (f : Form) (rev : Bool) : Fin 3 :=
  if rev then match f with
  | .line _ _ _ => 2
  | .corner x t _ _ => if t < x then 1 else 2
  | .detour _ _ _ y z => if z < y then 1 else 2
  else 0

theorem startMode_zero (f : Form) (rev : Bool) : f.startMode rev = 0 ↔ rev = true := by
  cases f <;> cases rev <;> simp [startMode]
  all_goals split_ifs <;> decide

theorem finishMode_zero (f : Form) (rev : Bool) : f.finishMode rev = 0 ↔ rev = false := by
  cases f <;> cases rev <;> simp [finishMode]
  all_goals split_ifs <;> decide

theorem startStub_directional (f : Form) (rev : Bool) (d : Fin 4)
    (hd : outward d f.start (f.points.getD 1 (0,0))) :
    f.startStub rev = CPGPortStub.path d f.start (f.startMode rev) := by
  cases f <;> cases rev <;> fin_cases d
  all_goals simp [outward,points,start,straight,elbow,around] at hd
  all_goals simp [startStub,startMode,normalFrame,normalShape,Frame.path,Frame.point,signed,
    CPGCanonicalConnector.Shape.startStub,CPGCanonicalConnector.Shape.tail,
    CPGCanonicalConnector.Shape.node,CPGCanonicalConnector.Shape.points,
    CPGPortStub.path,step,tail,start]
  all_goals try split_ifs
  all_goals try simp_all [Prod.ext_iff]
  all_goals omega

theorem finishStub_directional (f : Form) (rev : Bool) (d : Fin 4)
    (hd : outward d f.finish (f.points.getD (f.points.length-2) (0,0))) :
    f.finishStub rev = CPGPortStub.path d f.finish (f.finishMode rev) := by
  cases f <;> cases rev <;> fin_cases d
  all_goals simp [outward,points,finish,straight,elbow,around] at hd
  all_goals simp [finishStub,finishMode,normalFrame,normalShape,Frame.path,Frame.point,signed,
    CPGCanonicalConnector.Shape.finishStub,CPGCanonicalConnector.Shape.finishOuter,
    CPGCanonicalConnector.Shape.finish,CPGCanonicalConnector.Shape.tail,
    CPGCanonicalConnector.Shape.node,CPGCanonicalConnector.Shape.points,
    CPGPortStub.path,step,tail,finish,abs_formula]
  all_goals try split_ifs
  all_goals simp_all [Prod.ext_iff]
  all_goals omega

#print axioms startMode_zero
#print axioms finishMode_zero
#print axioms startStub_directional
#print axioms finishStub_directional

end CPGRoutePerturbation.Form

namespace CPGRoutePerturbation.OrientedForm
open CPGCoordinateCertificate CPGCoreTemplatePorts CPGConnectorChain

theorem startStub_directional (f : OrientedForm) (K : Int) (a b : Int × Int)
    (rev : Bool) (d : Fin 4) (hd : outward d a ((f.adjusted K a b).getD 1 (0,0))) :
    f.startStub K a b rev = CPGPortStub.path d a ((f.connectorForm K a b).startMode rev) := by
  have he := f.form.adjustedForm_endpoints K (flipPoint f.vertical a) (flipPoint f.vertical b)
  have hh := (outward_flip f.vertical d a ((f.adjusted K a b).getD 1 (0,0))).mpr hd
  simp only [adjusted,flipPath_getD,flipPoint_twice] at hh
  have hg : outward (flipDir f.vertical d) (f.connectorForm K a b).start
      ((f.connectorForm K a b).points.getD 1 (0,0)) := by
    simpa only [connectorForm,Form.adjustedForm_points,he.1] using hh
  unfold startStub
  rw [(f.connectorForm K a b).startStub_directional rev _ hg,CPGPortStub.swap_path]
  simp only [connectorForm,he.1,flipPoint_twice,flipDir_twice]

theorem finishStub_directional (f : OrientedForm) (K : Int) (a b : Int × Int)
    (rev : Bool) (d : Fin 4)
    (hd : outward d b ((f.adjusted K a b).getD ((f.adjusted K a b).length-2) (0,0))) :
    f.finishStub K a b rev = CPGPortStub.path d b ((f.connectorForm K a b).finishMode rev) := by
  have he := f.form.adjustedForm_endpoints K (flipPoint f.vertical a) (flipPoint f.vertical b)
  have hh := (outward_flip f.vertical d b
    ((f.adjusted K a b).getD ((f.adjusted K a b).length-2) (0,0))).mpr hd
  simp only [adjusted,flipPath_getD,flipPath_length,flipPoint_twice] at hh
  have hg : outward (flipDir f.vertical d) (f.connectorForm K a b).finish
      ((f.connectorForm K a b).points.getD ((f.connectorForm K a b).points.length-2) (0,0)) := by
    simpa only [connectorForm,Form.adjustedForm_points,he.2] using hh
  unfold finishStub
  rw [(f.connectorForm K a b).finishStub_directional rev _ hg,CPGPortStub.swap_path]
  simp only [connectorForm,he.2,flipPoint_twice,flipDir_twice]

#print axioms startStub_directional
#print axioms finishStub_directional

end CPGRoutePerturbation.OrientedForm

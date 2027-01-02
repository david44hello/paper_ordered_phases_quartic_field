-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderTriangleLimit

/-! From the analytic data at a fixed radius to the estimates on
the scalar transport. All three numerical bounds are independent
of both the radius and the regularization. -/
@[expose] public section
noncomputable section
open Real
namespace Ordered.Profile
open Curvature Singular FiniteParts.Flux

def fourthConstant :=
  1/(1024*π^3) + fourthRowUFConst (1/(2*π)) (√rowConstant) Homogeneous.fp 1 (1/(8*π^2))
def triangleConstant :=
  6*(1/(2*π))*1*c83^4 + cUGNormConst + (25/(3*π))*c2h*c83h^4

def withConstants (B : Budget) : Budget :=
  { B with fp := Homogeneous.fp, fourth := fourthConstant, triangle := triangleConstant }

structure Cylinder (R : ℝ) where
  K : Resolution R

variable {R : ℝ} (A : Cylinder R) (B : Budget)

/-- The representatives are relative. Only the changes in the diagonal,
cube, corrected fourth and triangle rows occur in scalar transport. -/
def baseRows : LocalRows := ⟨0,0,0,0⟩

def Cylinder.kernel : Kernel R (withConstants B) where
  F := baseRows
  G := A.K.shifted baseRows
  K := ((A.K.limits baseRows).data (Chart.chart A.K.physical.pos)).toCylinderCurvatureKernelBounds
  fp := le_rfl
  fourth := le_rfl
  triangle := le_rfl

theorem Cylinder.diagonal : (A.kernel B).K.BR1 = A.K.B := rfl

theorem Cylinder.cube : (A.kernel B).K.JR1 = A.K.J := rfl

theorem calibrated : withConstants (withConstants B) = withConstants B := rfl

def Cylinder.forBudget (he : withConstants B = B) : Kernel R B :=
  cast (congrArg (Kernel R) he) (A.kernel B)

end Ordered.Profile
end

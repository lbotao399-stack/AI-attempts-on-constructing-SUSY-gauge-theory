import Step05ActualOriginalEllPhysicalDerivative432

/-! Semantic Taylor derivatives of the actual original direct
physical F (positive face curvature) source, paired with the
already registered same physical E row. All three real colors
are the exact native compact group projection. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopOriginalActualFineFValue432(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3)(w:ℝ):ℝ:=
  curvature (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A w) e.1
    (orderedFaceAxis e.2.1 0) (orderedFaceAxis e.2.1 1)) e.2.2

theorem rawTopOriginalActualFineFMass432(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3)(r:ℝ)(hr:0≤r):
    Summable (fun k=>‖rawTopOrdinaryPhysicalFineTaylorF432 N A e k‖*r^k):=by
  let p:=rawTopPhysicalFaceRoute432 (orderedFaceAxis e.2.1 0) (orderedFaceAxis e.2.1 1)
  let P:=fun k=>rawTopPhysicalPathCoeff432 A e.1 p k
  have h:=rawTopPhysicalPathSeriesNorm432 A r e.1 p
  refine Summable.of_nonneg_of_le (fun k=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) ?_
    (h.mul_left ‖rawTopColorCoeffCLM432 e.2.2‖)
  intro k
  have hco:rawTopColorCoeffCLM432 e.2.2 ((r:ℂ)^k • P k)=
      r^k*rawTopOrdinaryPhysicalFineTaylorF432 N A e k:=by
    rw [←Complex.ofReal_pow]
    change rawTopColorCoeffCLM432 e.2.2 ((r^k:ℝ) • P k)=_
    rw [map_smul]
    rfl
  have hp:‖rawTopColorCoeffCLM432 e.2.2 ((r:ℂ)^k • P k)‖≤
    ‖rawTopColorCoeffCLM432 e.2.2‖*‖(r:ℂ)^k • P k‖:=
    (rawTopColorCoeffCLM432 e.2.2).le_opNorm _
  rw [hco,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr k)] at hp
  simpa [Real.norm_eq_abs,mul_comm,p,P] using hp

theorem rawTopOriginalActualFineFDerivative432(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3)(r:NNReal)(hr:0<r)(k:ℕ):
    iteratedFDeriv ℝ k (rawTopOriginalActualFineFValue432 N A e) 0 (fun _=>1)/
      (Nat.factorial k:ℝ)=rawTopOrdinaryPhysicalFineTaylorF432 N A e k:=by
  apply rawTopOriginalPhysicalScalarDerivative432 _ _ r hr
  · exact rawTopOriginalActualFineFMass432 N A e r r.coe_nonneg
  · intro w _
    exact (rawTopPhysicalFaceSeries432 A w e.1 (orderedFaceAxis e.2.1 0)
      (orderedFaceAxis e.2.1 1) e.2.2).tsum_eq.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalActualFineFMass432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalActualFineFDerivative432

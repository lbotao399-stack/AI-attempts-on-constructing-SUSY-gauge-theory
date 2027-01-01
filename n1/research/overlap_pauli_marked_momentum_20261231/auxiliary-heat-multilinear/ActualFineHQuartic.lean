import ActualColorWilsonLinear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Actual fine fundamental matrices -> hard-two coarse transporter
(degree 2) -> adjoint trace polynomial (degree 2) -> Wilson H
constant plus degree 4. Construct the genuine continuous
4-linear polarization with a dimension-free norm bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Derivative
open Paper Matrix Complex YM.CF
open LocalHeat.Radial
open scoped BigOperators Matrix.Norms.L2Operator ContDiff
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def rawFineH (cut:Paper.Lattice N) (U:RawFine N) : FieldOp N :=
  rawH cut (finePolar U U)

theorem rawFineH_exact (cut:Paper.Lattice N) (U:GaugeField (N*2)) :
    rawFineH cut (embedRaw U)=actualH cut (fermionLinks U) := by
  unfold rawFineH
  rw [finePolar_exact,rawH_eq]

def fineHQuartic (cut:Paper.Lattice N) (v:Fin 4→RawFine N) : FieldOp N :=
  colorWilsonResponse cut (colorArrayPolar (finePolar (v 0) (v 1)) (finePolar (v 2) (v 3)))

def fineHMultilinear (cut:Paper.Lattice N) : MultilinearMap ℝ (fun _:Fin 4=>RawFine N) (FieldOp N) where
  toFun:=fineHQuartic cut
  map_update_add':=by
    intro inst v i x y
    have hi : i=(0:Fin 4) ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hi with rfl|rfl|rfl|rfl
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (1:Fin 4)≠0 by omega),
        Function.update_of_ne (show (2:Fin 4)≠0 by omega),
        Function.update_of_ne (show (3:Fin 4)≠0 by omega),
        finePolar_add_left,colorArrayPolar_add_left,colorWilsonResponse_add]
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (0:Fin 4)≠1 by omega),
        Function.update_of_ne (show (2:Fin 4)≠1 by omega),
        Function.update_of_ne (show (3:Fin 4)≠1 by omega),
        finePolar_add_right,colorArrayPolar_add_left,colorWilsonResponse_add]
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (0:Fin 4)≠2 by omega),
        Function.update_of_ne (show (1:Fin 4)≠2 by omega),
        Function.update_of_ne (show (3:Fin 4)≠2 by omega),
        finePolar_add_left,colorArrayPolar_add_right,colorWilsonResponse_add]
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (0:Fin 4)≠3 by omega),
        Function.update_of_ne (show (1:Fin 4)≠3 by omega),
        Function.update_of_ne (show (2:Fin 4)≠3 by omega),
        finePolar_add_right,colorArrayPolar_add_right,colorWilsonResponse_add]
  map_update_smul':=by
    intro inst v i r x
    have hi : i=(0:Fin 4) ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hi with rfl|rfl|rfl|rfl
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (1:Fin 4)≠0 by omega),
        Function.update_of_ne (show (2:Fin 4)≠0 by omega),
        Function.update_of_ne (show (3:Fin 4)≠0 by omega),
        finePolar_smul_left,colorArrayPolar_smul_left,colorWilsonResponse_smul]
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (0:Fin 4)≠1 by omega),
        Function.update_of_ne (show (2:Fin 4)≠1 by omega),
        Function.update_of_ne (show (3:Fin 4)≠1 by omega),
        finePolar_smul_right,colorArrayPolar_smul_left,colorWilsonResponse_smul]
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (0:Fin 4)≠2 by omega),
        Function.update_of_ne (show (1:Fin 4)≠2 by omega),
        Function.update_of_ne (show (3:Fin 4)≠2 by omega),
        finePolar_smul_left,colorArrayPolar_smul_right,colorWilsonResponse_smul]
    · simp only [fineHQuartic,Function.update_self,
        Function.update_of_ne (show (0:Fin 4)≠3 by omega),
        Function.update_of_ne (show (1:Fin 4)≠3 by omega),
        Function.update_of_ne (show (2:Fin 4)≠3 by omega),
        finePolar_smul_right,colorArrayPolar_smul_right,colorWilsonResponse_smul]

theorem fineHMultilinear_apply (cut:Paper.Lattice N) (v:Fin 4→RawFine N) :
    fineHMultilinear cut v=fineHQuartic cut v := rfl

def quarticCost : ℝ := 8*colorCoordinateCost

theorem quarticCost_nonneg : 0≤quarticCost := mul_nonneg (by norm_num) colorCoordinateCost_nonneg

theorem fineHQuartic_bound (cut:Paper.Lattice N) (v:Fin 4→RawFine N) :
    ‖fineHQuartic cut v‖≤quarticCost*∏ i,‖v i‖ := by
  let A:=finePolar (v 0) (v 1)
  let B:=finePolar (v 2) (v 3)
  have hcol : ‖colorArrayPolar A B‖≤colorCoordinateCost*‖A‖*‖B‖ := colorArrayPolar_norm _ _
  have ha:=finePolar_norm (v 0) (v 1)
  have hb:=finePolar_norm (v 2) (v 3)
  change ‖colorWilsonResponse cut (colorArrayPolar A B)‖≤_
  apply (colorWilsonResponse_norm ..).trans
  apply (mul_le_mul_of_nonneg_left hcol (by norm_num)).trans
  have hle:colorCoordinateCost*‖A‖*‖B‖≤colorCoordinateCost*(‖v 0‖*‖v 1‖)*(‖v 2‖*‖v 3‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha colorCoordinateCost_nonneg) hb
      (norm_nonneg _) (mul_nonneg colorCoordinateCost_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  apply (mul_le_mul_of_nonneg_left hle (by norm_num)).trans
  unfold quarticCost
  rw [Fin.prod_univ_four]
  ring_nf
  exact le_rfl

def fineHQuarticCLM (cut:Paper.Lattice N) :
    ContinuousMultilinearMap ℝ (fun _:Fin 4=>RawFine N) (FieldOp N) :=
  (fineHMultilinear cut).mkContinuous quarticCost (fun v=>fineHQuartic_bound cut v)

theorem fineHQuarticCLM_apply (cut:Paper.Lattice N) (v:Fin 4→RawFine N) :
    fineHQuarticCLM cut v=fineHQuartic cut v := rfl

theorem fineHQuarticCLM_norm (cut:Paper.Lattice N) : ‖fineHQuarticCLM cut‖≤quarticCost := by
  unfold fineHQuarticCLM
  exact MultilinearMap.mkContinuous_norm_le _ quarticCost_nonneg _

theorem rawFineH_quartic (cut:Paper.Lattice N) :
    rawFineH cut=(fun U=>constantH N+fineHQuarticCLM cut (fun _=>U)) := by
  funext U
  unfold rawFineH
  rw [actual_rawH_decomp]
  rfl

/-- A genuine fine SU2 field has sup norm ≤1, unlike arbitrary raw
fundamental matrices. All ambient directional derivative budgets
below retain their norm growth factor at arbitrary raw points. -/
theorem fine_SU2_base_norm (U:GaugeField (N*2)) : ‖embedRaw U‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : 0≤(1:ℝ))).mpr
  intro e
  change ‖(U e).val‖≤1
  have hu := (mem_specialUnitaryGroup_iff.mp (U e).property).1
  exact (CStarRing.norm_of_mem_unitary hu).le

#print axioms rawFineH_exact
#print axioms fineHMultilinear_apply
#print axioms fineHQuartic_bound
#print axioms fineHQuarticCLM_norm
#print axioms rawFineH_quartic
#print axioms fine_SU2_base_norm
end Step18Aux.LocalHeat.Derivative

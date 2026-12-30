import PairedWords.GaugeCurvature

/-! The forward and backward transports cancel the frame change at the far endpoint. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n)

abbrev Triplet (n : ℕ) := Site n → Fin 3 → ℂ

def colors (g : Site n → SU2) (v : Triplet n) : Triplet n :=
  fun x => adMatrix (g x) *ᵥ v x

theorem color_step (μ : Fin 4) (x : Site n) (v : Triplet n) :
    colorDiff U μ v x =
      (1/2:ℂ) • (adMatrix (U (x,μ)) *ᵥ v (advance x μ) -
        star (adMatrix (U (retreat x μ,μ))) *ᵥ v (retreat x μ)) := by
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Matrix.mulVec,dotProduct,
    Matrix.star_apply,real_ad,colorDiff,adMatrix,Complex.star_def,Complex.conj_ofReal]

theorem colors_step (μ : Fin 4) (v : Triplet n) :
    colorDiff (gauge ∅ g U) μ (colors g v) = colors g (colorDiff U μ v) := by
  funext x
  rw [color_step,colors,colors,colors,color_step,Matrix.mulVec_smul,Matrix.mulVec_sub]
  simp only [gauge_at,adjoint_mul,adjoint_inverse,star_mul,star_star,LatticeMove.advance_retreat,
    Matrix.mulVec_mulVec,Matrix.mul_assoc,adjoint_unitaryL,Matrix.mul_one]

theorem color_gauge (ds : List (Fin 4)) (ρ σ : Fin 4) :
    ds.foldr (colorDiff (gauge ∅ g U))
        (fun y b => (curvatureCoord (gauge ∅ g U) y ρ σ b : ℂ)) =
    colors g (ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ))) := by
  induction ds with
  | nil => exact funext fun x => funext (curvature_gauge g U x ρ σ)
  | cons μ ds ih => rw [List.foldr_cons,ih,List.foldr_cons,colors_step]

#print axioms PairedWords.Triplet
#print axioms PairedWords.colors
#print axioms PairedWords.color_step
#print axioms PairedWords.colors_step
#print axioms PairedWords.color_gauge

end PairedWords
end

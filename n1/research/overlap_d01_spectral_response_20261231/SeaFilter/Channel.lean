import SeaFilter.Filtered

/-! Equal colour components for every complex height test, with the AP and Weyl phases kept in their original order. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

open SeaEndpoint

def hit (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (i l : Fin 4)
    (a : Fin 3) (v : ℝ → ℂ) : ℂ :=
  value s (transport (.edge x i) (otherSpin i l) a) (pairedFamily s (readRow s (x,l,a)))
    (fun P => v P.2)

variable (x : Site s.reference.geometry.n) (i l : Fin 4) (a : Fin 3) (v : ℝ → ℂ)

include hs

theorem channel_equal : hit s x i l a v = hit s x i l 0 v := by
  apply rotate_three (fun k => hit s x i l k v)
  intro k
  have e := rotate_value hs
    (g:=cycleSites _) (a:=1) (b:=1)
    (f:=transport (.edge x i) (otherSpin i l) k)
    (w:=readRow s (x,l,k))
    (v:=transport (.edge x i) (otherSpin i l) (k+1))
    (u:=readRow s (x,l,k+1))
    (by
      intro U
      rw [one_smul,untwist,untwist _ _ (k+1),Pi.smul_apply,Pi.smul_apply,pull_scale,cycle_row])
    (by
      intro U
      rw [one_smul,idle_profile,idle_profile (s:=s) l x (k+1),cycle_row])
    (fun P => v P.2)
  rw [star_one,one_mul,one_mul] at e
  exact e

theorem row_scale (z : ℂ) (f w : Family s) :
    value s (z • f) (pairedFamily s w) (fun P => v P.2) =
      z * value s f (pairedFamily s w) (fun P => v P.2) := by
  have p (U : Field s) : observed s (z • f) (pairedFamily s w) (fun P => v P.2) U =
      z * observed s f (pairedFamily s w) (fun P => v P.2) U := by
    simp only [observed,SeaSpectator.packet,Finset.mul_sum,charge_formula hs,
      piece,pairedFamily,← as_line,Pi.smul_apply,pairing,smul_dotProduct,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro c _
    ring
  unfold value
  simp_rw [p]
  rw [integral_const_mul,mul_div_assoc]

theorem hit_read :
    diagRead s (fun U => insert U i v) (x,l,a) =
      -(coefficient (s:=s) x i l * hit s x i l a v) := by
  rw [row_value hs]
  change -value s (phase i l • SeaRoots.segment (.edge x i) (otherSpin i l) a) _ _ = _
  rw [← seam_action,← mul_smul,row_scale hs]
  rfl

#print axioms XuGap.SeaFilter.hit
#print axioms XuGap.SeaFilter.channel_equal
#print axioms XuGap.SeaFilter.row_scale
#print axioms XuGap.SeaFilter.hit_read

end XuGap.SeaFilter

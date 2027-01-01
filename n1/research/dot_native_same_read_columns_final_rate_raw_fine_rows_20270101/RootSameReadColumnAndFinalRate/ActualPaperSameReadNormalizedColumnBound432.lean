import ActualPaperSameReadNormalizedColumnDifference432
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Positivity

/-! Exact dimension-free Euclidean operator-norm estimate for Packet211's
same-read identity. This is a conditional finite matrix bound; an original
weighted physical profile is not identified with this Euclidean metric
without its own source comparison. -/
namespace Paper
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

theorem actualPaperSameReadNormalizedColumnNorm432
    (P:Matrix J I ℂ)(Bf Bc:Matrix I J ℂ)(Af Ac:Matrix J J ℂ)
    (hfr:(P*Bf)*Af=1)(hcl:Ac*(P*Bc)=1):
    ‖Bf*Af-Bc*Ac‖≤(1+‖Bc*Ac‖*‖P‖)*‖Bf-Bc‖*‖Af‖:=by
  rw [actualPaperSameReadNormalizedColumnDifference432 P Bf Bc Af Ac hfr hcl]
  have hI:‖(1:Matrix I I ℂ)‖≤1:=by
    rw [←Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).2
    intro i; simp
  have hproj:‖(1:Matrix I I ℂ)-(Bc*Ac)*P‖≤1+‖Bc*Ac‖*‖P‖:=
    (norm_sub_le _ _).trans (add_le_add hI (Matrix.l2_opNorm_mul _ _))
  calc
    _ ≤ ‖((1:Matrix I I ℂ)-(Bc*Ac)*P)*(Bf-Bc)‖*‖Af‖:=Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(1:Matrix I I ℂ)-(Bc*Ac)*P‖*‖Bf-Bc‖*‖Af‖:=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1+‖Bc*Ac‖*‖P‖)*‖Bf-Bc‖*‖Af‖:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hproj (norm_nonneg _)) (norm_nonneg _)

theorem actualPaperSameReadNormalizedColumnPrice432
    (P:Matrix J I ℂ)(Bf Bc:Matrix I J ℂ)(Af Ac:Matrix J J ℂ)
    (hfr:(P*Bf)*Af=1)(hcl:Ac*(P*Bc)=1)
    (a b c p δ:ℝ)(ha:0≤a)(hb:0≤b)(hc:0≤c)(hp:0≤p)(hδ:0≤δ)
    (hB:‖Bf-Bc‖≤a*δ)(hAf:‖Af‖≤b)(hDc:‖Bc*Ac‖≤c)(hP:‖P‖≤p):
    ‖Bf*Af-Bc*Ac‖≤(1+c*p)*a*b*δ:=by
  have hproj:1+‖Bc*Ac‖*‖P‖≤1+c*p:=
    add_le_add le_rfl (mul_le_mul hDc hP (norm_nonneg _) hc)
  calc
    _ ≤ (1+‖Bc*Ac‖*‖P‖)*‖Bf-Bc‖*‖Af‖:=
      actualPaperSameReadNormalizedColumnNorm432 P Bf Bc Af Ac hfr hcl
    _ ≤ (1+c*p)*(a*δ)*b:=by
      apply mul_le_mul
      · exact mul_le_mul hproj hB (norm_nonneg _) (by positivity)
      · exact hAf
      · exact norm_nonneg _
      · positivity
    _ = (1+c*p)*a*b*δ:=by ring

end
end Paper
#print axioms Paper.actualPaperSameReadNormalizedColumnNorm432
#print axioms Paper.actualPaperSameReadNormalizedColumnPrice432

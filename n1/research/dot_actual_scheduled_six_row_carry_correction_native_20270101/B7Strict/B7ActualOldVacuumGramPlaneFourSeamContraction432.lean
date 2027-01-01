import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Exact finite half-plane Gram seam contraction, OA Vacuum energy
zero Lemma2(7). The actual original half-kernel and channel isometry
must be supplied by the true auxiliary plane source. -/
noncomputable section
namespace B7ActualOldWinding
open scoped BigOperators InnerProductSpace
variable {A H:Type*}[Fintype A][NormedAddCommGroup H][InnerProductSpace ℂ H]

def planePair (K:A→H)(T:H≃ₗᵢ[ℂ]H):ℂ:=∑a,inner ℂ (K a) (T (K a))
def planeUntwisted (K:A→H):ℝ:=∑a,‖K a‖^2

theorem plane_seam_contraction (K:A→H)(T:H≃ₗᵢ[ℂ]H):
    ‖planePair K T‖≤planeUntwisted K:=by
  unfold planePair planeUntwisted
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  calc
    _≤‖K a‖*‖T (K a)‖:=norm_inner_le_norm _ _
    _=‖K a‖^2:=by rw [T.norm_map,pow_two]

theorem plane_limit_seam_contraction (K:ℕ→A→H)(T:H≃ₗᵢ[ℂ]H)
    (z:ℂ)(p:ℝ)
    (hZ:Filter.Tendsto (fun l=>planePair (K l) T) Filter.atTop (nhds z))
    (hP:Filter.Tendsto (fun l=>planeUntwisted (K l)) Filter.atTop (nhds p)):
    ‖z‖≤p:=
  le_of_tendsto_of_tendsto hZ.norm hP
    (Filter.Eventually.of_forall fun l=>plane_seam_contraction (K l) T)

theorem four_actual_axes (v:Fin 5→ℂ)
    (h:∀i:Fin 4,‖v i.succ‖≤‖v i.castSucc‖):
    ‖v 4‖≤‖v 0‖:=
  (h 3).trans ((h 2).trans ((h 1).trans (h 0)))

end B7ActualOldWinding

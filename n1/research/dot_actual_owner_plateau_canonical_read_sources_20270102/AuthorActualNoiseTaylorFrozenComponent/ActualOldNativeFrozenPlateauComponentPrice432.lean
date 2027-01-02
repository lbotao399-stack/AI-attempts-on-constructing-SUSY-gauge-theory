import ActualOldNativeFrozenPlateauPhysicalExp432
import ActualOldNativeFrozenCompactLogReentry432
import ActualOldCompactGivenMinSameRaw432
/-! Original frozen profile (10.16). On its true plateau, and only
there, the physical relative group element is reconstructed by the
small clipped log. A local Eq(10.6) relative-copy chord bound can
place the actual frozen link in this plateau if the chosen c_frozen
is large enough and the stage small enough. No claim about hard
frozen link values elsewhere. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section

/-- The same true plateau log is small in each physical real
color. The group equality alone would not bound unclipped or
wrapped coordinates. -/
theorem actualOldNativeFrozenPlateauComponentPrice432(u:SU2)
    (dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(hd:dchart≤1)(hs:0<cfrozen*t)
    (hc:chord u<dchart)(hsmall:(Real.pi/2)*chord u≤cfrozen*t)
    (hχ:∀x:ℝ,0≤x→x≤1→χ x=1)(c:Fin 3):
    |actualOldNativeFrozenLogProfile432 u dchart cfrozen t χ c|≤cfrozen*t:=by
  have hu:chord u<1:=hc.trans_le hd
  have hθ:0≤angle u:=Real.arccos_nonneg _
  have hangle:angle u≤cfrozen*t:=(actualOldCompactAngleLeChord432 u).trans hsmall
  have hsq:∑d:Fin 3,(actualOldNativeFrozenSmallLog432 u d)^2≤(cfrozen*t)^2:=by
    rw [actualOldNativeFrozenSmallLogSq432 u hu]
    exact (sq_le_sq₀ hθ hs.le).2 hangle
  have h1:0≤(∑d:Fin 3,(actualOldNativeFrozenSmallLog432 u d)^2)/(cfrozen*t)^2:=by positivity
  have h2:(∑d:Fin 3,(actualOldNativeFrozenSmallLog432 u d)^2)/(cfrozen*t)^2≤1:=
    (div_le_iff₀ (sq_pos_of_pos hs)).2 (by simpa only [one_mul] using hsq)
  unfold actualOldNativeFrozenLogProfile432
  rw [if_pos hc]
  dsimp only
  rw [hχ _ h1 h2,mul_one]
  have hsingle:(actualOldNativeFrozenSmallLog432 u c)^2≤∑d:Fin 3,(actualOldNativeFrozenSmallLog432 u d)^2:=
    Finset.single_le_sum (fun d _=>sq_nonneg (actualOldNativeFrozenSmallLog432 u d)) (Finset.mem_univ c)
  apply (sq_le_sq₀ (abs_nonneg _) hs.le).mp
  rw [sq_abs]
  exact hsingle.trans hsq
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenPlateauComponentPrice432

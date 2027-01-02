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

theorem actualOldNativeFrozenPlateauPhysicalExp432(u:SU2)
    (dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(hd: dchart≤1)(hs:0<cfrozen*t)
    (hc:chord u<dchart)
    (hsmall:(Real.pi/2)*chord u≤cfrozen*t)
    (hχ:∀x:ℝ,0≤x→x≤1→χ x=1):
    actualFrameExpGroup (fun c=>actualOldNativeFrozenLogProfile432 u dchart cfrozen t χ c)=u:=by
  have hu:chord u<1:=hc.trans_le hd
  have hθ:0≤angle u:=Real.arccos_nonneg _
  have hangle:angle u≤cfrozen*t:=(actualOldCompactAngleLeChord432 u).trans hsmall
  have hsq:∑c:Fin 3,(actualOldNativeFrozenSmallLog432 u c)^2≤(cfrozen*t)^2:=by
    rw [actualOldNativeFrozenSmallLogSq432 u hu]
    exact (sq_le_sq₀ hθ hs.le).2 hangle
  have h1:0≤(∑c:Fin 3,(actualOldNativeFrozenSmallLog432 u c)^2)/(cfrozen*t)^2:=by positivity
  have h2:(∑c:Fin 3,(actualOldNativeFrozenSmallLog432 u c)^2)/(cfrozen*t)^2≤1:=by
    exact (div_le_iff₀ (sq_pos_of_pos hs)).2 (by simpa only [one_mul] using hsq)
  have he:(fun c=>actualOldNativeFrozenLogProfile432 u dchart cfrozen t χ c)=actualOldCompactLogVector432 u:=by
    funext c
    unfold actualOldNativeFrozenLogProfile432
    rw [if_pos hc]
    dsimp only
    rw [hχ _ h1 h2,mul_one]
    exact congrFun (actualOldNativeFrozenCompactLogReentry432 u hu) c
  rw [he]
  exact actualOldCompactLogExp432 u (hu.trans (by norm_num))

theorem actualOldNativeFrozenPlateauFromRelativeCopy432(Ubar UF:SU2)
    (dchart cfrozen t Crel:ℝ)(χ:ℝ→ℝ)
    (hd:dchart≤1)(ht:0<t)(hf:0<cfrozen)
    (hRel:chord (UF*Ubar⁻¹)≤Crel*t)
    (hChart:Crel*t<dchart)(hscale:(Real.pi/2)*Crel≤cfrozen)
    (hχ:∀x:ℝ,0≤x→x≤1→χ x=1):
    actualFrameExpGroup (fun c=>actualOldNativeFrozenLogProfile432
      (UF*Ubar⁻¹) dchart cfrozen t χ c)*Ubar=UF:=by
  have hsmall:(Real.pi/2)*chord (UF*Ubar⁻¹)≤cfrozen*t:=by
    calc
      _≤(Real.pi/2)*(Crel*t):=mul_le_mul_of_nonneg_left hRel (by positivity)
      _=((Real.pi/2)*Crel)*t:=by ring
      _≤cfrozen*t:=mul_le_mul_of_nonneg_right hscale ht.le
  rw [actualOldNativeFrozenPlateauPhysicalExp432 _ dchart cfrozen t χ hd
    (mul_pos hf ht) (hRel.trans_lt hChart) hsmall hχ]
  group
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenPlateauPhysicalExp432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenPlateauFromRelativeCopy432

import ActualMeasuredBubbleLoopRosterJan02
import ActualOriginalOneSiteGeneratedBanksJan02
import OriginalActualNativeCurvatureChord851

/-! Exact selected physical auxiliary field and signed pullback curvature
cap. Centering and old-row translation do not change face chords.
Four signed orientations use their own lower corner and actual inverse.
Source-only; no change to the selected field or Gaussian law. -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open XuGap.ActualNativeSignedRootedPredictor851
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualPaperWeakChordJan02(U:Paper.GaugeField N)(δ:ℝ):Prop:=
  ∀x i j,i≠j → chord(sourceLink (Paper.plaquette U x i j))≤δ

theorem actualPaperChordTranslateJan02(U:Paper.GaugeField N)(a:Paper.Lattice N)
    (δ:ℝ)(h:actualPaperWeakChordJan02 U δ):
    actualPaperWeakChordJan02 (fun e=>U (e.1+a,e.2)) δ:=by
  intro x i j hij
  have he:Paper.plaquette (fun e=>U (e.1+a,e.2)) x i j=
      Paper.plaquette U (x+a) i j:=by
    simp only [Paper.plaquette]
    rw [show x+Paper.unitStep i+a=x+a+Paper.unitStep i by abel,
      show x+Paper.unitStep j+a=x+a+Paper.unitStep j by abel]
  rw [he]
  exact h _ _ _ hij

theorem actualPaperCenteredFineWeakChordJan02
    (L:ℕ)(cut:Paper.Lattice N)(U:Config N.val)(δ:ℝ)
    (h:∀x i j,i≠j → chord (plaquetteGroup U x i j)≤δ):
    actualPaperWeakChordJan02 (centeredFineOfOriginal N L cut U) δ:=by
  unfold centeredFineOfOriginal actualCenteredFineField
  apply actualPaperChordTranslateJan02
  intro x i j hij
  let y:=(siteEquiv N cut).symm x
  have hy:siteEquiv N cut y=x:=Equiv.apply_symm_apply _ _
  rw [←hy,paperPlaquette_group N cut U y i j,link_round_left]
  exact h y i j hij

theorem actualStationaryHSpatialUnitJan02(h:ActualStationaryHChannel)
    (t x:Paper.Lattice N)(i:Fin 4):
    actualStationaryHSpatial h t (x+Paper.unitStep i)=
      actualStationaryHSpatial h t x+
        (if h.2 i then Paper.unitStep(h.1 i) else -Paper.unitStep(h.1 i)):=by
  funext j
  by_cases e:j=h.1 i
  · subst j
    by_cases b:h.2 i <;>
      simp [actualStationaryHSpatial,Paper.unitStep,b] <;> abel
  · have en:h.1.symm j≠i:=fun he=>e (by simpa using congrArg h.1 he)
    simp [actualStationaryHSpatial,Paper.unitStep,e,en]

def actualStationaryHPlaquetteLowerJan02(h:ActualStationaryHChannel)
    (t x:Paper.Lattice N)(i j:Fin 4):Paper.Lattice N:=
  actualStationaryHSpatial h t x-
    (if h.2 i then 0 else Paper.unitStep(h.1 i))-
    (if h.2 j then 0 else Paper.unitStep(h.1 j))

theorem actualStationaryHPlaquetteConjJan02(h:ActualStationaryHChannel)
    (t x:Paper.Lattice N)(U:Paper.GaugeField N)(i j:Fin 4):
    let y:=actualStationaryHPlaquetteLowerJan02 h t x i j
    let P:=Paper.plaquette U y (h.1 i) (h.1 j)
    ∃w:Paper.SU2,Paper.plaquette (actualStationaryHPullField h t U) x i j=
      w*(if h.2 i=h.2 j then P else P⁻¹)*w⁻¹:=by
  let y:=actualStationaryHPlaquetteLowerJan02 h t x i j
  let a:=U(y,h.1 i)
  let b:=U(y+Paper.unitStep(h.1 i),h.1 j)
  let c:=U(y+Paper.unitStep(h.1 j),h.1 i)
  let d:=U(y,h.1 j)
  have hP:Paper.plaquette U y (h.1 i) (h.1 j)=a*b*c⁻¹*d⁻¹:=by
    simp [Paper.plaquette,a,b,c,d,mul_inv_rev,mul_assoc]
  have hbase:actualStationaryHSpatial h t x=
      y+(if h.2 i then 0 else Paper.unitStep(h.1 i))+
        (if h.2 j then 0 else Paper.unitStep(h.1 j)):=by
    unfold y actualStationaryHPlaquetteLowerJan02
    abel
  by_cases hi:h.2 i <;> by_cases hj:h.2 j
  · refine ⟨1,?_⟩
    simp only [hi,hj,if_pos rfl,one_mul,inv_one,mul_one,hP]
    unfold Paper.plaquette actualStationaryHPullField actualStationaryHPositiveRead
    simp [actualStationaryHSpatialUnitJan02,hi,hj,hbase,a,b,c,d,mul_inv_rev,mul_assoc]
  · refine ⟨d⁻¹,?_⟩
    have hj':h.2 j=false:=Bool.eq_false_iff.mpr hj
    simp only [hi,hj',Bool.true_eq_false,if_false,hP]
    unfold Paper.plaquette actualStationaryHPullField actualStationaryHPositiveRead
    simp [actualStationaryHSpatialUnitJan02,hi,hj',hbase,a,b,c,d,mul_inv_rev,mul_assoc]
    group
  · refine ⟨a⁻¹,?_⟩
    have hi':h.2 i=false:=Bool.eq_false_iff.mpr hi
    simp only [hi',hj,Bool.false_eq_true,if_false,hP]
    unfold Paper.plaquette actualStationaryHPullField actualStationaryHPositiveRead
    simp [actualStationaryHSpatialUnitJan02,hi',hj,hbase,a,b,c,d,mul_inv_rev,mul_assoc]
    group
  · refine ⟨(a*b)⁻¹,?_⟩
    have hi':h.2 i=false:=Bool.eq_false_iff.mpr hi
    have hj':h.2 j=false:=Bool.eq_false_iff.mpr hj
    simp only [hi',hj',if_pos rfl,hP]
    unfold Paper.plaquette actualStationaryHPullField actualStationaryHPositiveRead
    simp [actualStationaryHSpatialUnitJan02,hi',hj',hbase,a,b,c,d,mul_inv_rev,mul_assoc]
    group

theorem actualStationaryHPullWeakChordJan02(h:ActualStationaryHChannel)
    (t:Paper.Lattice N)(U:Paper.GaugeField N)(δ:ℝ)
    (hU:actualPaperWeakChordJan02 U δ):
    actualPaperWeakChordJan02 (actualStationaryHPullField h t U) δ:=by
  intro x i j hij
  obtain ⟨w,hw⟩:=actualStationaryHPlaquetteConjJan02 h t x U i j
  rw [hw,actualTopPaperChordConjugate432]
  split
  · exact hU _ _ _ (fun he=>hij(h.1.injective he))
  · rw [actualOldPaperChordInverse432]
    exact hU _ _ _ (fun he=>hij(h.1.injective he))

theorem actualSelectedFinePulledWeakChordJan02
    (L:ℕ)(cut shift t:Paper.Lattice N)(U:Config N.val)(h:ActualStationaryHChannel)
    (δ:ℝ)(hU:∀x i j,i≠j → chord(plaquetteGroup U x i j)≤δ):
    actualPaperWeakChordJan02
      (actualStationaryHPullField h t
        (fun e=>centeredFineOfOriginal N L cut U (e.1+shift,e.2))) δ:=
  actualStationaryHPullWeakChordJan02 h t _ δ
    (actualPaperChordTranslateJan02 _ shift δ
      (actualPaperCenteredFineWeakChordJan02 L cut U δ hU))

/-- Exact physical Pauli coordinate agrees with original native curvature.
Use native quaternion chord theorem; no change of color basis. -/
theorem actualPaperCurvatureChordJan02(u:Paper.SU2)(a:Fin 3):
    |actualStationaryPaperCurvature u a|≤chord(sourceLink u):=by
  have he:actualStationaryPaperCurvature u a=curvature (sourceLink u) a:=by
    unfold actualStationaryPaperCurvature curvature colorCoeff traceReal
    rw [original_color_basis]
    rfl
  rw [he]
  have hs: (curvature (sourceLink u) a)^2≤
      ∑ b:Fin 3,(curvature (sourceLink u) b)^2:=
    Finset.single_le_sum (fun b _=>sq_nonneg _) (Finset.mem_univ a)
  have hh:=curvature_chord_le (sourceLink u)
  have hn:0≤chord(sourceLink u):=Real.sqrt_nonneg _
  nlinarith [abs_nonneg (curvature (sourceLink u) a),
    sq_abs (curvature (sourceLink u) a)]

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02

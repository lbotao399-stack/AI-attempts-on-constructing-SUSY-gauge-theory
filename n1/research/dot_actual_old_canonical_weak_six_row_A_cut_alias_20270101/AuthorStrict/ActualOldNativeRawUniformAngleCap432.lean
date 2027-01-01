import ActualOldCompactGivenMinSameRaw432
import ActualOldNativeRawTransformedQChord432

/-! Common-left angular minimization has a cardinality-independent pointwise cap:
one component costs no more than the average, then the same common-left
group element transports every component. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I]

theorem actualOldNativeChordLeAngle432(u:SU2):chord u≤angle u:=by
  have hθ0:0≤angle u:=Real.arccos_nonneg _
  have hθπ:angle u≤Real.pi:=Real.arccos_le_pi _
  have hs0:0≤Real.sin (angle u/2):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs:chord u=2*Real.sin (angle u/2):=by
    have hch:=chord_sq u
    rw [←nativeAngleCos u] at hch
    have hh:=Real.cos_two_mul (angle u/2)
    rw [show 2*(angle u/2)=angle u by ring] at hh
    have hc0:0≤chord u:=Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hc0 (by positivity : 0≤2*Real.sin (angle u/2))).mp
    nlinarith [Real.sin_sq_add_cos_sq (angle u/2)]
  rw [hs]
  linarith [Real.sin_le (show 0≤angle u/2 by positivity)]

theorem actualOldNativeMeanAngleMinUniform432(h:I→SU2)(c:SU2)(ε:ℝ)(hε:0≤ε)
    (hweak:∀i,chord (h i)≤ε)
    (hc:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q):
    ∀i,angle (c*h i)≤(Real.pi/2)*(Real.pi/2+2)*ε:=by
  let d:ℝ:=(Real.pi/2)*ε
  have hd:0≤d:=by unfold d; positivity
  have htrial:actualOldCompactMeanAngleCost432 h 1≤(Fintype.card I:ℝ)*d^2:=by
    unfold actualOldCompactMeanAngleCost432
    calc
      _≤∑i:I,d^2:=by
        apply Finset.sum_le_sum
        intro i _
        rw [one_mul]
        apply (sq_le_sq₀ (Real.arccos_nonneg _) hd).2
        exact (actualOldCompactAngleLeChord432 _).trans (mul_le_mul_of_nonneg_left (hweak i) (by positivity))
      _=_:=by simp
  have hex:∃j:I,angle (c*h j)≤d:=by
    by_contra hn
    push_neg at hn
    have hj:(∑i:I,d^2)<∑i:I,(angle (c*h i))^2:=by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty
      · intro i _
        exact (sq_lt_sq₀ hd (Real.arccos_nonneg _)).2 (hn i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hj
    exact (not_lt_of_ge ((hc 1).trans htrial)) hj
  obtain ⟨j,hj⟩:=hex
  have hcc:chord c≤d+ε:=by
    have hmul:=nativeChordMul (c*h j) (h j)⁻¹
    rw [show c*h j*(h j)⁻¹=c by group,chordInv] at hmul
    exact hmul.trans (add_le_add ((actualOldNativeChordLeAngle432 _).trans hj) (hweak j))
  intro i
  have hhi:chord (c*h i)≤d+ε+ε:=(nativeChordMul c (h i)).trans (add_le_add hcc (hweak i))
  have hh:=(actualOldCompactAngleLeChord432 (c*h i)).trans (mul_le_mul_of_nonneg_left hhi (by positivity))
  unfold d at hh
  exact hh.trans_eq (by ring)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMeanAngleMinUniform432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
theorem actualOldNativeRootedMinUniformChord432
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)(r:I)(hr:h r=1)
    (ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)(hW:∀i j o,chord (W i j o)≤ε):
    ∀i,chord (h i)≤12*ε:=by
  obtain ⟨x0,hx⟩:=actualRowPointwiseCluster W w hw hs rev hWrev hwrev hself h hmin ε hε hsmall hW
  have hroot:=hx r
  rw [hr,one_mul,chordInv] at hroot
  intro i
  have hh:=nativeChordMul (h i*(h x0)⁻¹) (h x0)
  rw [show (h i*(h x0)⁻¹)*(h x0)=h i by group] at hh
  linarith [hx i]

theorem actualOldNativeRootedMinUniformAngle432
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)(r:I)(hr:h r=1)
    (ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)(hW:∀i j o,chord (W i j o)≤ε)
    (c:SU2)(hc:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q):
    ∀i,angle (c*h i)≤(Real.pi/2)*(Real.pi/2+2)*(12*ε):=
  actualOldNativeMeanAngleMinUniform432 h c (12*ε) (by positivity)
    (actualOldNativeRootedMinUniformChord432 W w hw hs rev hWrev hwrev hself h hmin r hr ε hε hsmall hW) hc
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRootedMinUniformChord432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRootedMinUniformAngle432

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! Exact #1699 Angle(5)-(7) algebra on the actual full observer Gram.
Underlying real Hilbert spaces of physical complex counting coordinates.
P is the full uncut polar row projection, E is the original LOW spectral
projection of H=D*D; C is actual normalized geometric R² barB, with
same kernel and row span. No commutation between P and E assumed. -/
namespace XuGap.ActualMovingLowAngle851
open scoped InnerProductSpace
noncomputable section
variable {V Y:Type}[NormedAddCommGroup V][InnerProductSpace ℝ V]
  [NormedAddCommGroup Y][InnerProductSpace ℝ Y]

theorem projectionNormSplit (P:V→ₗ[ℝ]V)
    (hPs:∀ x y,⟪P x,y⟫_ℝ=⟪x,P y⟫_ℝ)
    (hPi:∀ x,P (P x)=P x)(v:V):
    ‖v-P v‖^2=‖v‖^2-‖P v‖^2:=by
  rw [norm_sub_sq_real]
  have hp:⟪v,P v⟫_ℝ=‖P v‖^2:=by
    rw [←hPi v,←hPs v (P v),real_inner_self_eq_norm_sq]
    rw [hPi v]
  rw [hp]
  ring

theorem actualWholeLowProjectionDeficit (P E:V→ₗ[ℝ]V)(C:V→ₗ[ℝ]Y)(ε:ℝ)
    (hε:0≤ε)(hPs:∀ x y,⟪P x,y⟫_ℝ=⟪x,P y⟫_ℝ)(hPi:∀ x,P (P x)=P x)
    (hEs:∀ x y,⟪E x,y⟫_ℝ=⟪x,E y⟫_ℝ)(hEi:∀ x,E (E x)=E x)
    (hC:∀ v,‖C v‖≤‖v‖)(hCP:∀ v,C (P v)=C v)
    (hvariance:∀ v,E v=v→‖v‖^2-‖C v‖^2≤ε*‖v‖^2)
    (v:V)(hker:P v=0):
    ‖E v‖^2≤ε*‖v‖^2:=by
  let u:=E v
  have hu:E u=u:=hEi v
  have hc:‖C u‖≤‖P u‖:=by rw [←hCP u]; exact hC _
  have hd:‖u-P u‖^2≤ε*‖u‖^2:=by
    rw [projectionNormSplit P hPs hPi]
    exact (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) _).trans (hvariance u hu)
  have hi:⟪u,v⟫_ℝ=‖u‖^2:=by
    calc
      _=⟪E u,v⟫_ℝ:=by rw [hu]
      _=⟪u,E v⟫_ℝ:=hEs u v
      _=_:=real_inner_self_eq_norm_sq _
  have hi2:⟪u-P u,v⟫_ℝ=‖u‖^2:=by
    rw [inner_sub_left,hPs, hker,inner_zero_right,sub_zero,hi]
  have hcauchy:‖u‖^2≤‖u-P u‖*‖v‖:=by
    rw [←hi2]
    exact real_inner_le_norm _ _
  by_cases hz:‖u‖=0
  · have hεu:0≤ε*‖v‖^2:=by positivity
    change ‖u‖^2≤_
    rw [hz]
    simpa using hεu
  · have hsq:=pow_le_pow_left₀ (sq_nonneg ‖u‖) hcauchy 2
    rw [mul_pow] at hsq
    have hh:‖u‖^2*‖u‖^2≤(ε*‖u‖^2)*‖v‖^2:=by
      calc
        _=(‖u‖^2)^2:=by ring
        _≤_:=hsq
        _≤_:=mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    have hh':‖u‖^2*‖u‖^2≤(ε*‖v‖^2)*‖u‖^2:=by convert hh using 1 <;> ring
    exact le_of_mul_le_mul_right hh' (sq_pos_of_ne_zero hz)
theorem actualMovingWholeKernelFloor (P E:V→ₗ[ℝ]V)(C D:V→ₗ[ℝ]Y)(ε h:ℝ)
    (hε:0≤ε)(hPs:∀ x y,⟪P x,y⟫_ℝ=⟪x,P y⟫_ℝ)(hPi:∀ x,P (P x)=P x)
    (hEs:∀ x y,⟪E x,y⟫_ℝ=⟪x,E y⟫_ℝ)(hEi:∀ x,E (E x)=E x)
    (hC:∀ v,‖C v‖≤‖v‖)(hCP:∀ v,C (P v)=C v)
    (hvariance:∀ v,E v=v→‖v‖^2-‖C v‖^2≤ε*‖v‖^2)
    (hspectral:∀ v,h^2*‖v-E v‖^2≤‖D v‖^2)
    (v:V)(hker:P v=0):
    (1-ε)*h^2*‖v‖^2≤‖D v‖^2:=by
  have he:=actualWholeLowProjectionDeficit P E C ε hε hPs hPi hEs hEi hC hCP hvariance v hker
  calc
    _=h^2*(‖v‖^2-ε*‖v‖^2):=by ring
    _≤h^2*(‖v‖^2-‖E v‖^2):=mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (sq_nonneg _)
    _≤_:=by rw [←projectionNormSplit E hEs hEi]; exact hspectral v
end
end XuGap.ActualMovingLowAngle851
#print axioms XuGap.ActualMovingLowAngle851.projectionNormSplit
#print axioms XuGap.ActualMovingLowAngle851.actualWholeLowProjectionDeficit
#print axioms XuGap.ActualMovingLowAngle851.actualMovingWholeKernelFloor

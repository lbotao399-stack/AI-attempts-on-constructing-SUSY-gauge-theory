import PaperStep13PhysicalLabelPresentation
import Mathlib.Analysis.Normed.Operator.Basic

/-! The local reset uses a genuine intensive anchored read, whereas
the extensive scalar uses the sum over all actual anchors. A volume
factor is present only in the latter; both read the same completed
anchor coefficients. -/
noncomputable section
open Set
open scoped BigOperators
namespace Paper.Step13ActualAnchorReading
open Paper.Step13DependentAnchorLabels Paper.Step13PhysicalLabelPresentation
variable (O:Type*) [Fintype O] [Nonempty O]

def extensive : (O→ℂ)→L[ℂ]ℂ :=
  ∑ o:O,ContinuousLinearMap.proj o

def intensive : (O→ℂ)→L[ℂ]ℂ :=
  ((Fintype.card O:ℂ)⁻¹) • extensive O

omit [Nonempty O] in
theorem extensive_apply (v:O→ℂ):extensive O v=∑ o,v o:=by
  simp [extensive]

theorem extensive_norm : ‖extensive O‖≤(Fintype.card O:ℝ):=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [extensive_apply]
  calc
    _≤∑ o,‖v o‖:=norm_sum_le _ _
    _≤∑ _o:O,‖v‖:=Finset.sum_le_sum (fun o _=>norm_le_pi_norm v o)
    _=_:=by simp

theorem intensive_norm : ‖intensive O‖≤1:=by
  have h:(0:ℝ)<Fintype.card O:=by exact_mod_cast Fintype.card_pos
  rw [intensive,norm_smul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (extensive_norm O) (inv_nonneg.mpr h.le)).trans_eq
    (inv_mul_cancel₀ h.ne')

variable {O} {A I:Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {D:Set A} {F:A→ℂ}

theorem actual_intensive_price (P:Presentation (E:=fun _:O=>ℂ) (D:=D) I F)
    (hP:P.lift=intensive O) (x:A) (hx:x∈D):
    ‖F x‖≤P.cap:=by
  have hcap:0≤P.cap:=by
    obtain ⟨o⟩:=‹Nonempty O›
    simpa using P.budget x hx o ∅
  have hb:‖P.lift‖≤1:=by rw [hP]; exact intensive_norm O
  have hm:=mul_le_mul_of_nonneg_right hb hcap
  exact (actual_bound P x hx).trans (by simpa using hm)

theorem actual_extensive_price (P:Presentation (E:=fun _:O=>ℂ) (D:=D) I F)
    (hP:P.lift=extensive O) (x:A) (hx:x∈D):
    ‖F x‖≤(Fintype.card O:ℝ)*P.cap:=by
  have hcap:0≤P.cap:=by
    obtain ⟨o⟩:=‹Nonempty O›
    simpa using P.budget x hx o ∅
  have hb:‖P.lift‖≤(Fintype.card O:ℝ):=by rw [hP]; exact extensive_norm O
  exact (actual_bound P x hx).trans (mul_le_mul_of_nonneg_right hb hcap)

end Paper.Step13ActualAnchorReading
#print axioms Paper.Step13ActualAnchorReading.extensive_apply
#print axioms Paper.Step13ActualAnchorReading.extensive_norm
#print axioms Paper.Step13ActualAnchorReading.intensive_norm
#print axioms Paper.Step13ActualAnchorReading.actual_intensive_price
#print axioms Paper.Step13ActualAnchorReading.actual_extensive_price

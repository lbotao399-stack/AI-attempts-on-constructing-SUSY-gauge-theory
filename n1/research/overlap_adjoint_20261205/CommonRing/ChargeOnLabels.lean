import CommonRing.RegisteredParity
import XuGap.ActualCommonClassDerivative

/-! Transport the two dotted supercharge identities and their commutation with the mixed derivative to the unphased common labels. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2400000
set_option maxRecDepth 5400

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : ActualRNU18Registry J W Λ} {q bar : Fin 2 → Module.End ℂ W}
    (L : MatrixLabels G.sector) (b : RegistryWard G q bar)
local notation "D" => actualCommonClassDeriv q bar

include b in
theorem registered_bar (f : OriginalRealCompactTest) (p : Bool) (i : Fin 2) (w : W) :
    G.sector.fields.susy.dotted i p (L.smear f p w) =
      descentPhase • L.smear f (!p) (bar i w) :=
  actualCommonClassBar_read G.sector.fields b.labels L.smear (fun _ _ _ => rfl)
    b.parity bar (fun _ _ _ => rfl) f p i w

include b in
theorem registered_derivative (f : OriginalRealCompactTest) (p : Bool) (i j : Fin 2) (w : W) :
    G.sector.fields.susy.deriv i j (L.smear f p w) =
      L.smear f p (D i j w) :=
  actualCommonClassDeriv_read G.sector.fields b.labels L.smear (fun _ _ _ => rfl)
    b.parity q bar (fun _ _ _ => rfl) (fun _ _ _ => rfl) f p i j w

include b L in
theorem registered_anticommute (i j : Fin 2) (w : W) :
    bar i (bar j w) + bar j (bar i w) = 0 := by
  apply L.injective
  intro f p
  have h := G.sector.fields.susy.descent_dotted i j p (L.smear f p w)
  simp only [registered_bar L b,map_smul,Bool.not_not,← smul_add] at h
  rw [map_add]
  have ne : descentPhase ≠ 0 := Complex.exp_ne_zero _
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left ne)).resolve_left ne

include b L in
theorem registered_square (i : Fin 2) (w : W) : bar i (bar i w) = 0 := by
  apply L.injective
  intro f p
  have h := G.sector.fields.susy.dotted_square i p (L.smear f p w)
  simp only [registered_bar L b,map_smul,Bool.not_not] at h
  have ne : descentPhase ≠ 0 := Complex.exp_ne_zero _
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left ne)).resolve_left ne

include b L in
theorem registered_commute (k i j : Fin 2) (w : W) :
    bar k (D i j w) = D i j (bar k w) := by
  apply sub_eq_zero.mp
  apply L.injective
  intro f p
  have h := G.sector.fields.susy.dotted_deriv k i j (!p) (L.smear f (!p) w)
  simp only [registered_derivative L b,registered_bar L b,map_smul,Bool.not_not] at h
  rw [map_sub,sub_eq_zero]
  exact smul_right_injective _ (show descentPhase ≠ 0 from Complex.exp_ne_zero _) h

#print axioms XuGap.NativeSchwartz.registered_bar
#print axioms XuGap.NativeSchwartz.registered_derivative
#print axioms XuGap.NativeSchwartz.registered_anticommute
#print axioms XuGap.NativeSchwartz.registered_square
#print axioms XuGap.NativeSchwartz.registered_commute
end XuGap.NativeSchwartz

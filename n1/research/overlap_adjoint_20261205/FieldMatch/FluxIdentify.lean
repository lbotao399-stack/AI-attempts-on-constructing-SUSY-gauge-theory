import FluxCharges
import LocalBounds.Projection

/-!
# Only the undotted entries on the word pairs are needed for identification
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

variable (R : FluxReadings g e v) (h : wordGraph s v)

omit [CompleteSpace H] in
theorem superalgebra_from_Q {S T : Superalgebra D} (a : S.Q = T.Q) : S = T := by
  have b : S.bar = T.bar := by
    funext i
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [← S.adj,← T.adj,a]
  have c : D1.spin S.P = D1.spin T.P := by
    funext u
    obtain ⟨i,j⟩ := u
    change bispinor S.P i j = bispinor T.P i j
    apply smul_right_injective _ (show (2:ℂ) ≠ 0 by norm_num)
    dsimp only
    rw [← S.mixed,← T.mixed,a,b]
  have d : S.P = T.P := by
    funext i
    rw [← D1.cart_spin S.P i,← D1.cart_spin T.P i,c]
  cases S
  cases T
  congr

def algebraOp (S : Superalgebra D) (i : Fin 2) : Ops D :=
  ⟨S.Q i,S.bar i,S.adj i⟩

theorem identify_flux (S : Superalgebra D)
    (a : ∀ i u w, ⟪(v u:H),R.Q i w⟫_ℂ = ⟪v u,S.Q i (v w)⟫_ℂ) :
    (wordCharges R h).physical = S := by
  apply superalgebra_from_Q
  funext i
  have t : measuredQ R h i = algebraOp S i := by
    apply ops_word h
    intro u w
    rw [← show S.Q i = (algebraOp S i).act from rfl,← a,← measured_action R h]
    rfl
  exact congrArg Ops.act t

#print axioms XuGap.EnergyUnits.superalgebra_from_Q
#print axioms XuGap.EnergyUnits.identify_flux

end EnergyUnits
end XuGap

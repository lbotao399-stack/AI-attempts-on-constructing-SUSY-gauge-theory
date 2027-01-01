import TargetStressTransfer.Low
import TargetStressTransfer.Profile

/-! Recover the smeared field on the reconstruction's smooth domain. Both occurrences of the inverse heat multiplier stay on the finite band. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
def core (sp : U.SpectrumIn forwardCone) (E : ℝ) (v : H) : U.smooth :=
  ⟨band U E v, smooth_low U sp (mem U E v)⟩

def Realizes (sp : U.SpectrumIn forwardCone) (K : ℝ → Op) (A : Field) : Prop :=
  ∀ E, 0 < E → ∀ v, K E v = band U E (A (core U sp E v) : H)

theorem undo_left (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {E : ℝ} (p : 0 < E) (v w : H) :
    ⟪v,back U 1 E zero_lt_one w⟫_ℂ = ⟪back U 1 E zero_lt_one v,w⟫_ℂ := by
  let J := back U 1 E zero_lt_one
  have h := inverts U sp g zero_lt_one p
  have b (z : H) : band U E (J z) = J z := DFunLike.congr_fun h.up z
  have d (z : H) : Recon.heat U κ 1 (J z) = band U E z := DFunLike.congr_fun h.first z
  change ⟪v,J w⟫_ℂ = ⟪J v,w⟫_ℂ
  calc
    _ = ⟪band U E v,J w⟫_ℂ := by rw [← move_star (band_star U E),b]
    _ = ⟪J v,band U E w⟫_ℂ := by rw [← d,← d,(Recon.heat_laws U sp κ g).2 1 zero_lt_one]
    _ = _ := by rw [move_star (band_star U E),b]

theorem undo_shift {E : ℝ} (v : H) (x : E4) :
    back U 1 E zero_lt_one (U.trans x v) = U.trans x (back U 1 E zero_lt_one v) := by
  simp only [back,mul_apply_eq_comp,translated_band,smear_trans]

theorem native (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} {φ : GoT.Test → Field} (hf : Recon.Gives U κ F φ)
    (f : GoT.Test) :
    Realizes U sp (fun E => average U (slice U F E) f) (φ f) := by
  intro E p w
  let J := back U 1 E zero_lt_one
  have b (z : H) : Recon.heat U κ 1 (J z) = band U E z :=
    DFunLike.congr_fun (inverts U sp g zero_lt_one p).first z
  apply ext_inner_left ℂ
  intro v
  rw [move_star (band_star U E),← b, hf f 1 zero_lt_one (J v) (J w) (core U sp E w) (b w).symm,
    average_entry]
  apply integral_congr_ae
  filter_upwards with x
  simp only [entry,slice,mul_apply_eq_comp,undo_left U sp g p,undo_shift]
  rfl

end
end TargetStressTransfer

#print axioms TargetStressTransfer.core
#print axioms TargetStressTransfer.Realizes
#print axioms TargetStressTransfer.undo_left
#print axioms TargetStressTransfer.undo_shift
#print axioms TargetStressTransfer.native

import TargetStressTransfer.Numerical

/-! All estimates are made on the original smooth vectors in the closed low-energy interval, with the same vector in the two slots. -/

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
variable {ι : Type*}
def Diagonal (φ : ι → GoT.Test → Field) (h : GoT.Test) (A e : ℝ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ t, (q : 0 < t) → t ≤ E → ∀ i (x : U.smooth),
    (x : H) ∈ U.low E →
    ‖⟪(φ i (unitAt h (inv_pos.mpr q)) x : H), (x : H)⟫_ℂ‖ ≤
      A * (E^3 * Real.sqrt E * t * Real.sqrt t) * ‖(x : H)‖^2

theorem low_diagonal (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    {h : GoT.Test} {A e : ℝ} (p : 0 ≤ A) (d : Diagonal U φ h A e) :
    LowReading U (fun i => slice U (F i)) h (2*A) e := by
  intro E u s t q l i
  rw [mul_assoc]
  refine numerical_bound _ (by positivity) (fun x => ?_)
  let v := core U sp E x
  have k := d E u s t q l i v (TargetStressDecay.mem U E x)
  have n : ‖(v : H)‖ ≤ ‖x‖ := by
    change ‖band U E x‖ ≤ ‖x‖
    exact ((band U E).le_of_opNorm_le ((windows U).bound E u) x).trans (one_mul _).le
  change ‖⟪average U (slice U (F i) E) (unitAt h (inv_pos.mpr q)) x,x⟫_ℂ‖ ≤ _
  rw [native U sp heat (b i) _ E u, ← move_star (band_star U E)]
  exact k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n 2)
    (by positivity))

theorem diagonal_low (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    {h : GoT.Test} {A e : ℝ} (d : LowReading U (fun i => slice U (F i)) h A e) :
    Diagonal U φ h A e := by
  intro E u s t q l i v x
  let g := unitAt h (inv_pos.mpr q)
  let T := average U (slice U (F i) E) g
  have z : core U sp E v = v := Subtype.ext (fix U x)
  have k : ⟪T v,(v : H)⟫_ℂ = ⟪(φ i g v : H),(v : H)⟫_ℂ := by
    unfold T
    rw [native U sp heat (b i) g E u,z,← move_star (band_star U E),fix U x]
  rw [← k,sq,← mul_assoc]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (T.le_of_opNorm_le (d E u s t q l i) v) (norm_nonneg _))

end
end TargetStressTransfer

#print axioms TargetStressTransfer.Diagonal
#print axioms TargetStressTransfer.low_diagonal
#print axioms TargetStressTransfer.diagonal_low

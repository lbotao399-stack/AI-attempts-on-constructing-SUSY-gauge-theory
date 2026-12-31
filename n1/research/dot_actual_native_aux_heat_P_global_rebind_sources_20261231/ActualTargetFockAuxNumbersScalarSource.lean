import TargetReconstruction.Statements.AuxiliaryTwist

/-! Actual original Fock comparison parameter conversion to the
native doubled-target auxiliary integral. Source candidate only.
The finite polynomial identity proving the Fock/native relation
is the independently reviewed companion note. No trajectory
existence or TwistedCompared proof is inferred from this map. -/
namespace TargetReconstruction.Energy
open Paper
noncomputable section

/-- Original retained-grid Fock fit, before the native volume
scalar conversion. The raw fine gauge beta is the actual
independently fitted auxiliary beta, NOT the physical fit. -/
structure OriginalFockAuxNumbers where
  rawBeta : ℕ → ℕ → ℕ → ℝ → ℝ
  time : ℕ → ℕ → ℕ → ℝ → ℝ
  centeredMass : ℕ → ℕ → ℕ → ℝ → ℝ
  fockScalar : ℕ → ℕ → ℕ → ℝ → ℝ
  time_nonneg : ∀ l i N δ, 0 ≤ time l i N δ
  mass_neg_one_lt : ∀ l i N δ, -1 < centeredMass l i N δ
  mass_lt_one : ∀ l i N δ, centeredMass l i N δ < 1

/-- One positive factor per retained paired fermion mode.
There are 12N^4 spin-color-site components, not 12(2N)^4.
The physical gauge lattice has double side only. -/
def originalFockAuxFactor (n : ℕ+) (m : ℝ) : ℝ :=
  (2 * (1 - m)) ^ (6 * n.val ^ 4)

theorem originalFockAuxFactor_pos (n : ℕ+) {m : ℝ}
    (hm : m < 1) : 0 < originalFockAuxFactor n m := by
  unfold originalFockAuxFactor
  exact pow_pos (mul_pos (by norm_num) (sub_pos.mpr hm)) _

/-- Literal native fields with additive comparison mass and
double heat time. Scalar is the original Fock ledger MINUS
log of the exact finite pair/Jacobian conversion. The same
data is used in A and P. Do not apply again to a ledger
already converted to native units. -/
def OriginalFockAuxNumbers.toNative (P : Schedules) (X : OriginalFockAuxNumbers) : AuxNumbers where
  b := X.rawBeta
  heat := fun l i N δ => 2 * X.time l i N δ
  mass := fun l i N δ => X.centeredMass l i N δ / (1 - X.centeredMass l i N δ)
  scalar := fun l i N δ => X.fockScalar l i N δ -
    Real.log (originalFockAuxFactor (P.n l i N) (X.centeredMass l i N δ))
  heat_nonneg := fun l i N δ => mul_nonneg (by norm_num) (X.time_nonneg l i N δ)

/-- Pure scalar check in native units: if the exact original
finite Fock vacuum is the factor times the actual native
normalized auxiliary partition, this is the same normalized
cutoff number. No equality of physical and auxiliary raw beta. -/
theorem originalFockAuxScalar_eq (n : ℕ+) (m W Z : ℝ) (hm : m < 1) :
    Real.exp (-W) * (originalFockAuxFactor n m * Z) =
      Real.exp (-(W - Real.log (originalFockAuxFactor n m))) * Z := by
  have hp := originalFockAuxFactor_pos n hm
  rw [show -(W - Real.log (originalFockAuxFactor n m)) = -W +
      Real.log (originalFockAuxFactor n m) by ring]
  rw [Real.exp_add, Real.exp_log hp]
  ring

end
end TargetReconstruction.Energy

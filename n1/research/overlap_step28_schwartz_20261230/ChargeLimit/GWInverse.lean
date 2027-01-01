import ChargeLimit.GWCov

/-! Covariance passes through the total matrix inverse and through the four scalar copies of the mass regulator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FlatGauge

open Matrix
open Infrared (z)
open FiniteDet (momentum coeff signal)
open Screening (Sites mesh)
open RealWave (R W G Q energy link corners)
variable {N : ℕ+} {i j a b m n p q : Fin 4} {c : Root}
  {k l x y : Lattice N} {h t : ℝ} {f g : Sites N}
variable {α : Lattice N → ℂ} {U : Mat (Lattice N) (Lattice N)}
variable {A D J : Type} [Fintype A] [Fintype D] [Fintype J]
  [DecidableEq A] [DecidableEq D] [DecidableEq J]
variable {X X₀ Y Y₀ : Mat (Lattice N × A) (Lattice N × D)}
  {T T₀ : Mat (Lattice N × D) (Lattice N × J)}
  {P P₀ : Mat (Lattice N × A) (Lattice N × A)}

lemma Same.inv (hp : Same U P P₀) (hu : Uᴴ * U = 1) : Same U P⁻¹ P₀⁻¹ := by
  have hh := lift_unit A hu
  unfold Same at *
  rw [← hp,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hh,
    Matrix.inv_eq_right_inv hh,Matrix.mul_assoc]

lemma Same.copies {X Y : Mat (Lattice N × Sc) (Lattice N × Sc)}
    (hx : Same U X Y) : Same U (FiniteDet.copies X) (FiniteDet.copies Y) := by
  unfold Same at *
  rw [← hx]
  ext ⟨k,a⟩ ⟨l,b⟩
  rw [entry]
  simp only [FiniteDet.copies,of_apply,entry]
  by_cases e : a = b
  · simp only [press,block,of_apply,if_pos e]
  simp [press,block,e]

end ChargeLimit.VectorLoop.FlatGauge

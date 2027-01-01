import ChargeLimit.GWTwist

/-! Rectangular conjugation through products, adjoints, inverse factors, and determinants. -/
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

def Same (U : Mat (Lattice N) (Lattice N))
    (X X₀ : Mat (Lattice N × A) (Lattice N × D)) :=
  (lift A U)ᴴ * X * lift D U = X₀

lemma Same.add (hx : Same U X X₀) (hy : Same U Y Y₀) : Same U (X+Y) (X₀+Y₀) := by
  rw [Same,Matrix.mul_add,Matrix.add_mul,hx,hy]

lemma Same.scale (hx : Same U X X₀) (a : ℂ) : Same U (a • X) (a • X₀) := by
  rw [Same,Matrix.mul_smul,Matrix.smul_mul,hx]

lemma Same.adj (hx : Same U X X₀) : Same U Xᴴ X₀ᴴ := by
  have hh := congrArg Matrix.conjTranspose hx
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc] at hh
  exact hh

lemma Same.mul (hx : Same U X X₀) (ht : Same U T T₀) (hu : Uᴴ * U = 1) :
    Same U (X*T) (X₀*T₀) := by
  unfold Same at *
  simp only [← hx,← ht,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lift D U),_root_.mul_eq_one_comm.mp (lift_unit D hu),Matrix.one_mul]

lemma same_one (A : Type) [Fintype A] [DecidableEq A] (hu : Uᴴ * U = 1) :
    Same (A:=A) (D:=A) U 1 1 := by rw [Same,mul_one,lift_unit A hu]

lemma Same.det (hp : Same U P P₀) (hu : Uᴴ * U = 1) : P.det = P₀.det := by
  have hh := congrArg Matrix.det (lift_unit A hu)
  rw [det_mul,det_one] at hh
  unfold Same at hp
  rw [← hp,det_mul,det_mul,mul_right_comm,hh,one_mul]

end ChargeLimit.VectorLoop.FlatGauge

import ChargeLimit.GWCharacter

/-! A change of periodic Fourier basis implements arbitrary pointwise unitary phases. -/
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

def F (N : ℕ+) : Mat (Lattice N) (Lattice N) := of fun x k => χ k x
def scale (N : ℕ+) : ℂ := (N.val:ℂ)⁻¹ ^ 4
def B (N : ℕ+) := scale N • (F N)ᴴ

lemma bf (N : ℕ+) : B N * F N = 1 := by
  ext k l
  simp only [B,F,scale,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,conjTranspose_apply,
    of_apply,χ,mul_assoc,← Finset.mul_sum,FiniteDet.signal_orthogonal,Matrix.one_apply]
  have hn : (N.val:ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
  split <;> simp [hn]

lemma fb (N : ℕ+) : F N * B N = 1 := _root_.mul_eq_one_comm.mp (bf N)

def Uop (α : Lattice N → ℂ) := B N * diagonal α * F N

lemma action (α : Lattice N → ℂ) (x k : Lattice N) :
    (∑ l, χ l x * Uop α l k) = α x * χ k x := by
  have he : F N * Uop α = diagonal α * F N := by
    rw [Uop,← Matrix.mul_assoc,← Matrix.mul_assoc,fb,one_mul]
  have h := congrArg (fun M : Mat (Lattice N) (Lattice N) => M x k) he
  change (F N * Uop α) x k = (diagonal α * F N) x k at h
  rw [Matrix.mul_apply,diagonal_mul] at h
  exact h

lemma dagger (α : Lattice N → ℂ) : (Uop α)ᴴ = Uop (fun x => star (α x)) := by
  have he : star (scale N) = scale N := by simp [scale]
  simp only [Uop,B,conjTranspose_mul,conjTranspose_smul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,he,smul_mul_assoc,Matrix.mul_assoc]
  rfl

lemma unit (ha : ∀ x, star (α x) * α x = 1) : (Uop α)ᴴ * Uop α = 1 := by
  rw [dagger,Uop,Uop,Matrix.mul_assoc,← Matrix.mul_assoc (F N),
    ← Matrix.mul_assoc (F N),fb,one_mul,Matrix.mul_assoc,← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  simp only [ha,diagonal_one,one_mul,bf]

end ChargeLimit.VectorLoop.FlatGauge

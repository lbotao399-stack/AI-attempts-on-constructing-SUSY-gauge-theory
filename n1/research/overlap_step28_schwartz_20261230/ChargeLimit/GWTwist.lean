import ChargeLimit.GWFourier

/-! Tensor the scalar unitary with an arbitrary finite component index and compute the resulting componentwise contraction. -/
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

def lift (A : Type) [DecidableEq A] (U : Mat (Lattice N) (Lattice N)) :
    Mat (Lattice N × A) (Lattice N × A) :=
  of fun a b => if a.2 = b.2 then U a.1 b.1 else 0

lemma lift_unit (A : Type) [DecidableEq A] [Fintype A] (he : Uᴴ * U = 1) :
    (lift A U)ᴴ * lift A U = 1 := by
  ext ⟨k,a⟩ ⟨l,b⟩
  have hh := congrArg (fun M : Mat (Lattice N) (Lattice N) => M k l) he
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply] at hh
  by_cases h : a = b
  · subst b
    simpa [lift,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply] using! hh
  simp [lift,Matrix.mul_apply,Fintype.sum_prod_type,h,Ne.symm h]

def press (U : Mat (Lattice N) (Lattice N)) (X : Mat (Lattice N) (Lattice N))
    (k l : Lattice N) := ∑ p, ∑ q, star (U p k) * X p q * U q l

def block (X : Mat (Lattice N × A) (Lattice N × D)) (a : A) (b : D) :
    Mat (Lattice N) (Lattice N) := of fun k l => X (k,a) (l,b)

lemma entry (U : Mat (Lattice N) (Lattice N)) (X : Mat (Lattice N × A) (Lattice N × D))
    (k l : Lattice N) (a : A) (b : D) :
    ((lift A U)ᴴ * X * lift D U) (k,a) (l,b) = press U (block X a b) k l := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,lift,press,block,apply_ite (starRingEnd ℂ),ite_mul,Finset.mul_sum,mul_assoc]

end ChargeLimit.VectorLoop.FlatGauge

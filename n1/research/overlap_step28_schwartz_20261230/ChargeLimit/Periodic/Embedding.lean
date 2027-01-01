import ChargeLimit.Periodic.Inverse
import ChargeLimit.GWCancellation

/-! Norm-one coordinate embeddings for momentum operators with a fixed finite number of components. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FlatGauge (block)
open FiniteDet (copies slot)
variable {N : ℕ+} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Mat (Lattice N × I) (Lattice N × J)} {K : ℝ}

def embed (N : ℕ+) (i : I) : Mat (Lattice N × I) (Lattice N) :=
  of fun p k => if p.1 = k ∧ p.2 = i then 1 else 0

omit [Fintype I] in
lemma embed_mul (i : I) (U : Mat (Lattice N) (Lattice N)) (k l : Lattice N) (a : I) :
    (embed N i * U) (k,a) l = if a = i then U k l else 0 := by
  by_cases e : a = i <;> simp [Matrix.mul_apply,embed,e]

omit [Fintype I] [Fintype J] in
lemma two (i : I) (j : J) (U : Mat (Lattice N) (Lattice N)) (k l : Lattice N) (a : I) (b : J) :
    (embed N i * U * (embed N j)ᴴ) (k,a) (l,b) =
      if a = i ∧ b = j then U k l else 0 := by
  rw [Matrix.mul_apply]
  by_cases e : b = j
  · simp only [embed_mul,conjTranspose_apply]
    simp [embed,e,apply_ite (starRingEnd ℂ),mul_ite]
  simp [conjTranspose_apply,embed,e]

lemma embed_iso (N : ℕ+) (i : I) : (embed N i)ᴴ * embed N i = 1 := by
  ext k l
  simp [Matrix.mul_apply,Fintype.sum_prod_type,embed,ite_and,mul_ite,one_apply,
    apply_ite (starRingEnd ℂ),eq_comm]

lemma embed_norm (N : ℕ+) (i : I) : ‖embed N i‖ = 1 := by
  have he := l2_opNorm_conjTranspose_mul_self (embed N i)
  rw [embed_iso,norm_one] at he
  nlinarith [norm_nonneg (embed N i)]

end ChargeLimit.VectorLoop.WindowBound

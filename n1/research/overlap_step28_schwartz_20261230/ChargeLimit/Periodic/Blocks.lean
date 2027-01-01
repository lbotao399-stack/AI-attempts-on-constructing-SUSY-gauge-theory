import ChargeLimit.Periodic.Embedding

/-! Compress and reassemble a fixed number of polarizations without losses in the number of lattice sites. -/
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

lemma from_blocks (X : Mat (Lattice N × I) (Lattice N × J)) :
    X = ∑ i, ∑ j, embed N i * block X i j * (embed N j)ᴴ := by
  ext ⟨k,a⟩ ⟨l,b⟩
  simp [Matrix.sum_apply,two,block,ite_and]

lemma blocks_bound (h : ∀ i j, ‖block X i j‖ ≤ K) :
    ‖X‖ ≤ (Fintype.card I:ℝ) * (Fintype.card J * K) := by
  have ha (i : I) (j : J) : ‖embed N i * block X i j * (embed N j)ᴴ‖ ≤ K := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose,embed_norm,mul_one]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [embed_norm,one_mul]
    exact h i j
  rw [from_blocks X]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : I) : ‖∑ j, embed N i * block X i j * (embed N j)ᴴ‖ ≤ Fintype.card J * K := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (s:=Finset.univ) fun j _ => ha i j)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb i)

lemma compress (X : Mat (Lattice N × I) (Lattice N × J)) (i : I) (j : J) :
    block X i j = (embed N i)ᴴ * X * embed N j := by
  ext k l
  simp [Matrix.mul_apply,Fintype.sum_prod_type,block,embed,ite_and,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ)]

lemma compressed (X : Mat (Lattice N × I) (Lattice N × J)) (i : I) (j : J) :
    ‖block X i j‖ ≤ ‖X‖ := by
  rw [compress]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [embed_norm,mul_one]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose,embed_norm,one_mul]

end ChargeLimit.VectorLoop.WindowBound

import Guarded.Measured

/-! A simultaneous event uses every distinct physical block once and every vector coordinate within the block. The maps into the original Gaussian array are embeddings. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open GroupedPaths MeasureTheory Matrix
open scoped ENNReal
variable {J χ ι : Type} [Fintype χ]
    (coord : J × χ ↪ ι) (old U : Finset J)

def embed : (↥old × χ) ↪ ι where
  toFun t := coord (t.1.val,t.2)
  inj' _ _ eq :=
    Prod.ext (Subtype.ext (congrArg Prod.fst (coord.injective eq)))
      (congrArg (@Prod.snd J χ) (coord.injective eq))

variable (R : ℝ) (z : ι → ℝ)

def large (j : J) := R^2 ≤ ∑ i : χ, (z (coord (j,i)))^2

def domain (chart : Set (ι → ℝ)) :=
  {z ∈ chart | ∀ j ∈ U, large coord R z j}

variable [DecidableEq J]

theorem intersection (ev : ∀ j : old, R^2 ≤ ∑ i : χ, (z (embed coord old (j,i)))^2)
    (added : ∀ j ∈ U, large coord R z j) (j : ↥(old ∪ U)) :
    R^2 ≤ ∑ i : χ, (z (embed coord (old ∪ U) (j,i)))^2 := by
  rcases Finset.mem_union.mp j.property with h|h
  · exact ev ⟨j.val,h⟩
  · exact added _ h

variable {γ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] {chart : Set (ι → ℝ)}
    {β : ℂ} {K D a S : ℝ} {k : ℕ}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}

theorem narrow (data : GaussianData Q C β K D a R S k (embed coord old) d x ratio score chart) :
    GaussianData Q C β K D a R S k (embed coord (old ∪ U)) d x ratio score
      (domain coord U R chart) where
  positive := data.positive
  realPart := data.realPart
  pos := data.pos
  inverse := data.inverse
  cap := data.cap
  tail := data.tail
  tilt := data.tilt
  nn := data.nn
  price := data.price
  rows := data.rows
  small := data.small
  coeff := data.coeff
  event z hz := intersection coord old U R z (data.event z hz.1) hz.2
  ratioBound j z hz := data.ratioBound j z hz.1
  scoreBound z hz := data.scoreBound z hz.1

end
end XuGap.Guarded
#print axioms XuGap.Guarded.embed
#print axioms XuGap.Guarded.large
#print axioms XuGap.Guarded.domain
#print axioms XuGap.Guarded.intersection
#print axioms XuGap.Guarded.narrow

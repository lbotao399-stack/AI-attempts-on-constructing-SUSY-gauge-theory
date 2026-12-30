import CteData
import CteWordClaim
import OsConeClaim

/-!
# From ordered kernels to the common reflection space and its smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

def Construction {L : Type} (R : Alphabet L) (h : List L → ℂ) {M : Motion R}
    (S : Space (Word R)) :
    letI := S.normed
    letI := S.inner
    ∀ P U, Represents M S P U → Prop :=
  letI := S.normed
  letI := S.inner
  letI := S.complete
  fun P U r => ∀ a : Cover U, ∃ Ω : (representation r.1 a).smooth,
    (Ω : S.H) = vector S (empty R) ∧ (representation r.1 a).SpectrumIn forwardCone ∧
    ∀ d : Data (representation r.1 a),
      Consequences (theory Ω d) R h (fun t => P t.toNNReal) (vector S)

def BuildClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D → Stable R →
    ∀ M : Motion R, Regular M D.four →
    ∃ S, Realizes (OsReflection.kernel R D.four) S ∧ Vacuum R S ∧ Cyclic M S ∧
      ∃ P U, ∃ r : Represents M S P U,
        (∀ Q V, Represents M S Q V → P = Q ∧ U = V) ∧
        (∀ c : ℝ, 0 < c →
          letI := S.normed
          letI := S.inner
          Dense ((coneSpace S c) : Set S.H)) ∧ Construction R D.four S P U r

#print axioms CommonTime.Construction
#print axioms CommonTime.BuildClaim
end CommonTime

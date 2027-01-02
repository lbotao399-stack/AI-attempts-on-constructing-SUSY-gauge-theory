import TargetThinRank.OneMore
import TargetThinNull.Responses

/-! A further observation may be a tame exterior polynomial, with no separation among its own labels. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {r : ℕ+} {c : SU2 → ℝ} {β₀ : ℝ}
    {A : E →ₗ[ℂ] Observable r} {O : Observable r}

def datum (β₀ : ℝ) (c : SU2 → ℝ) (A : Observable r) : ℂ :=
  latticeIntegral β₀ c A / vacuum r β₀ c

def pair (β₀ : ℝ) (c : SU2 → ℝ) (A O : Observable r) : ℂ :=
  datum β₀ c (A * O) - datum β₀ c A * datum β₀ c O

def extraLinear (hc : IsCutoff c) (β₀ : ℝ) (a : ∀ x, Tame (A x)) (o : Tame O) :
    E →ₗ[ℂ] ℂ where
  toFun x := pair β₀ c (A x) O
  map_add' x y := by
    have ax : Tame (A x * O) := (a x).mul o
    have ay : Tame (A y * O) := (a y).mul o
    simp only [pair,datum,map_add,add_mul,TargetThinNull.add hc β₀ (a x) (a y),
      TargetThinNull.add hc β₀ ax ay]
    ring
  map_smul' z x := by
    simp only [pair,datum,map_smul,smul_mul_assoc,scale_raw, RingHom.id_apply,smul_eq_mul]
    ring

def extra [FiniteDimensional ℂ E] (hc : IsCutoff c) (β₀ : ℝ)
    (a : ∀ x, Tame (A x)) (o : Tame O) : E →L[ℂ] ℂ :=
  (extraLinear hc β₀ a o).toContinuousLinearMap

end
end TargetThinRank

#print axioms TargetThinRank.datum
#print axioms TargetThinRank.pair
#print axioms TargetThinRank.extraLinear
#print axioms TargetThinRank.extra

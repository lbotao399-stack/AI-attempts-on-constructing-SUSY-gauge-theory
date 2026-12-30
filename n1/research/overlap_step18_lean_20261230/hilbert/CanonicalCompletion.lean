import HilbertCore
import VacuumNormalization
import SourceGram

/-!
# Canonical SYM source -> OS Gram completion

The kernel here is NOT a separately supplied arbitrary positive kernel: it is
`halfGram` of the actual continuous joint-test hierarchy, external Schwartz
tensor product, and explicit physical label-reflection supplier. Positivity is
an explicit Step18 input. All coordinates and collisions within a half remain.
-/
set_option autoImplicit false
noncomputable section
namespace Step19Prep.Canonical
open Step18.Canonical
open Filter
open scoped Topology InnerProductSpace BigOperators

variable (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ)

/-- The separated OS Hilbert completion of the same canonical reflected source. -/
def completion (hpos : YM.Analysis.NNKernel (halfGram S P R axis u)) :
    YM.Kernel.Gram (halfGram S P R axis u) := Step19Prep.reconstructed hpos

variable (hpos : YM.Analysis.NNKernel (halfGram S P R axis u))
include hpos

def vacuum : (completion S P R axis u hpos).H :=
  Completion.vacuum (completion S P R axis u hpos) (emptyHalfWord axis u)

def domain : Submodule ℂ (completion S P R axis u hpos).H :=
  Completion.domain (completion S P R axis u hpos)

theorem vacuum_norm (hunit : S 0 Fin.elim0 emptyTest = 1) :
    ‖vacuum S P R axis u hpos‖ = 1 := by
  exact Completion.vacuum_norm (completion S P R axis u hpos)
    (emptyHalfWord axis u) (halfGram_vacuum S P R axis u hunit)

theorem vacuum_nonzero (hunit : S 0 Fin.elim0 emptyTest = 1) :
    vacuum S P R axis u hpos ≠ 0 := by
  exact Completion.vacuum_ne_zero (completion S P R axis u hpos)
    (emptyHalfWord axis u) (halfGram_vacuum S P R axis u hunit)

theorem domain_dense : Dense (domain S P R axis u hpos : Set (completion S P R axis u hpos).H) :=
  Completion.domain_dense (completion S P R axis u hpos)

theorem vacuum_mem_domain : vacuum S P R axis u hpos ∈ domain S P R axis u hpos :=
  Completion.vacuum_mem_domain (completion S P R axis u hpos) (emptyHalfWord axis u)

/-- Every original physical joint-test word is in this dense domain. -/
theorem word_mem_domain (w : HalfWord axis u) :
    (completion S P R axis u hpos).plant w ∈ domain S P R axis u hpos :=
  Completion.word_mem_domain (completion S P R axis u hpos) w

/-- Unfolded identity keeps the source labels, reversal, conjugation, reflection,
normalization and actual joint Schwartz profile inspectable at the consumer. -/
theorem inner_words (w v : HalfWord axis u) :
    inner ℂ ((completion S P R axis u hpos).plant w)
      ((completion S P R axis u hpos).plant v) =
      ∑ m : Fin w.val.length → Paper.Field,
        reflectionCoeff R axis w.val m *
          S (w.val.length + v.val.length) (Fin.append m v.val.labels)
            (P.tensor (reflectedTest axis u w.val.test) v.val.test) := by
  exact (completion S P R axis u hpos).measure w v

/-- Exact Gram identity for every finite list of actual joint-test words, without
pairwise-disjointness, time ordering or a distinct-coordinate hypothesis. -/
theorem finite_word_inner {m n : ℕ} (w : Fin m → HalfWord axis u)
    (v : Fin n → HalfWord axis u) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    inner ℂ (∑ i, a i • (completion S P R axis u hpos).plant (w i))
      (∑ j, b j • (completion S P R axis u hpos).plant (v j)) =
      ∑ i, ∑ j, star (a i) * sourceGram S P R axis u (w i).val (v j).val * b j := by
  exact Completion.finite_list_inner (completion S P R axis u hpos) w v a b

/-- The radical is exactly the zero set of the original canonical quadratic
form; this is not a weaker separated-point form. -/
theorem null_iff (f : HalfWord axis u →₀ ℂ) :
    f ∈ Completion.nullSpace (completion S P R axis u hpos) ↔
      pairing (halfGram S P R axis u) f f = 0 :=
  Completion.null_iff_pairing_zero (completion S P R axis u hpos) f

theorem null_cancels (f g : HalfWord axis u →₀ ℂ)
    (hf : pairing (halfGram S P R axis u) f f = 0) :
    pairing (halfGram S P R axis u) f g = 0 ∧
      pairing (halfGram S P R axis u) g f = 0 :=
  ⟨Completion.null_pairing_left (completion S P R axis u hpos) hf g,
    Completion.null_pairing_right (completion S P R axis u hpos) hf g⟩

/-- The actual canonical quotient is injected densely into this Hilbert space. -/
theorem quotient_dense : DenseRange
    (Completion.quotientEmbedding (completion S P R axis u hpos)) :=
  Completion.quotientEmbedding_dense (completion S P R axis u hpos)

/-- Vacuum normalization is inherited from the actual Target denominators and
zero-point cutoff limit, rather than requested as a separate Gram axiom. -/
theorem vacuum_norm_from_target_limit
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : Paper.SU2 → ℝ)
    (Z : ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hden : ∀ n, Paper.latticeIntegral (N := N n) (β n) c (fun _ => 1) ≠ 0)
    (hlim : Tendsto (fun n => Paper.latticeCorrelation (N := N n)
      (a n) (β n) c (Z n) Fin.elim0 emptyTest) atTop
        (𝓝 (S 0 Fin.elim0 emptyTest))) :
    ‖vacuum S P R axis u hpos‖ = 1 := by
  apply vacuum_norm
  exact canonical_unit_of_target_limit N a β c Z _ hden hlim

#print axioms completion
#print axioms vacuum_norm
#print axioms inner_words
#print axioms finite_word_inner
#print axioms null_cancels
#print axioms quotient_dense
#print axioms vacuum_norm_from_target_limit
end Step19Prep.Canonical

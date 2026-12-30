import SpcTests
import SpcDense

/-! The mixed-vacuum consequence needs only the norm-totality component of the seed. -/
noncomputable section
open GoT GoT.Theory MixedVacuum SectorValue
namespace SectorSeparable

theorem words : WordsClaim := words_of_tests tests

theorem total : TotalClaim := total_of_words words

theorem hilbert : HilbertClaim := by
  intro T seed
  exact total seed.total

#print axioms SectorSeparable.words
#print axioms SectorSeparable.total
#print axioms SectorSeparable.hilbert
end SectorSeparable

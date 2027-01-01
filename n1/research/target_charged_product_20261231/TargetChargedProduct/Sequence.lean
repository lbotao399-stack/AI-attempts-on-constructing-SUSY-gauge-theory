import TargetChargedProduct.Units
import TargetChargedProduct.Terminal

/-! Restrict the terminal reading to any cofinal sequence of interior levels. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def chosen (s : Scales) {q : ℕ → ℕ} (t : Tendsto q atTop atTop) : Scales where
  r := s.r ∘ q
  pos n := s.pos (q n)
  zero := s.zero.comp t

end
end TargetReconstruction.ShortTest.Charged

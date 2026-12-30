import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Only the two exact declarations used by the torus geometry module
from ActualNativeHaarWeights. Not the original Fourier/Haar theorem. -/
namespace XuGap.ActualNativeHaarWeights
noncomputable section
open scoped BigOperators
abbrev Index:=Fin 4→ℤ
def indexLength (n:Index):ℝ:=∑ i:Fin 4,|(n i:ℝ)|
end
end XuGap.ActualNativeHaarWeights

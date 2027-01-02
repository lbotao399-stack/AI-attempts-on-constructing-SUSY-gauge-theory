import SelectedSector.WaitingTimes
import SelectedSector.NestedLimits

/-! Only scalar Euclidean observations enter. At a fixed pair of
orders the entire expansion is finite, so ordered limits are
linear even if the total coefficient variation diverges later. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
variable {ι : Type}

theorem readChain.limit (n j : ℕ) (l : List (Insert ι))
    {f : D → K → List (Node ι) → ℂ} {z : List (Node ι) → ℂ}
    (u : ∀ w, OrderedLimit p c (fun d t => f d t w) (z w)) :
    OrderedLimit p c (fun d t => readChain n j l (f d t)) (readChain n j l z) := by
  induction l generalizing f z with
  | nil => exact u []
  | cons a l ih =>
    simp only [readChain,waits]
    refine OrderedLimit.sum _ _ _ fun x _ => OrderedLimit.scale ?_ _
    refine OrderedLimit.sum _ _ _ fun k _ => OrderedLimit.scale ?_ _
    refine OrderedLimit.sum _ _ _ fun r _ => OrderedLimit.scale ?_ _
    let b : Node ι := ⟨a.i,x.2,k,r⟩
    exact ih (f:=fun d t w => f d t (b::w)) (z:=fun w => z (b::w)) (fun w => u (b::w))

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
variable (M : ι → OriginalU06HeatFamily851 S)

theorem readChain.inner (h n j : ℕ) (l : List (Insert ι)) (v u : H) :
    readChain n j l (fun w => ⟪v,walk M h u w⟫_ℂ) =
      ⟪v,laplaceChain M h n j u l⟫_ℂ :=
  readChain.value M h n j u l (innerSL ℂ v).toLinearMap

#print axioms XuGap.SelectedSector.readChain.limit
#print axioms XuGap.SelectedSector.readChain.inner
end XuGap.SelectedSector

import PairedWords.CommonInsertion
import LatticeDag.OneMap

/-! Read the constant coefficient scalar of the averaged construction in the same field coordinates. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {w w' : Word}
open scoped ComplexOrder
variable {k : ℕ} {W : Fin k → Word} {β u : ℝ}
open LatticeDag.Symmetry LatticeDag.OneMap

abbrev Constants := ℕ → ℕ → Label → List (Fin 4) →₀ ℂ

def averagedNumber (tr : Trajectory) (i N : ℕ) (z : List (Fin 4) →₀ ℂ) (f : Test) : ℂ :=
  ∑ x, (tr.a N ^ 4 : ℂ) * z.sum fun γ c => profile γ f (tr.pos i N x) * c

theorem exact_coefficients (h : Covariant D.R)
    (ht : ∀ μ V, D.θ μ V = lrefl (μ-1) V) : Coefficients D i μ := by
  intro N V _ γ
  rw [ht]
  have he := congrArg (fun f => (f i N : List (Fin 4) →₀ Raw) γ) (h.refl (μ-1) V)
  exact he

theorem number_continuous (tr : Trajectory) (i N : ℕ) (z : List (Fin 4) →₀ ℂ) :
    Continuous (averagedNumber tr i N z) := by
  unfold averagedNumber Finsupp.sum
  exact continuous_finset_sum _ fun x _ => continuous_const.mul
    (continuous_finset_sum _ fun γ _ => (eval_cont _ _).mul continuous_const)

theorem scalar_continuous {z : Constants}
    (hz : ∀ i N V f, D.z i N V f = averagedNumber (massless tr) i N (z i N V) f) :
    ScalarContinuous D i D.G := by
  intro N V _
  rw [show D.z i N V = _ from funext (hz i N V)]
  exact number_continuous _ _ _ _

#print axioms PairedWords.Constants
#print axioms PairedWords.averagedNumber
#print axioms PairedWords.exact_coefficients
#print axioms PairedWords.number_continuous
#print axioms PairedWords.scalar_continuous

end PairedWords
end

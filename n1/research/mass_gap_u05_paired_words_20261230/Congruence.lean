import PairedWords.Offsets

/-! One enlarged positive family suffices for all subtractions in the whole matrix. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable (W : Fin k → Word)

abbrev CutIndex := Σ j, Fin (cuts (W j)).count

def partialWord (s : CutIndex W) := (cuts (W s.1)).keep s.2

def coefficients (z : Mark → ℂ) (c : Fin k → ℂ) (s : CutIndex W) :=
  c s.1 * weight z ((cuts (W s.1)).omitList s.2)

theorem partial_inside (hw : ∀ j, Strict tr i μ δ A (W j)) (s : CutIndex W) :
    Strict tr i μ δ A (partialWord W s) :=
  strict_sub (hw s.1) ((cuts _).kept s.2)

theorem combine (z : Mark → ℂ) (M : Word → Word → ℂ) (c : Fin k → ℂ) :
    quadratic c (fun x y => projected M z (W x) (W y)) =
      quadratic (coefficients W z c) (fun x y => M (partialWord W x) (partialWord W y)) := by
  simp only [quadratic,projected,Finset.mul_sum,CutIndex,Fintype.sum_sigma,
    coefficients,partialWord,Complex.star_def,map_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun v _ => ?_
  ring

theorem Along.centered_gram (b : Along D i μ δ 𝒰) (L : Mark → ℂ) (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    Gram (fun x y => projected (value D i μ 𝒰) L (W x) (W y)) := by
  intro c
  rw [combine]
  exact (b.gram _ (partial_inside W hw)) _

#print axioms PairedWords.CutIndex
#print axioms PairedWords.partialWord
#print axioms PairedWords.coefficients
#print axioms PairedWords.partial_inside
#print axioms PairedWords.combine
#print axioms PairedWords.Along.centered_gram

end PairedWords
end

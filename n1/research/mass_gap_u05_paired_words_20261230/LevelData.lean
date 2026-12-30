import PairedWords.GaugePath
import PairedWords.Bochner
import PairedWords.Exhaustion
import PairedWords.Recorded

/-! The retained identities with a common insertion, two whole-ket expansions and local changes. The finite-history weights are explicit. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
variable {M ε : ℝ} {t N : ℕ} {u : ℕ → ℕ → ℝ}
open XuGap.ActualFiniteSU2OverlapU01
variable {Ω : Type}
variable [MeasurableSpace Ω] {ν : Measure Ω}
variable [∀ s, CompleteSpace (E s)] {I : Type} {A B : Matrix I I ℂ}

structure LevelData (A B : Matrix I I ℂ) (u : ℕ → ℕ → ℝ) (t N : ℕ) (M : ℝ) (Ω : Type)
    (E : ℕ → Type) [MeasurableSpace Ω] [∀ s, NormedAddCommGroup (E s)]
    [∀ s, NormedSpace ℂ (E s)] [∀ s, CompleteSpace (E s)] where
  ν : Measure Ω
  path : GaugePath Ω
  β : ℕ → ℝ
  γ : ℕ → ℝ
  p : Density ν (path.law β t)
  q : Density ν (path.law γ t)
  price : ℕ → ℝ
  pos : ∀ s < t, 0 ≤ price s
  total : ∑ s ∈ Finset.range t, price s ≤ M
  links : ∀ s < t, path.loss β γ s ≤ price s * u (s+1) N
  F : Ω → E t
  G : Ω → E t
  mf : AEStronglyMeasurable F ν
  mg : AEStronglyMeasurable G ν
  gas : ∀ᵐ w ∂ν, Exhausted M (u t N) (F w) (G w)
  T : Ω → Substitutions E
  S : Ω → Substitutions E
  mt : ∀ s < t, AEStronglyMeasurable (fun w => T w s) ν
  ms : ∀ s < t, AEStronglyMeasurable (fun w => S w s) ν
  columns : ∀ᵐ w ∂ν, ∀ s < t, Within 1 (price s * u (s+1) N) (T w s) (S w s)
  V : Ω → E 0 →L[ℂ] ℂ
  bra : ∀ᵐ w ∂ν, ‖V w‖ ≤ 1
  mv : AEStronglyMeasurable V ν
  insertion : I → I → Ω → Column (E t)
  marked : ∀ x y, ∀ᵐ w ∂ν, ‖insertion x y w‖ ≤ M
  mi : ∀ x y, AEStronglyMeasurable (insertion x y) ν
  original : ∀ x y, A x y = reading ν (path.law β t) F
    (fun w => atRetained (T w) (V w) (insertion x y w))
  paired : ∀ x y, B x y = reading ν (path.law γ t) G
    (fun w => atRetained (S w) (V w) (insertion x y w))

#print axioms PairedWords.LevelData

end PairedWords
end

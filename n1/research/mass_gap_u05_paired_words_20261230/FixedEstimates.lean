import PairedWords.StartPair
import PairedWords.Realized
import PairedWords.Retained

/-! The local hypotheses on one physical list. Use separate reference spaces at the two resolutions, with the same retained entries. -/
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
open TwistedVacuum
variable {W : Fin k → Word} {M ε c : ℝ} {t N : ℕ}
variable {B : ℝ} {d : ℕ} {e : ℕ → ℕ → ℝ}

def Starts {I : Type} (A T : Matrix I I ℂ) (Z : ℂ) (d : ℕ) (B ε : ℝ) : Prop :=
  ∃ (J S X Ω : Type) (_ : Fintype J) (_ : NormedAddCommGroup X)
    (_ : NormedSpace ℂ X) (_ : MeasurableSpace Ω),
    Nonempty (StartPair A T Z d B ε J S X Ω)

def Levels {I : Type} (A T : Matrix I I ℂ) (u : ℕ → ℕ → ℝ) (t N : ℕ) (M : ℝ) : Prop :=
  ∃ (Ω : Type) (E : ℕ → Type) (_ : MeasurableSpace Ω)
    (_ : ∀ j, NormedAddCommGroup (E j)) (_ : ∀ j, NormedSpace ℂ (E j)) (_ : ∀ j, CompleteSpace (E j)),
    Nonempty (LevelData A T u t N M Ω E)

structure FixedEstimates (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (t d : ℕ) (B M ε : ℝ) (e : ℕ → ℕ → ℝ) where
  kept : Matrix (Fin k) (Fin k) ℂ
  P : Plane tr i N μ k
  c : ℝ
  positive : 0 < c
  vacuum : 1 ≤ M * (c * ‖denominatorA tr i N‖)
  low : Starts (rawMatrix D i N μ W) kept (denominatorA tr i N) d B ε
  high : Levels (compensate c kept) (compensate c P.raw) e t N M

theorem FixedEstimates.transfer (h : FixedEstimates D i N μ W t d B M ε e)
    (hb : 1 ≤ B) (hm : 1 ≤ M) (hf : Feedback e) (ht : t ≤ N) (he : 0 ≤ ε) :
    Nonempty (Retained D i N μ W t (M^2) (startBound B d * ε)) := by
  obtain ⟨J,S,X,Ω,_,_,_,_,⟨p⟩⟩ := h.low
  obtain ⟨H,E,_,_,_,_,⟨q⟩⟩ := h.high
  refine ⟨⟨h.kept,h.P,h.c,h.positive,?_,p.bound hb he (denominatorA_nz tr i N),q.recorded hf ht hm⟩⟩
  exact h.vacuum.trans (mul_le_mul_of_nonneg_right (by nlinarith)
    (mul_nonneg h.positive.le (norm_nonneg _)))

#print axioms PairedWords.Starts
#print axioms PairedWords.Levels
#print axioms PairedWords.FixedEstimates
#print axioms PairedWords.FixedEstimates.transfer

end PairedWords
end

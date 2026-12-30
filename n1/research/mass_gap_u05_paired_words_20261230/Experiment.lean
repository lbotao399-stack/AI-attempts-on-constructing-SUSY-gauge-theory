import PairedWords.Unit
import PairedWords.Semidefinite

/-! One microscopic experiment supplies all pairs in a finite matrix. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
open scoped ComplexOrder
variable [NeZero n] {I : Type} [Fintype I]

structure Experiment (n : ℕ) [NeZero n] (a : Fin 4) (I : Type) where
  β : ℝ
  u : ℝ
  m : ℝ
  gauge_ok : 0 ≤ β
  heat_ok : 0 ≤ u
  full : Bool
  terms : I → Type
  [finite : ∀ i, Fintype (terms i)]
  read : ∀ i, Observable n a (terms i)
  legal : ∀ i, Supported full (read i)

variable (E : Experiment n a I)

def Experiment.numerator : Matrix I I ℂ :=
  letI := E.finite
  fun i j => majorana E.full (E.read i) (E.read j) E.β E.u E.m

def Experiment.vacuum := integralA n E.β E.u E.m

def Experiment.normalized : Matrix I I ℂ := fun i j => E.numerator i j / E.vacuum

theorem Experiment.positive (hn : EvenBox n) : Gram E.numerator := by
  letI := E.finite
  have e : (E.numerator : I → I → ℂ) = entries (fun i => embed E.full (E.read i))
      E.β E.u E.m := by
    funext i j
    exact majorana_eq _ _ _ _ _ _
  rw [e]
  intro c
  exact gram_form (P := fun i => embed E.full (E.read i)) (fun i => admits (E.legal i))
    hn E.gauge_ok E.heat_ok E.m c

theorem Experiment.psd (hn : EvenBox n) : E.numerator.PosSemidef :=
  (gram_iff _).mp (E.positive hn)

omit [Fintype I] in
theorem Experiment.vac_real (hn : EvenBox n) :
    ∃ t : ℝ, 0 ≤ t ∧ E.vacuum = (t : ℂ) :=
  vac_nonnegative hn E.gauge_ok E.heat_ok E.m

theorem Experiment.normalized_gram (hn : EvenBox n) (h : E.vacuum ≠ 0) :
    Gram E.normalized := by
  obtain ⟨t,ht,e⟩ := E.vac_real hn
  have hp : 0 < t := ht.lt_of_ne (by intro he; rw [← he,Complex.ofReal_zero] at e; exact h e)
  unfold normalized
  rw [e]
  exact (E.positive hn).divide hp

#print axioms PairedWords.Experiment
#print axioms PairedWords.Experiment.numerator
#print axioms PairedWords.Experiment.vacuum
#print axioms PairedWords.Experiment.normalized
#print axioms PairedWords.Experiment.positive
#print axioms PairedWords.Experiment.psd
#print axioms PairedWords.Experiment.vac_real
#print axioms PairedWords.Experiment.normalized_gram

end PairedWords
end

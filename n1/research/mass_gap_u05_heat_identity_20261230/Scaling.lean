import ThermalWords.Additive

/-! Linearity and invariance under additive constants of the marked response. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}
variable {M K : Config n → ℝ} {ι : Type}

theorem moment_scale (β : ℝ) (L M : Config n → ℝ) (f : Config n → ℂ) (c t : ℝ) :
    moment β L (logInsertion (fun U => c * M U) f) t =
      (c:ℂ) * moment β L (logInsertion M f) t := by
  rw [moment,moment,linkRead,linkRead,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by dsimp only [logInsertion]; rw [Complex.ofReal_mul]; ring

theorem connected_scale (β : ℝ) (L M : Config n → ℝ) (f g : Config n → ℂ) (c : ℝ) :
    connected β L f g (fun U => c * M U) = (c:ℂ) * connected β L f g M := by
  have a (t : ℝ) : marked β L f g (fun U => c * M U) t = (c:ℂ) * marked β L f g M t := by
    simp only [marked,ratio,moment_scale]
    ring
  simp only [connected,a,intervalIntegral.integral_const_mul]

theorem connected_add (l : Continuous L) (h : Continuous f) (q : Continuous g)
    (ne : ∀ t, moment β L g t ≠ 0) (p : Continuous M) (v : Continuous K) :
    connected β L f g (fun U => M U + K U) =
      connected β L f g M + connected β L f g K := by
  let A (i : Fin 2) := ![M,K] i
  have w (i : Fin 2) : Continuous (A i) := by
    fin_cases i
    · exact p
    · exact v
  simpa only [Fin.sum_univ_two,A,Matrix.cons_val_zero,Matrix.cons_val_one] using
    connected_sum l h q ne Finset.univ (M':=A) (fun i _ => w i)

theorem connected_shift (l : Continuous L) (h : Continuous f) (q : Continuous g)
    (ne : ∀ t, moment β L g t ≠ 0) (p : Continuous M) (c : ℝ) :
    connected β L f g (fun U => M U + c) = connected β L f g M := by
  rw [connected_add l h q ne p continuous_const,connected_const _ _ _ _ ne,add_zero]

#print axioms ThermalWords.moment_scale
#print axioms ThermalWords.connected_scale
#print axioms ThermalWords.connected_add
#print axioms ThermalWords.connected_shift

end ThermalWords
end

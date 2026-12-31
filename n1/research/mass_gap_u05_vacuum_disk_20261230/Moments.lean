import SeaDisk.PairCost
import BoundaryWords.BareEquivalent

/-! Two massless criteria. The weaker form asks only for a one-sided bound on the real part of a normalized Taylor coefficient. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}
variable {S : Config n → Op n} {L : ℝ}
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N l c j : ℕ} {M F : ℕ → ℝ}
open LatticeDag.Ordered
variable {w : List (Slot n)} {h : ℕ} {T : Obs n}

def MomentBound (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, ∀ j : ℕ, ‖amplitude (tr.size i N) (tr.β i N) j‖ ≤
    (scale tr N^b)^j

def Upper (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, ∀ j : ℕ, j ≤ pairCount (tr.size i N) →
    (amplitude (tr.size i N) (tr.β i N) j).re ≤ (j.factorial:ℝ) * (scale tr N^b)^j

theorem cardinal_growth (tr : Trajectory) (i : ℕ) :
    Grows tr (fun N => (Fintype.card (Slot (tr.size i N)) : ℝ)) := by
  simp only [ThermalWords.slots,Nat.cast_mul,Nat.cast_ofNat]
  exact (pairs_grow tr i).mul (growth_const tr _)

theorem AllSigned.moments (h : AllSigned tr i) : MomentBound tr i := by
  obtain ⟨b,t⟩ := h
  obtain ⟨c,q⟩ := ((cardinal_growth tr i).mul ((growth_scale tr).pow b)).pow 2
  refine ⟨c,?_⟩
  filter_upwards [t,q] with N g e
  intro j
  let m := (tr.a N^b)^2
  have a : ∀ v : List (Slot (tr.size i N)), ‖expect (tr.β i N) 0 (fun _ => mon v)‖ ≤
      ((Real.sqrt m)⁻¹)^v.length := by rw [show (Real.sqrt m)⁻¹ = _ from inverse_weight tr N b]; exact g
  refine (from_letters a (bilinear (tr.size i N)^j)).trans ((bilinear_powers _ m j).trans ?_)
  rw [show (Real.sqrt m)⁻¹ = _ from inverse_weight tr N b]
  exact pow_le_pow_left₀ (by positivity) ((le_abs_self _).trans e) _

theorem MomentBound.upper (h : MomentBound tr i) : Upper tr i := by
  obtain ⟨b,e⟩ := h
  refine ⟨b,?_⟩
  filter_upwards [e] with N g
  intro j _
  have a := g j
  exact (Complex.re_le_norm _).trans (a.trans (le_mul_of_one_le_left
    ((norm_nonneg _).trans a) (by exact_mod_cast Nat.factorial_pos j)))

#print axioms SeaDisk.MomentBound
#print axioms SeaDisk.Upper
#print axioms SeaDisk.cardinal_growth
#print axioms SeaDisk.AllSigned.moments
#print axioms SeaDisk.MomentBound.upper

end SeaDisk
end

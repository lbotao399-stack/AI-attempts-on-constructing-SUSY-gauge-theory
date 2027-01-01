import BoundaryWords.Interval
import BoundaryWords.ChiralDimension
import BoundaryWords.ExactGrowth

/-! Uniform polynomial growth and local Lipschitz bounds for every fixed local field of finite engineering dimension. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}
open LatticeGap.Xi
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
variable {P : Raw} {F : ℕ → ℝ}

def AllLocal (tr : Trajectory) (i : ℕ) : Prop :=
  ∀ r P, P ∈ rawDim r → ∃ b : ℕ, ∀ᶠ N in atTop, ∀ x : Site (tr.size i N),
    OnInterval tr N b (fun m => pointValue (tr.a N) (tr.β i N) m x P)

def UniformPlus (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ tr.a N^b →
    |barePlus tr i N t| ≤ scale tr N^b

theorem Reference.all_local (q : Reference tr i M) : AllLocal tr i := by
  intro r P e
  obtain ⟨b,v⟩ := q.interval (fixed_growth q r P)
  refine ⟨b,?_⟩
  filter_upwards [v,q.mass] with N g h
  intro x
  exact g _ (good_order (good_poly (tr.a N) x P))
    (fun U => bound_raw (tr.a_pos _) h.1 h.2 U x P e)

theorem AllLocal.plus (h : AllLocal tr i) : UniformPlus tr i := by
  obtain ⟨b,v⟩ := h 6 plusRaw plus_dim
  refine ⟨b,?_⟩
  filter_upwards [v] with N g
  intro t p e
  exact (Complex.abs_re_le_norm _).trans ((g 0).1 t p e)

theorem UniformPlus.test (h : UniformPlus tr i) : BareTest tr i := by
  obtain ⟨b,v⟩ := h
  refine ⟨b,?_⟩
  filter_upwards [v,fine tr] with N e u
  have a := tr.a_pos N
  exact (le_abs_self _).trans (e _ (by positivity)
    (pow_le_pow_of_le_one a.le u (Nat.le_add_right b 2)))

theorem all_iff (tr : Trajectory) (i : ℕ) :
    AllLocal tr i ↔ UniformPlus tr i :=
  ⟨AllLocal.plus,fun h => ((bare_iff _ _).mp h.test).elim fun _ q => q.all_local⟩

theorem uniform_iff (tr : Trajectory) (i : ℕ) :
    UniformPlus tr i ↔ BareTest tr i :=
  ⟨UniformPlus.test,fun h => ((bare_iff _ _).mp h).elim fun _ q => q.all_local.plus⟩

#print axioms BoundaryWords.AllLocal
#print axioms BoundaryWords.UniformPlus
#print axioms BoundaryWords.Reference.all_local
#print axioms BoundaryWords.AllLocal.plus
#print axioms BoundaryWords.UniformPlus.test
#print axioms BoundaryWords.all_iff
#print axioms BoundaryWords.uniform_iff

end BoundaryWords
end

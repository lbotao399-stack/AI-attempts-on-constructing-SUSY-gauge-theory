import OrderedIndex.StencilSpin
import LatticeCharacter.Labels

/-! Exact compatibility with the original raw insertion, including physical powers of the spacing. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
namespace OrderedIndex

variable {n : ℕ} [NeZero n]

theorem quarter_factor (U : Config n) (x : Site n) (p : Factor) :
    twist n Complex.I (factorAt U x p) = factorPhase p • factorAt U x p := by
  obtain ⟨_ | ⟨ds,a⟩, b⟩ := p
  · rw [factorAt, AlgHom.commutes]
    exact (one_smul ℂ _).symm
  · exact quarter_row U ds (x,a,b)

theorem quarter_site (a : ℝ) (U : Config n) (x : Site n) (P : Raw) :
    twist n Complex.I (polyAt a U x P) = polyAt a U x (rawQuarter P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | grade1 p =>
    rw [rawQuarter_gen, map_smul, polyAt, FreeAlgebra.lift_ι_apply,
      map_smul, quarter_factor, smul_comm]
  | add _ _ e f => rw [map_add, map_add, map_add, map_add, e, f]
  | mul _ _ e f => rw [map_mul, map_mul, map_mul, map_mul, e, f]

/-- Use the original regulator at this exact cutoff and period. -/
def regulator (tr : Trajectory) (i N : ℕ) : ActualU1FiniteRegulator :=
  ⟨tr.lattice i N, tr.a N, tr.a_pos N, tr.β i N, tr.β_nonneg i N⟩

def divisible (tr : Trajectory) (i N : ℕ) : Prop :=
  ∀ U : Config (tr.size i N), gaugeDensity (tr.β i N) U ≠ 0 →
    (4 : ℤ) ∣ indexValue (regulator tr i N) U

end OrderedIndex

#print axioms OrderedIndex.quarter_factor
#print axioms OrderedIndex.quarter_site

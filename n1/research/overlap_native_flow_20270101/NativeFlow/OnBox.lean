import NativeFlow.Smear
import NullTwist.AllMass

/-! A local comparison at just this cutoff and period suffices for the observed field. No support disjointness, denominator bound or change to the mass. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap (polyAt Obs)
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}
variable (H : History tr w d r q t N)

def difference (D : Renormalization tr) : Label →ₗ[ℂ] Fam :=
  fam D - repeatRow.comp H.native

def Fits (D : Renormalization tr) (i : ℕ) (v : Label) : Prop :=
  difference H D v ∈ NullTwist.kernelAt tr i N

theorem no_signal {b : Native} (h : repeatRow b ∈ NullTwist.kernelAt tr i N)
    (f : GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (observe tr i N f U b) = 0 := by
  rw [observe,LinearMap.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro x _
  rw [LinearMap.smul_apply,site_value,map_smul]
  apply smul_eq_zero_of_right
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro γ _
  rw [map_smul,show exterior _ (polyAt (tr.a N) U x (b γ)) = 0 from h γ U x,smul_zero]

variable {H} {D : Renormalization tr} {v : Label}

theorem Fits.exterior_value (h : Fits H D i v) (f : GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (D.smear i N v f U) = exterior _ (H.sumAt i v f U) := by
  rw [original,← H.meaning,← sub_eq_zero,← map_sub,← map_sub]
  exact no_signal (fun γ U x => h γ U x) f U

theorem Fits.value (h : Fits H D i v) (f : GoT.Test) (β m : ℝ) :
    LatticeGap.expect β m (D.smear i N v f) = LatticeGap.expect β m (H.sumAt i v f) :=
  NullTwist.expect_congr _ _ (h.exterior_value f)

end NativeFlow

#print axioms NativeFlow.no_signal
#print axioms NativeFlow.Fits.exterior_value
#print axioms NativeFlow.Fits.value

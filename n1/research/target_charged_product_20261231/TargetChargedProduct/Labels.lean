import TargetChargedProduct.Source
import TargetWindowComparison.Points

/-! Compare the raw column and terminal reading without any inverse-row hypothesis. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {j : (Field → ℂ) →ₗ[ℂ] V}

variable {S : Schedule} (Y : Selection S)

def Selection.basis (j : (Field → ℂ) →ₗ[ℂ] V) (n : ℕ) (u : Bool) (i : Fin 2) : V :=
  ∑ k, action u (Y.physicalMap n i k) • literal j u k

def Selection.pair (j : (Field → ℂ) →ₗ[ℂ] V) (r : IJ) (n : ℕ) : Fin 2 → V :=
  ![Y.basis j n false r.1,Y.basis j n true r.2]

theorem basis_eq (j : (Field → ℂ) →ₗ[ℂ] V) (n : ℕ) (u : Bool) :
    normalized Y.run j n u = Y.basis j n u := by
  funext i
  simp only [normalized,Selection.basis,Y.entry]

theorem pair_eq (j : (Field → ℂ) →ₗ[ℂ] V) (r : IJ) :
    planeLabels j Y.run r = Y.pair j r := by
  funext n
  simp only [planeLabels,Selection.pair,basis_eq]

structure Profiles (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    {S : Schedule} (Y : Selection S) (c : ℝ) : Prop where
  one : ∀ r, Ordinary G Y.scales Chart.pairChart (Y.pair j r) (planeTarget c r)
  two : ∀ r t, Crossed o G Y.scales 2 Chart.pairChart (Y.pair j r) (Y.pair j t)
    (planeTarget c r) (planeTarget c t)

theorem profiles {c : ℝ} (d : Profiles o G j Y c) : PlaneTests o G j Y.run c := by
  constructor
  · simpa only [pair_eq] using d.one
  · intro r t
    rw [pair_eq,pair_eq]
    exact d.two r t

end
end TargetReconstruction.ShortTest.Charged

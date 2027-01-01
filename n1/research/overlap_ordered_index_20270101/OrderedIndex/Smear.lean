import OrderedIndex.Eigenword
import LatticeCharacter.Test

/-! Only the projected generator rows at the specified regulator enter the finite calculation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
open LatticeDag.Compact MeasureTheory
namespace OrderedIndex

variable {tr : Trajectory} {R : Renormalization tr} {i N k : ℕ}
  {G : Set Label} {z : Fin k → ℂ} {V : Fin k → Label}

/-- A test on the actual finite coefficients. No continuum correlations enter. -/
def Matched (R : Renormalization tr) (i N : ℕ) (G : Set Label) : Prop :=
  ∀ W ∈ G, ∀ c : ℂ, Root c → ∀ γ,
    rawQuarter (R.ren i N (project c W) γ) = c • R.ren i N (project c W) γ

/-- Stronger, convenient sufficient condition on the full renormalization map. -/
def Aligned (R : Renormalization tr) : Prop :=
  ∀ i N V γ, rawQuarter (R.ren i N V γ) = R.ren i N (lQuarter V) γ

theorem Aligned.matched (a : Aligned R) (i N : ℕ) (G : Set Label) : Matched R i N G := by
  intro W _ c h γ
  rw [a, eigen h, map_smul]
  rfl

theorem smear_phase (R : Renormalization tr) (i N : ℕ) (W : Label) (f : GoT.Test)
    (c : ℂ) (h : ∀ γ, rawQuarter (R.ren i N W γ) = c • R.ren i N W γ) :
    rotated (R.smear i N W f) = c • R.smear i N W f := by
  funext U
  simp only [rotated, Renormalization.smear, Pi.smul_apply, map_sum, Finset.smul_sum,
    map_smul, Finsupp.sum, quarter_site, h]
  refine Finset.sum_congr rfl fun x _ => ?_
  apply Finset.sum_congr rfl
  intro γ _
  simp only [smul_smul]
  congr 1
  ring

theorem Matched.fields (a : Matched R i N G) (h : Pure G z V)
    (f : Fin k → GoT.Test) (j : Fin k) :
    rotated (R.smear i N (V j) (f j)) = z j • R.smear i N (V j) (f j) := by
  apply smear_phase
  obtain ⟨b,W,w,e⟩ := h j
  rw [e]
  exact a W w _ b

end OrderedIndex

#print axioms OrderedIndex.Aligned.matched
#print axioms OrderedIndex.smear_phase
#print axioms OrderedIndex.Matched.fields

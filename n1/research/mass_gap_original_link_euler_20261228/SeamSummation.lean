import XuGap.UndividedWard

/-!
# Transpose of the central AP difference on the finite torus

The sign on a backward step is the sign of the corresponding
forward link. No integration by parts on a continuum test is used.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01

variable {n : ℕ} [NeZero n]

def centralAP (μ : Fin 4) (f : Site n → ℂ) (x : Site n) : ℂ :=
  (ActualFiniteSU2OverlapU01.spinSeam x μ * f (advance x μ) -
    ActualFiniteSU2OverlapU01.spinSeam (retreat x μ) μ * f (retreat x μ)) / 2

theorem seam_sum (μ : Fin 4) (f g : Site n → ℂ) :
    (∑ x, f x * (ActualFiniteSU2OverlapU01.spinSeam x μ * g (advance x μ))) =
      ∑ x, g x * (ActualFiniteSU2OverlapU01.spinSeam (retreat x μ) μ * f (retreat x μ)) := by
  let d : Equiv.Perm (Site n) :=
    ⟨(advance · μ),(retreat · μ),(retreat_advance · μ),(advance_retreat · μ)⟩
  apply Fintype.sum_equiv d
  intro x
  change _ = g (advance x μ) * (ActualFiniteSU2OverlapU01.spinSeam
    (retreat (advance x μ) μ) μ * f (retreat (advance x μ) μ))
  rw [retreat_advance]
  ring

theorem centralAP_transpose (μ : Fin 4) (f g : Site n → ℂ) :
    (∑ x, f x * centralAP μ g x) = - ∑ x, g x * centralAP μ f x := by
  simp only [centralAP,← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib]
  rw [seam_sum μ f g,seam_sum μ g f]
  ring

variable (r : ActualU1FiniteRegulator) (ξ : Site r.geometry.n → Fin 4 → ℂ)
    {k : ℕ} (b : r.gaugeConfig → ℂ)
    (u : r.gaugeConfig → r.slots → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)

def spinorTest (s : Fin 4) (x : Site r.geometry.n) : ℂ := (ξ x ᵥ* chargeSpin) s

def orderedCurrent (V : r.gaugeConfig) (μ s : Fin 4) (x : Site r.geometry.n) : ℂ :=
  b V * originalProduct r V (appendedRows (B V) (supercurrentRow V x μ s) (u V))

def currentDivergence (V : r.gaugeConfig) : ℂ :=
  ∑ μ, ∑ s, ∑ x, spinorTest r ξ s x * centralAP μ (orderedCurrent r b u B V μ s) x

def currentSmeared (V : r.gaugeConfig) : ℂ :=
  -(∑ μ, ∑ s, ∑ x, orderedCurrent r b u B V μ s x * centralAP μ (spinorTest r ξ s) x)

theorem currentByParts (V : r.gaugeConfig) :
    currentDivergence r ξ b u B V = currentSmeared r ξ b u B V := by
  unfold currentDivergence currentSmeared
  simp_rw [centralAP_transpose _ (spinorTest r ξ _) (orderedCurrent r b u B V _ _),
    Finset.sum_neg_distrib]

end XuGap

#print axioms XuGap.seam_sum
#print axioms XuGap.centralAP_transpose
#print axioms XuGap.currentByParts

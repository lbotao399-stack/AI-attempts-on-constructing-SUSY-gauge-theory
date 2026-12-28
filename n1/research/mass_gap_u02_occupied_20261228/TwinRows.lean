import XuGap.GradedCopies
import XuGap.SourceBracket

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# CAR identities in both copies for arbitrary tests
-/

variable {I : Type} [Fintype I] (C : Matrix I I ℂ)

def firstX : Test I →ₗ[ℂ] OnTwins I := left.comp (centered C)

def secondX : Test I →ₗ[ℂ] OnTwins I := other.comp (centered C)

def firstB : Test I →ₗ[ℂ] OnTwins I := left.comp remove

def secondB : Test I →ₗ[ℂ] OnTwins I := other.comp remove

theorem xx_mixed (u v : Test I) :
    firstX C u * secondX C v + secondX C v * firstX C u = (0:ℂ) • (1 : OnTwins I) :=
  by
    rw [zero_smul]
    exact mixed_anti (centered C u) (centered C v) (parity_centered C u)

theorem xb_mixed (u z : Test I) :
    firstX C u * secondB z + secondB z * firstX C u = (0:ℂ) • (1 : OnTwins I) :=
  by
    rw [zero_smul]
    exact mixed_anti (centered C u) (remove z) (parity_centered C u)

theorem bx_mixed (z u : Test I) :
    firstB z * secondX C u + secondX C u * firstB z = (0:ℂ) • (1 : OnTwins I) :=
  by
    rw [zero_smul]
    exact mixed_anti (remove z) (centered C u) (parity_remove z)

theorem bx_first (z u : Test I) :
    firstB z * firstX C u + firstX C u * firstB z = (z ⬝ᵥ u) • (1 : OnTwins I) :=
  left_anti (remove z) (centered C u) _ fun a => by
    rw [remove_centered]
    abel

theorem bx_second (z u : Test I) :
    secondB z * secondX C u + secondX C u * secondB z = (z ⬝ᵥ u) • (1 : OnTwins I) :=
  other_anti (remove z) (centered C u) _ fun a => by
    rw [remove_centered]
    abel

theorem xx_first (hc : Cᵀ = -C) (u v : Test I) :
    firstX C u * firstX C v + firstX C v * firstX C u = (0:ℂ) • (1 : OnTwins I) :=
  left_anti (centered C u) (centered C v) _ fun a => by
    rw [centered_anti hc v u,neg_add_cancel,zero_smul]

theorem xx_second (hc : Cᵀ = -C) (u v : Test I) :
    secondX C u * secondX C v + secondX C v * secondX C u = (0:ℂ) • (1 : OnTwins I) :=
  other_anti (centered C u) (centered C v) _ fun a => by
    rw [centered_anti hc v u,neg_add_cancel,zero_smul]

#print axioms XuGap.OriginalMeasure.Occupied.xx_mixed
#print axioms XuGap.OriginalMeasure.Occupied.xb_mixed
#print axioms XuGap.OriginalMeasure.Occupied.bx_mixed
#print axioms XuGap.OriginalMeasure.Occupied.bx_first
#print axioms XuGap.OriginalMeasure.Occupied.bx_second
#print axioms XuGap.OriginalMeasure.Occupied.xx_first
#print axioms XuGap.OriginalMeasure.Occupied.xx_second

end XuGap.OriginalMeasure.Occupied

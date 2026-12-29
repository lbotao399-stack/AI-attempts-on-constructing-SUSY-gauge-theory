import XuGap.Sprint01SinkOrder

/-!
# The actual AP stencil and the five fixed coordinates of Super (7)

Order the coordinates v₁,v₂,x₁,x₂,x₃. In a marked current reading the
difference between a sampled derivative and the centered derivative
multiplies v, while x-v multiplies the shifted current itself.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset XuGap.ActualFiniteSU2OverlapU01

structure Stencil (n : ℕ) where
  a : ℂ
  f : Site n → ℂ
  df : Fin 4 → Site n → ℂ
  S : Fin 4 → Site n → ℂ
  T : Fin 4 → Site n → ℂ
  third : ℂ

namespace Stencil
variable {n : ℕ} [NeZero n] (p : Stencil n)

def shiftedS := apShift p.a p.f p.S
def shiftedT := apShift p.a p.f p.T

def sample (J : Fin 4 → Site n → ℂ) :=
  p.a^4 * ∑ μ, ∑ x, p.a * p.df μ x * J μ x

def error (J : Fin 4 → Site n → ℂ) :=
  p.a^4 * ∑ μ, ∑ x, (p.a * p.df μ x -
      (spinSeam x μ * p.f (advance x μ) -
        spinSeam (retreat x μ) μ * p.f (retreat x μ)) / 2) * J μ x

def profile (w : Five) := w 0 * p.error p.S + w 1 * p.error p.T

def bare (w : Five) := w 0 * p.sample p.S + w 1 * p.sample p.T +
  w 2 * p.shiftedS + w 3 * p.shiftedT + w 4 * p.third

def toBranch (w : Five) (k₁ k₂ c far₁ : ℂ) : Branch where
  k₁ := k₁
  k₂ := k₂
  u₁ := w 2 - w 0
  u₂ := w 3 - w 1
  c := c
  ds := p.shiftedS
  dt := p.shiftedT
  far₁ := far₁
  prof := p.profile w
  x₃ := w 4
  third := p.third

theorem bareShift (w : Five) :
    p.bare w = (w 2 - w 0)*p.shiftedS + (w 3 - w 1)*p.shiftedT +
      p.profile w + w 4 * p.third := by
  have eq (J : Fin 4 → Site n → ℂ) :
      apShift p.a p.f J + p.sample J = p.error J := apProfile _ _ _ _
  rw [bare, profile, ← eq, ← eq]
  unfold shiftedS shiftedT
  ring

theorem profileChange (w w' : Five) :
    p.profile w' - p.profile w = (w' 0 - w 0)*p.error p.S + (w' 1 - w 1)*p.error p.T := by
  unfold profile
  ring

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem measuredDelta (W : V →ₗ[ℂ] Five) (D : Five →ₗ[ℂ] V) (M : V →ₗ[ℂ] ℂ)
    (hD : ∀ w, M (D w) = p.bare w) (E₁ E₂ : V) (k₁ k₂ c far₁ : ℂ) :
    let E := k₁ • E₁ + k₂ • E₂
    let b := p.toBranch (W E) k₁ k₂ c far₁
    M (delta W D E) = b.discrepancy (M E₁) (M E₂) := by
  dsimp only [delta, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  rw [map_sub, hD, p.bareShift, map_add M, map_smul M, map_smul M]
  rfl

end Stencil

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem directionChange {W' : Type} [AddCommGroup W'] [Module ℂ W']
    (L : V →ₗ[ℂ] W') (E₁ bad q : V) (k₁ k₂ l₁ l₂ : ℂ) :
    L (l₁ • E₁ + l₂ • fixRow bad q) - L (k₁ • E₁ + k₂ • bad) =
      (l₁-k₁) • L E₁ + (l₂-k₂) • L bad - (2*l₂) • L q := by
  rw [fixRow, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_sub, map_smul, smul_sub, smul_smul, mul_comm l₂, sub_smul, sub_smul]
  abel

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Stencil
#print axioms XuGap.Sprint01.Stencil.shiftedS
#print axioms XuGap.Sprint01.Stencil.shiftedT
#print axioms XuGap.Sprint01.Stencil.sample
#print axioms XuGap.Sprint01.Stencil.error
#print axioms XuGap.Sprint01.Stencil.profile
#print axioms XuGap.Sprint01.Stencil.bare
#print axioms XuGap.Sprint01.Stencil.toBranch
#print axioms XuGap.Sprint01.Stencil.bareShift
#print axioms XuGap.Sprint01.Stencil.profileChange
#print axioms XuGap.Sprint01.Stencil.measuredDelta
#print axioms XuGap.Sprint01.directionChange

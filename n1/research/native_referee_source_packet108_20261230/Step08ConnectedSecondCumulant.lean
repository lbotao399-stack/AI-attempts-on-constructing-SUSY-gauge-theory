import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace Paper
noncomputable section

/-- Coefficients of a normalized second jet 1+a t+b t², minus constants.
No analytic remainder or positivity is claimed by this polynomial identity. -/
structure UnitJet2 where
  first : ℝ
  second : ℝ
  deriving DecidableEq

def UnitJet2.mul (a b : UnitJet2) : UnitJet2 :=
  ⟨a.first+b.first,a.second+b.second+a.first*b.first⟩

def UnitJet2.inv (a : UnitJet2) : UnitJet2 :=
  ⟨-a.first,a.first^2-a.second⟩

def UnitJet2.log (a : UnitJet2) : ℝ × ℝ :=
  (a.first,a.second-a.first^2/2)

theorem UnitJet2.log_mul (a b : UnitJet2) :
    (a.mul b).log=(a.log.1+b.log.1,a.log.2+b.log.2) := by
  cases a; cases b
  simp [mul,log]
  ring

theorem UnitJet2.log_inv (a : UnitJet2) :
    a.inv.log=(-a.log.1,-a.log.2) := by
  cases a
  simp [inv,log]
  ring

/-- Exact numerator/denominator second connected jet.  w, r are first
moments of W₁ and R₃; w₂ of W₂; ww,wr,rr are their second moments.
The classical R₃² contribution cancels with its own denominator, so no
separate normalization or independent scalar approximation is involved. -/
theorem connected_second_cumulant (β w w₂ r ww wr rr : ℝ) :
    let numerator : UnitJet2 :=
      ⟨w-β*r, w₂ + (ww-2*β*wr+β^2*rr)/2⟩
    let denominator : UnitJet2 := ⟨-β*r, β^2*rr/2⟩
    (numerator.mul denominator.inv).log =
      (w, w₂-β*(wr-w*r)+(ww-w^2)/2) := by
  dsimp only
  simp only [UnitJet2.mul, UnitJet2.inv, UnitJet2.log]
  apply Prod.ext
  · ring
  · ring

#print axioms UnitJet2.log_mul
#print axioms UnitJet2.log_inv
#print axioms connected_second_cumulant
end
end Paper

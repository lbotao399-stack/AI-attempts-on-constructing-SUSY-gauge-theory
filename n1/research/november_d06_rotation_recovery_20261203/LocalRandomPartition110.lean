import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite separator geometry and inverse-mask arithmetic only. -/
namespace D06.LocalRandomPartition110

theorem nearestStable (R b d s d' s' : ℝ)
    (h : d≤b-2*R) (hg : d+4*R<s)
    (dmove : d'≤d+2*R) (smove : s-2*R≤s') :
    d'≤b ∧ d'<s' := by exact ⟨by linarith, by linarith⟩

theorem distinctInterior (x y z R : ℝ)
    (hx : |z-x|≤R) (hy : |z-y|≤R) : |x-y|≤2*R := by
  calc
    |x-y| = |(x-z)+(z-y)| := by ring_nf
    _ ≤ |x-z|+|z-y| := abs_add_le _ _
    _ ≤ 2*R := by rw [abs_sub_comm x z]; linarith

theorem randomCovMass (p z n : ℝ) (_hz : z≥p^2) (hn : n=p-z) :
    (z-p^2)+n=p*(1-p) := by
  rw [hn]
  ring

theorem localMaskDifference (w p : ℝ) (hw : w=p^2) :
    w⁻¹-(p^2)⁻¹=0 := by rw [hw]; ring

theorem maskDifferenceBudget (p I r g : ℝ) (_hp : 0<p)
    (hr : r=p*(1-p)) (h : g≤(p^2)⁻¹*I*r) :
    g≤(p^2)⁻¹*I*(p*(1-p)) := by simpa [hr] using h

theorem pairCountBudget (b R C β θ : ℝ)
    (hb : b≠0) (hθ : θ=β^4/b^4) :
    C*(R+1)*b^7*θ^2=C*β^8*(R+1)/b := by
  rw [hθ]
  field_simp

#print axioms nearestStable
#print axioms distinctInterior
#print axioms randomCovMass
#print axioms localMaskDifference
#print axioms maskDifferenceBudget
#print axioms pairCountBudget
end D06.LocalRandomPartition110

import XuGap.OriginalU11RawWordWard851
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S:JointSpectrum H)
variable (Q : Module.End ℂ S.resolution.smooth)
  (Qloc : ℝ → Module.End ℂ S.resolution.smooth)
  (A: Module.End ℂ S.resolution.smooth)
  (Ω : S.resolution.smooth) (parity : Bool)

/-- The actual cutoff/local support identity transfers the global charge
on AΩ to the same local operator applied to the localized vacuum vector.
No operator-norm convergence is assumed. -/
theorem originalU11LocalizedWordIdentity851
    (hΩ:Q Ω=0) (R:ℝ)
    (h:gradedDiff (Qloc R) A parity=gradedDiff Q A parity) :
    Qloc R (A Ω)-Q (A Ω) =
      if parity then -(A (Qloc R Ω)) else A (Qloc R Ω) := by
  have hh:=LinearMap.congr_fun h Ω
  cases parity
  · simp [gradedDiff,oddDiff,Module.End.mul_apply,hΩ] at hh
    simp only [Bool.false_eq_true,if_false]
    exact sub_eq_iff_eq_add.mpr (by rw [←hh]; abel)
  · simp [gradedDiff,oddDiff,Module.End.mul_apply,hΩ] at hh
    simp only [if_true]
    exact sub_eq_iff_eq_add.mpr (by rw [←hh]; abel)

/-- Vacuum-only tail on the actual current, together with the already
established graph continuity of a fixed local polynomial, gives the same
power on every local vector for sufficiently large radii. -/
theorem originalU11LocalizedGraphRate851
    (hΩ:Q Ω=0) (hA:ActualSeminormRegular S A)
    {p:ℝ}
    (hWard:∀ᶠ R in atTop, gradedDiff (Qloc R) A parity=gradedDiff Q A parity)
    (hv:∀ m:ℕ,∃ C:ℝ,0≤C ∧ ∀ᶠ R in atTop,
      S.resolution.pieces.p m (Qloc R Ω)≤C*R^(1/2-p))
    (m:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ R in atTop,
      S.resolution.pieces.p m (Qloc R (A Ω)-Q (A Ω))≤C*R^(1/2-p) := by
  obtain ⟨k,K,hK,hb⟩:=hA m
  obtain ⟨C,hC,ht⟩:=hv k
  refine ⟨K*C,by positivity,?_⟩
  filter_upwards [hWard,ht] with R hR hvR
  rw [originalU11LocalizedWordIdentity851 S Q Qloc A Ω parity hΩ R hR]
  have he : S.resolution.pieces.p m (if parity then -(A (Qloc R Ω)) else A (Qloc R Ω))=
    S.resolution.pieces.p m (A (Qloc R Ω)) := by cases parity <;> simp
  rw [he,mul_assoc]
  exact (hb _).trans (mul_le_mul_of_nonneg_left hvR hK)

#print axioms originalU11LocalizedWordIdentity851
#print axioms originalU11LocalizedGraphRate851
end
end XuGap.NativeSchwartz

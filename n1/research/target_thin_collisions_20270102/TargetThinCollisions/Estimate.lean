import TargetThinCollisions.Uniform

/-! An explicit upper estimate with one chosen pair, the original divisor and the cost of recovering one singlet. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding factors word
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {d h a : ℝ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}

theorem compare_real (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ)
    (hd : 0 < d) (hh : 0 < h) {i k : Fin j} (g : i ≠ k) :
    (j.factorial : ℝ) * ‖(nativePoly N β c true).coeff j‖ ≤
      (j.choose 2 : ℝ) * (pairCost N β hc a d h i k).re +
        ‖exterior N β hc a hd (show 0 < h / 13 by positivity) j‖ := by
  have b := squeeze N β hc a hd (show 0 < h / 13 by positivity) j
  rw [show 13 * (h / 13) = h by ring] at b
  have t := (Complex.le_def.mp
    (b.trans (add_le_add_left (union_bound N β hc a d h g) _))).1
  have e : ‖(nativePoly N β c true).coeff j‖ = ((nativePoly N β c true).coeff j).re := by
    obtain ⟨p,q⟩ := Complex.nonneg_iff.mp (polynomial_nonneg N β hc j)
    exact (congrArg norm (show (nativePoly N β c true).coeff j =
      (↑((nativePoly N β c true).coeff j).re : ℂ) from
        Complex.ext rfl q.symm)).trans (Complex.norm_of_nonneg p)
  rw [e]
  simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero] at t
  exact t.trans (add_le_add le_rfl (Complex.re_le_norm _))

theorem estimate (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hz : ∀ᶠ n in atTop, Blocks (F m n)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u : Bool → ℂ, recovery (F m n) u →
      ∀ i k : Fin j, i ≠ k →
        (j.factorial : ℝ) * ‖(nativePoly (K m n) (β' m n) c true).coeff j‖ ≤
        (j.choose 2 : ℝ) * (specified c K β' hc m (p m) h i k n).re +
          (rowNorm u / (p m / K m n)^4)^j * C := by
  obtain ⟨C,hC,b⟩ := uniform_exterior hc hp (show 0 < h / 13 by positivity) hb hz j
  refine ⟨C,hC,?_⟩
  filter_upwards [b] with n hn
  intro u hu i k g
  exact (compare_real _ _ hc _ hp hh g).trans (add_le_add le_rfl (hn u hu))

end
end TargetThinCollisions

#print axioms TargetThinCollisions.compare_real
#print axioms TargetThinCollisions.estimate

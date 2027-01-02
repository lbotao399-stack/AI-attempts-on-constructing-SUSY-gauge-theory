import TargetThinCollisions.Spacing

/-! A separated part paid by the original bounded tests at fixed period. The recovering row is shared by all positions. -/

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

theorem exterior_slow (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) (j : ℕ) :
    slow (fun n => (K m n : ℝ)) (fun n =>
      exterior (K m n) (β' m n) hc (p m / K m n) hp hh j) := by
  refine TargetThinSinglets.replace
    ((complex_of_slow (inverse_slow hk (p m) j)).mul (slow_far hp hh hb hk hv j)) ?_
  filter_upwards [hz,hr] with n hn hn'
  rw [← scaled_exterior X hc hp hh hn hn' j,Complex.ofReal_inv]
  have e : (volume (p m) (K m n) j : ℂ) =
      ((((p m / K m n : ℝ) : ℂ)^4)^j) := by rw [TargetThinSinglets.volume, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [← e,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (volume_pos hp (K m n) j).ne')]

theorem positive_bound {z : ℕ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, 0 ≤ f n) (b : upper z f) :
    slow z f := by
  obtain ⟨g,hg,h⟩ := b
  intro ε he
  filter_upwards [h,hg ε he] with n hn hb
  obtain ⟨p,q⟩ := Complex.nonneg_iff.mp (hf n)
  have e : ((f n).re : ℂ) = f n := Complex.ext rfl q
  rw [← e,Complex.norm_of_nonneg p]
  exact hn.trans ((Real.le_norm_self _).trans hb)

end
end TargetThinCollisions

#print axioms TargetThinCollisions.exterior_slow
#print axioms TargetThinCollisions.positive_bound

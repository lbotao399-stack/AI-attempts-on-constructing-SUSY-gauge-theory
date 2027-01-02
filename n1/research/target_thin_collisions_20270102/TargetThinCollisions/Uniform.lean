import TargetThinCollisions.ListBound

/-! Uniform bound for the entire separated contribution. The threshold precedes the choice of the recovering row. -/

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

theorem uniform_part (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u : ℕ → Bool → ℂ,
      ‖part X c β' hp hh u j apart n‖ ≤ rowNorm (u n) ^ j * C := by
  let s := univ.filter (TargetThinSinglets.apart (hd := hp) (hh := hh) (j := j))
  obtain ⟨C,hC,b⟩ := finite_norms s
    (fun n v => X.value c β' m n (patched X v))
    (fun _ hv => hb m _ (apart_separate X (mem_filter.mp hv).2))
  refine ⟨C,hC,?_⟩
  filter_upwards [b] with n hn
  intro u
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun v _ => term_le X c β' u v n).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (row_nonneg _) j)

theorem uniform_exterior (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hz : ∀ᶠ n in atTop, Blocks (F m n)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u : Bool → ℂ, recovery (F m n) u →
      ‖exterior (K m n) (β' m n) hc (p m / K m n) hp hh j‖ ≤
        (rowNorm u / (p m / K m n)^4)^j * C := by
  obtain ⟨C,hC,b⟩ := uniform_part hp hh hb j
  refine ⟨C,hC,?_⟩
  filter_upwards [hz,b] with n hn hn'
  intro u hu
  have f := hn' (fun _ => u)
  rw [← scaled_exterior X hc hp hh hn hu j,norm_mul,norm_pow,norm_pow,
    Complex.norm_of_nonneg (by positivity : 0 ≤ (p m / K m n : ℝ))] at f
  rw [div_pow,div_mul_eq_mul_div]
  exact (le_div_iff₀' (by positivity)).mpr f

end
end TargetThinCollisions

#print axioms TargetThinCollisions.uniform_part
#print axioms TargetThinCollisions.uniform_exterior

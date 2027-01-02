import TargetThinSinglets.Growth

/-! Number of pairs and powers of the inverse mesh. The constants may depend on the fixed period. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem size (N : ℕ+) : pfDegree N = 6*N.val^4 := by
  rw [pfDegree_eq]
  simp only [Paper.Lattice,Fintype.card_fun,Fintype.card_fin,ZMod.card]

variable {R : ℕ → ℕ+}

theorem fits (hk : Tendsto (fun n => (R n : ℝ)) atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, j ≤ pfDegree (R n) := by
  filter_upwards [hk.eventually (eventually_ge_atTop (j:ℝ))] with n hn
  rw [size]
  have h : j ≤ (R n).val := by exact_mod_cast hn
  exact h.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (by omega))

theorem degree_slow (hk : Tendsto (fun n => (R n : ℝ)) atTop atTop) :
    slow (fun n => (R n : ℝ)) (fun n => (pfDegree (R n) : ℝ)) := by
  have z : slow (fun n => (R n : ℝ)) (fun n => (R n : ℝ)) := by
    simpa only [Real.rpow_one] using slow.real_pow hk 1
  simpa only [size,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
    (slow.const hk (6:ℝ)).mul (z.pow hk 4)

theorem choose_slow (hk : Tendsto (fun n => (R n : ℝ)) atTop atTop) (i j : ℕ) :
    slow (fun n => (R n : ℝ)) (fun n => (((pfDegree (R n)-i).choose j : ℕ) : ℂ)) := by
  have p : slow (fun n => (R n : ℝ)) (fun n => (((pfDegree (R n)-i).choose j : ℕ) : ℝ)) := by
    refine ((degree_slow hk).pow hk j).bound (Eventually.of_forall fun n => ⟨by positivity,?_⟩)
    exact_mod_cast (Nat.choose_le_pow _ j).trans
      (Nat.pow_le_pow_left (Nat.sub_le (pfDegree (R n)) i) j)
  simpa using complex_of_slow p

end
end TargetThinSinglets

#print axioms TargetThinSinglets.size
#print axioms TargetThinSinglets.fits
#print axioms TargetThinSinglets.degree_slow
#print axioms TargetThinSinglets.choose_slow

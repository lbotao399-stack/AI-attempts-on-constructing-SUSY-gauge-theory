import TargetThinSinglets.Remainder

/-! All fixed orders reduce to one signed patched sum at each order from two onwards. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
theorem rem_test (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) (j : ℕ) :
    (∀ i ≤ j, scalar c K β' m i) ↔
      ∀ i ≤ j, 2 ≤ i → upper (fun n => (K m n : ℝ)) (remainder X c β' hp hh r i) := by
  rw [finite_test X hc hp hk hz hr j]
  refine ⟨fun a i hi _ => (rem_iff hc hp hh hb hk hz hr hv i).mp (a i hi),?_⟩
  intro a i hi
  apply (rem_iff hc hp hh hb hk hz hr hv i).mpr
  by_cases u : 2 ≤ i
  · exact a i hi u
  · have z : remainder X c β' hp hh r i = fun _ => 0 := funext (rem_short X hp hh (by omega))
    rw [z]
    exact upper_of (slow.const hk 0)

theorem rem_all (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) :
    (∀ q, centerAt c K β' m q) ↔
      ∀ i ≥ 2, upper (fun n => (K m n : ℝ)) (remainder X c β' hp hh r i) := by
  rw [centered_iff hc hk]
  exact ⟨fun a i => (rem_test hc hp hh hb hk hz hr hv i).mp (fun k _ => a k) i le_rfl,
    fun a i => (rem_test hc hp hh hb hk hz hr hv i).mpr (fun k _ => a k) i le_rfl⟩

end
end TargetThinSinglets

#print axioms TargetThinSinglets.rem_test
#print axioms TargetThinSinglets.rem_all

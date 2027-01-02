import TargetThinSinglets.Coordinates
import TargetThinSinglets.Equivalence

/-! Only the sum over a neighborhood of the pair diagonals needs an upper bound. The position and charge weights use the original array. -/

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
open Classical
def price (c : SU2 → ℝ) (K : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ)
    (hc : IsCutoff c) (m : ℕ) (hd : 0 < d) (hh : 0 < h) (j n : ℕ) : ℂ :=
  TargetCenteredSusceptibility.read (K m n) (β' m n) c hc
    (diagonal (K m n) (d / K m n) hd hh j)

theorem patch_iff (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (j : ℕ) (X : RawArray p K F) :
    upper (fun n => (K m n : ℝ)) (remainder X c β' hp hh r j) ↔
      upper (fun n => (K m n : ℝ)) (price c K β' hc m hp hh j) := by
  have e : ∀ᶠ n in atTop, remainder X c β' hp hh r j n = price c K β' hc m hp hh j n := by
    filter_upwards [hz,hr] with n hn hn'
    rw [remainder_read X hc hp hh n hn hn' j, reassemble,price]
  exact ⟨fun a => a.mono (e.mono fun _ h => (congrArg Complex.re h.symm).le),
    fun a => a.mono (e.mono fun _ h => (congrArg Complex.re h).le)⟩

theorem contact (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) :
    (∀ q, centerAt c K β' m q) ↔
      ∀ i ≥ 2, upper (fun n => (K m n : ℝ)) (price c K β' hc m hp hh i) := by
  rw [rem_all hc hp hh hb hk hz hr hv]
  exact forall_congr' fun i => forall_congr' fun _ => patch_iff hc hp hh hz hr i X

end
end TargetThinSinglets

#print axioms TargetThinSinglets.price
#print axioms TargetThinSinglets.patch_iff
#print axioms TargetThinSinglets.contact

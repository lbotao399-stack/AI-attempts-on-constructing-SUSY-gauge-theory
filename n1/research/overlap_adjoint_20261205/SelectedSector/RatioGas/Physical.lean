import RatioGas.Small

/-! Use the support budget for the common physical envelope and hence for the smaller actual square-root prices. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ActualNativeFaceSelectorBall851 Matrix
open RatioSupport (support hit uniform Estimate)
variable {m : ℕ} [NeZero m] {G I : Type} [Fintype G] [DecidableEq G]
  {r H : ℕ} {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {β : ℂ}
  {g σ D c M B T α K : ℝ} (π : G → Site m) (loc : I ↪ G)
variable (s : volume r * allowance σ K r ≤ 1/2)
  (e : Estimate π H r A O j β g loc (α+1) σ D c M B T)

include e s in
theorem common :
    Control (support π H r loc) r
      (fun q => Real.exp (2+8*K) * uniform π loc σ r D c M B T q) α (allowance σ K r) := by
  let p := uniform π loc σ r D c M B T
  have hp : ∀ q, 0 ≤ p q := RatioSupport.uniform_nn π loc
  refine ⟨positive_allowance _ _ _,s,fun q => mul_nonneg (Real.exp_nonneg _) (hp q),?_⟩
  intro z L g
  have h := (e.2 z).2
  have h₀ := h.1.sum_le_tsum L (fun q _ => RatioSupport.hit_nn π loc p hp q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₀.trans h.2.2) (Real.exp_nonneg (2+8*K)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [cost,hit,if_pos (g q hq)]
  dsimp only [p]
  exact le_of_eq (by ring)

include e s in
theorem physical :
    Control (support π H r loc) r
      (fun q => Real.exp (2+8*K)*ratioPrice A O j β g loc q) α (allowance σ K r) := by
  apply Control.reduce _ _ _ (common π loc s e)
  · exact fun q => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  exact fun q => mul_le_mul_of_nonneg_left (e.1 q).1 (Real.exp_nonneg _)

include e s in
theorem charged (ha : 0 ≤ α) :
    Bounds (support π H r loc) r (MayerSeries.charge A O j β g loc K) α (allowance σ K r) 1 :=
  Control.bounds _ _ _ ha _ MayerSeries.nonnegative (fun v => by rw [one_mul]; exact le_rfl)
    zero_le_one (physical π loc s e)

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.common
#print axioms XuGap.RatioGas.physical
#print axioms XuGap.RatioGas.charged

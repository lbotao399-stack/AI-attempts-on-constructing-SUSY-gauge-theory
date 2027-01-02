import SeedAnnulus.Joint

/-! Obtain the carry cap from the clipped physical output and its exponentially weighted truncated row. The same cap covers small, medium and large output plaquettes. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851
  ActualPhysicalRowPointwisePrice851 ActualPhysicalRowsBuild851
  ActualNativeCurvatureChord851 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851
open scoped Matrix
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    (D : Rows F B C K)
open ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851
  ActualNativeOwnerRawReserve851 ActualNativeCoarseReserve851
variable {L u ε δ : ℝ}

structure Caps (L : ℝ) : Prop where
  size : 1 ≤ L
  fine : 0 ≤ X.cd
  noise : 0 ≤ X.κ
  coarse : 0 ≤ X.cdc
  upper : X.cdc ≤ L
  time : 0 < X.t
  primed : 0 ≤ X.tc
  fit : X.tc ≤ 2*X.t
  direct : Real.sqrt X.cdc ≤ L/2
  sum : ∀ p : C, ∀ a : Fin 3,
    ∑ q : C × Fin 3, |X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel) ≤ L/2

variable (h : Caps X L)
omit [Fintype B] [Fintype K] [DecidableEq C] in
include h in
theorem carry_bound (i : CC C) : |carry X.eval i| ≤ L*X.t := by
  have hn := zero_le_one.trans h.size
  have a := evalCarryAbs X h.primed (L/2) (by positivity) h.sum i
  rw [max_eq_right h.direct] at a
  exact a.trans ((mul_le_mul_of_nonneg_left h.fit (half_pos
    (zero_lt_one.trans_le h.size)).le).trans_eq (by ring))

include h in
theorem good_loss (q : C) (small : chord (X.coarseGroup q) ≤ δ)
    (fit : X.t ≤ u) (hu : u ≤ 1) (he : 0 ≤ ε) (Q : Patch X.eval q L u ε) :
    coarseLoss X δ q + |mismatchEnergy X.eval q| + |defectEnergy X.eval q| ≤
      32*L^4*X.t*(u^2+ε) := by
  have ht := h.time.le
  have e := joint X.eval Q h.size (ht.trans fit) hu he ht (carry_bound X h) fit
  have hq : coarseLoss X δ q ≤ 2*L^4*X.t*(u^2+ε) := by
    unfold coarseLoss
    split
    · next a => exact quartic (Real.sqrt_nonneg _) (a.trans h.fit) h.coarse h.upper h.size ht fit hu he
    positivity
  linarith only [e,hq]

include h in
theorem good_anchor (q : C) (small : chord (X.coarseGroup q) ≤ X.tc)
    (fit : X.t ≤ u) (hu : u ≤ 1) (he : 0 ≤ ε) (Q : Patch X.eval q L u ε) :
    -(32*L^4*X.t*(u^2+ε)) ≤
      coarseEnergy X.eval q + mismatchEnergy X.eval q + defectEnergy X.eval q := by
  have e := good_loss X h q (δ := X.tc) small fit hu he Q
  rw [coarseLoss,if_pos small] at e
  rw [coarse_exact X h.coarse q small]
  linarith only [e,neg_abs_le (mismatchEnergy X.eval q),neg_abs_le (defectEnergy X.eval q)]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Caps
#print axioms XuGap.SeedAnnulus.carry_bound
#print axioms XuGap.SeedAnnulus.good_loss
#print axioms XuGap.SeedAnnulus.good_anchor

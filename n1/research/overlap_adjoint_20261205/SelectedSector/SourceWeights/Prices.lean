import SourceWeights.Lift

/-! Charge one occurrence before collapsing its endpoints. The surviving exponential radius pays for all locations of the derivative insertions and the nonconstant direction weights. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {a : Lift n} {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

def cost (N P : ℕ) (ρ : ℝ) := rotation N * moment ρ ((P+1)*N)

include hρ in
theorem cost_nn (N P : ℕ) : 0 ≤ cost N P ρ :=
  mul_nonneg (zero_le_one.trans (rotation_one N)) (moment_nn hρ _)

include ht lt hd proj vel hρ in
theorem rotation_price (fit : a.fits loc y b) (i j : Fin 3) :
    marked N x t (rotation N*D*tau P o y)
      (cost N P ρ * Real.exp (ρ*a.length))
      (fun v => rot (travel (U v) a.start a.route) i j) := by
  have v := transported ht lt hd proj vel fit.2.2 fit.1 i j
  have nn := mul_nonneg (mul_nonneg (zero_le_one.trans (rotation_one N)) hd)
    (tau_nn (P := P) (o := o) (z := y))
  have p := change_rate ht nn (one_le_pow₀ (by simp)) v
  refine p.expand ht nn le_rfl ?_
  rw [← pow_mul,cost,mul_comm _ (rotation N),mul_assoc]
  exact mul_le_mul_of_nonneg_left (absorb hρ (Nat.cast_nonneg _) _)
    (zero_le_one.trans (rotation_one N))

include ht lt hd proj vel hρ in
theorem lift_price (fit : a.fits loc y b) (cut : ℕ) (i j : Fin 3) :
    marked N x t (rotation N*D*tau P o y)
      (cost N P ρ * a.price cut ρ) (fun v => a.value cut i j (U v)) := by
  have nn := mul_nonneg (mul_nonneg (zero_le_one.trans (rotation_one N)) hd)
    (tau_nn (P := P) (o := o) (z := y))
  by_cases h : a.length ≤ cut
  · have v := rotation_price ht lt hd proj vel hρ fit i j
    have c := WindowJets.fixed (K := N) (u := x) a.coeff
      (Real.norm_eq_abs _).le ht (le_refl 0)
    simpa only [Lift.value,Lift.price,Lift.weight,if_pos h,zero_add,mul_left_comm |a.coeff|]
      using c.mul v
  simp only [Lift.value,Lift.price,if_neg h,mul_zero]
  exact WindowJets.fixed 0 (by simp) ht nn

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.cost
#print axioms XuGap.SourceWeights.cost_nn
#print axioms XuGap.SourceWeights.rotation_price
#print axioms XuGap.SourceWeights.lift_price

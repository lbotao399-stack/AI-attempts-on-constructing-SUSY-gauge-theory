import OrderedLinks.Chart

/-! For a derivative of order j through N, the weight at the moving link appears j times. Divide by the Nth power there, keeping the jth power at the chosen output endpoint. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau tau_nn tau_one linkCost)
open HeldChart (link logarithm left speed)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m N P : ℕ} [NeZero m] {t D W : ℝ}
    {x : Site m} {o : ActualNativeFaceSelectorBall851.Site m} {e : Link m}
    {L : List (Link m → E →L[ℝ] (Fin 3 → ℝ))} {V : Config m}
variable (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W)
    (bounds : ∀ A ∈ L, ∀ e, ‖A e‖ ≤ W * tau P o e.1)

include ht lt hw bounds in
theorem component (N : ℕ) (x : Site m) (e : Link m) :
    speed N (0:E) 1 (logCost N L.length * W * tau P o x)
      (fun y => change (P*N) x L t y e) := by
  have a : 0 ≤ tau P o x := tau_nn
  have b : 1 ≤ tau P (anchor x) e.1 := tau_one
  have c := zero_le_one.trans b
  have v := velocity (L := L) (e := e) N ht lt (mul_nonneg (mul_nonneg hw a) c)
    (fun A hA => (bounds A hA e).trans
      ((mul_le_mul_of_nonneg_left (move P o x e.1) hw).trans_eq (mul_assoc _ _ _).symm))
  let f := fun y => t⁻¹ • logarithm (fundamental (word L t y e))
  change speed N (0:E) 1 _ ((tau (P*N) (anchor x) e.1)⁻¹ • f)
  refine ⟨v.1.const_smul (tau (P*N) (anchor x) e.1)⁻¹,fun i lo hi => ?_⟩
  have nz : 0 < tau (P*N) (anchor x) e.1 := zero_lt_one.trans_le tau_one
  have top : (i : WithTop ℕ∞) ≤ N := by exact_mod_cast hi
  rw [iteratedFDeriv_const_smul_apply (v.1.of_le top).contDiffAt,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos nz,inv_mul_le_iff₀ nz]
  refine (v.2 i lo hi).trans ?_
  rw [show tau (P*N) (anchor x) e.1 = tau P (anchor x) e.1 ^ N by rw [tau,tau,pow_mul],
    ← mul_assoc (logCost _ _) (W*_ ) _,← mul_assoc (logCost _ _) W _,mul_pow,one_mul,
    one_mul,mul_comm _ (tau P (anchor x) e.1 ^ i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b hi)
    (pow_nonneg (mul_nonneg (mul_nonneg (log_nn _ _) hw) a) _)

include ht lt hw bounds in
theorem pullback (N : ℕ) (x : Site m) :
    speed N (0:E) 1 (logCost N L.length * W * tau P o x) (change (P*N) x L t) := by
  have a := mul_nonneg (mul_nonneg (log_nn N L.length) hw)
    (show 0 ≤ tau P o x from tau_nn)
  have v := LocalRows.array (N := N) (x := (0:E)) zero_le_one a (change (P*N) x L t)
    (le_refl 1) (fun e => ⟨le_rfl,by rw [zero,Pi.zero_apply,norm_zero]; exact zero_le_one,
      by rw [one_mul]; exact component ht lt hw bounds N x e⟩)
  simpa only [one_mul] using v.motion

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.component
#print axioms XuGap.OrderedLinks.pullback

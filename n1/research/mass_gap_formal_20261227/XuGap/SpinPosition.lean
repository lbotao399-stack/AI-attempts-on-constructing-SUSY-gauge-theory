import XuGap.QuarticPower

/-!
# Exact duality on spacetime and the orbit of a real null direction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

theorem spinRay_span : Submodule.span ℝ (Set.range spinRay) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro k hk
  change k = 0
  by_contra e
  obtain ⟨z,h,_⟩ := pole_exists e
  exact h (Submodule.inner_left_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self (spinLine z))) hk)

theorem phase_slope {a b : ℝ}
    (h : ∀ r : ℝ, Complex.exp ((↑(r*a) : ℂ)*Complex.I) =
      Complex.exp ((↑(r*b) : ℂ)*Complex.I)) : a = b := by
  by_contra ne
  let r := Real.pi/(a-b)
  have e : r*a-r*b = Real.pi := by
    rw [← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have k := Complex.exp_pi_mul_I
  rw [← e,Complex.ofReal_sub,sub_mul,Complex.exp_sub,h,div_self (Complex.exp_ne_zero _)] at k
  norm_num at k

omit [CompleteSpace H] in
theorem LorentzAction.exact_dual (A : LorentzAction J Λ) (g : Λ) (x k : Momentum) :
    ⟪A.position g x,A.onMomenta g k⟫_ℝ = ⟪x,k⟫_ℝ := by
  apply phase_slope
  intro r
  have e := A.dual g (r • x) (splitPosition k)
  rw [map_smul,← scaled_phase,← scaled_phase,joint_split,offsetPhase,offsetPhase,
    real_inner_smul_right,real_inner_smul_right] at e
  exact e

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action)

include B in
theorem SpinKinematics.position_ray (g : Λ) (u : WeylPair) :
    Z.action.position g (spinRay u) = spinRay (B.matrix g u) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨k,rfl⟩ := (Z.action.onMomenta g).surjective w
  rw [Z.action.exact_dual,real_inner_comm k (spinRay u),
    real_inner_comm (Z.action.onMomenta g k) (spinRay _)]
  apply Complex.ofReal_injective
  rw [spinRay_pair,spinRay_pair]
  have e := B.dual g k u (conj u)
  simp only [dottedMap,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_self_apply] at e
  exact e.symm

#print axioms XuGap.spinRay_span
#print axioms XuGap.phase_slope
#print axioms XuGap.LorentzAction.exact_dual
#print axioms XuGap.SpinKinematics.position_ray

end XuGap

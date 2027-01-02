import ChargeWeak
import ChargeVariation
import ChargeProfileDerivative

/-! # A single vacuum two-point estimate controls every compact word -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory}

private theorem charge_axis_bound {r C K : ℝ} {u v : T.H} (hr : 0 < r)
    (hu : ‖u‖^2 ≤ C*r) (hv : ‖u+r • v‖^2 ≤ K*r) :
    ‖v‖^2 ≤ (2*(C+K))/r := by
  have ht : (r*‖v‖)^2 ≤ (‖u+r • v‖+‖u‖)^2 := by
    conv_lhs => rw [← Real.norm_of_nonneg hr.le,← norm_smul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa using norm_sub_le (u+r • v) u) _
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ hr
  nlinarith [sq_nonneg (‖u+r • v‖-‖u‖)]

private theorem charge_spatial_bound
    (J : 𝓢(Space,ℂ) →ₗ[ℂ] T.domain) (f : 𝓢(Space,ℂ)) (v : Space) (hv : v 3 = 0) :
    ‖(J (∂_{v} f):T.H)‖^2 ≤
      (∑ i : Fin 3, ‖(J (∂_{EuclideanSpace.single i.castSucc (1:ℝ)} f):T.H)‖^2) * ‖v‖^2 := by
  have he : (∑ i : Fin 3, v i.castSucc • EuclideanSpace.single i.castSucc (1:ℝ)) = v := by
    have hs := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
    rw [Fin.sum_univ_castSucc] at hs
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,
      show Fin.last 3 = (3:Fin 4) from rfl,hv,zero_smul,add_zero] using hs
  have hn : (∑ i : Fin 3, |v i.castSucc|^2) = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc (n:=3) (f:=fun i => (v i)^2)]
    simp [hv]
  let d (i : Fin 3) := (J (∂_{EuclideanSpace.single i.castSucc (1:ℝ)} f):T.H)
  have hd : (J (∂_{v} f):T.H) = ∑ i : Fin 3, v i.castSucc • d i := by
    conv_lhs => rw [← he,lineDerivOp_left_sum]
    simp only [d,lineDerivOp_left_smul,map_sum,J.map_smul_of_tower,Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
  rw [hd,mul_comm,← hn]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 3 => |v i.castSucc|) (fun i => ‖d i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_smul,Real.norm_eq_abs] using
    (norm_sum_le Finset.univ fun i : Fin 3 => v i.castSucc • d i)

/-- A linear bound on the vacuum quadratic form for every allowed
spatial profile supplies both the charge bound and the variation bound.
The linear bound only needs to hold for the given profile and its three
augmented profiles. -/
theorem charge_increment_bound (J : 𝓢(Space,ℂ) →ₗ[ℂ] T.domain)
    (hJ : ∀ ψ : T.domain, Continuous (fun f => ⟪(ψ:T.H),(J f:T.H)⟫_ℂ))
    (hU : ∀ a f, T.poincare a 1 (J f) = J (chargeShift a f))
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      ‖(J (h R):T.H)‖^2 ≤ C*((R:ℝ)+1)) {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ R in atTop, ∀ a : Space, a 3 = 0 →
      ‖T.poincare a 1 (J (h R)) - (J (h R):T.H)‖^2 ≤ D/((R:ℝ)+1) * ‖a‖^2 := by
  obtain ⟨C,hC,h0⟩ := hb h hh
  choose K hK hk using fun i => hb _ (hh.augment i)
  refine ⟨∑ i : Fin 3, 2*(C+K i), Finset.sum_nonneg fun i _ => by
    have := hK i
    positivity,?_⟩
  filter_upwards [h0,eventually_all.mpr hk] with R hR hR'
  intro a ha
  refine (pow_le_pow_left₀ (norm_nonneg _) (charge_variation J hJ hU (h R) a) 2).trans
    ((charge_spatial_bound J (h R) (-a) (by simp [ha])).trans ?_)
  rw [norm_neg,Finset.sum_div]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hR' i
  rw [chargeAugment,map_add,J.map_smul_of_tower,Submodule.coe_add,
    Submodule.coe_smul_of_tower] at hi
  exact charge_axis_bound (T:=T) (by positivity) hR hi

end
end Paper

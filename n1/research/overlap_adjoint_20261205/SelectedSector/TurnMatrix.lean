import SelectedSector.Turn

/-! Scalar boost matrix elements, at zero rapidity only. The
opposite signs of the two slots are fixed by unitarity. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {γ v : ℝ → H}
variable (B : ℝ → H ≃ₗᵢ[ℂ] H) (h0 : ∀ u, B 0 u = u)
    (hm : ∀ r s u, B (r+s) u = B r (B s u))

include h0 hm

theorem turn_back (t : ℝ) (x y : H) : ⟪x,B (-t) y⟫_ℂ = ⟪B t x,y⟫_ℂ := by
  rw [← (B t).inner_map_map x (B (-t) y),←hm,add_neg_cancel,h0]

theorem turn_symmetric
    (h : ∀ x y, HasDerivAt (fun t : ℝ => ⟪γ x,B t (γ y)⟫_ℂ)
      (Complex.I * ⟪γ x,v y⟫_ℂ) 0) (x y : ℝ) :
    ⟪v x,γ y⟫_ℂ = ⟪γ x,v y⟫_ℂ := by
  have ha : HasDerivAt (fun t : ℝ => ⟪γ y,B (0-t) (γ x)⟫_ℂ)
      (-(Complex.I * ⟪γ y,v x⟫_ℂ)) (0:ℝ) := by
    apply HasDerivAt.comp_const_sub (f:=fun t : ℝ => ⟪γ y,B t (γ x)⟫_ℂ)
    simpa only [sub_self] using h y x
  simp only [zero_sub] at ha
  have hb := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ha
  change HasDerivAt (fun t : ℝ => conj ⟪γ y,B (-t) (γ x)⟫_ℂ)
    (conj (-(Complex.I * ⟪γ y,v x⟫_ℂ))) 0 at hb
  simp only [turn_back B h0 hm,inner_conj_symm,map_neg,map_mul,
    Complex.conj_I,neg_mul,neg_neg] at hb
  exact mul_left_cancel₀ Complex.I_ne_zero (hb.unique (h x y))

theorem turn_invariant (u : H)
    (h : ∀ s, HasDerivAt (fun t : ℝ => ⟪B s u,B t u⟫_ℂ) 0 0) (r : ℝ) : B r u = u := by
  let f := fun t : ℝ => ⟪u,B t u⟫_ℂ
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hh : HasDerivAt (fun t : ℝ => ⟪B (-s) u,B (t-s) u⟫_ℂ) 0 s := by
      apply HasDerivAt.comp_sub_const (f:=fun t : ℝ => ⟪B (-s) u,B t u⟫_ℂ)
      simpa only [sub_self] using h (-s)
    refine hh.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change ⟪u,B t u⟫_ℂ = ⟪B (-s) u,B (t-s) u⟫_ℂ
    rw [←(B s).inner_map_map (B (-s) u) (B (t-s) u),←hm,←hm,add_neg_cancel,h0,
      add_sub_cancel]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) r 0
  change ⟪u,B r u⟫_ℂ = ⟪u,B 0 u⟫_ℂ at he
  rw [h0] at he
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [@norm_sub_sq ℂ _ _ _ _,he,inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
  ring

#print axioms XuGap.SelectedSector.turn_back
#print axioms XuGap.SelectedSector.turn_symmetric
#print axioms XuGap.SelectedSector.turn_invariant
end XuGap.SelectedSector

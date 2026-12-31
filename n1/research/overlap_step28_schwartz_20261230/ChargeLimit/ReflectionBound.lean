import ChargeLimit.CenterReflection

/-! The reflected-square inequality in the strictly ordered
Euclidean convention. The bound is deduced from Wightman data. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Ordered
open Physical Tubes
variable {D : Data} {T : QuantumTheory}

lemma square_identity (V : Kinematics T) (f g : Test) :
    vacuumNumber V (squareWord f g) =
      (‖(vec V (twoWord f g) : T.H)‖^2:ℂ) := by
  let Ω := vacuum V
  let A := T.field (.bilinear false) f * T.field (.bilinear true) g
  have he := (field_adj V (.bilinear false) f).mul (field_adj V (.bilinear true) g)
  rw [bilinear_dagger,bilinear_dagger,Bool.not_false,Bool.not_true] at he
  have hh := he.symm Ω (A Ω)
  change ⟪(A Ω:T.H),(A Ω:T.H)⟫_ℂ = _ at hh
  rw [inner_self_eq_norm_sq_to_K] at hh
  exact hh.symm

lemma WightmanData.square_positive (p : WightmanData D) (f g : Test) :
    ‖D.moment (twoWord f g)‖ ^ 2 ≤ (D.moment (squareWord f g)).re := by
  let V := kinBase p.baseModel
  rw [← p.number V,square_identity]
  have hh := norm_inner_le_norm (𝕜:=ℂ) p.model.vacuum (vec V (twoWord f g) : p.model.H)
  rw [(p.wightman p.energy).vacuum_unit,one_mul] at hh
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

theorem WightmanData.reflection_bound (p : WightmanData D) {f g : Test}
    (h : PairOrder f g) {t : ℝ} (ht : Gap t f) :
    ‖D.euclideanPair f g‖ ^ 2 ≤ (D.reflectedSquare t f g).re := by
  have h₂ := ordered_limit p pair_factor h.compact2 h.ordered2
  have h₄ := ordered_limit p square_factor (h.compact4 t) (h.ordered4 ht)
  refine le_of_tendsto_of_tendsto (h₂.norm.pow 2) (Complex.continuous_re.continuousAt.tendsto.comp h₄) ?_
  filter_upwards with n
  change ‖D.moment (cutWord pairLabels h.compact2 n)‖ ^ 2 ≤
    (D.moment (cutWord squareLabels (h.compact4 t) n)).re
  have hs := p.center_square h (t/2) n
  rw [show 2*(t/2) = t by ring] at hs
  rw [p.center_pair h (t/2) n,hs]
  exact p.square_positive _ _

end ChargeLimit.Ordered

import ChargeLimit.OptField

/-! Plaquette limits on each converging secant subfilter for both the action and the logarithm. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {f g : ℝ → SU2} {X Y : Mat} {v w : Vec}

variable {c : SU2 → ℝ} (K : Force.Collar c)

theorem norm_limit (h : Flow l f v) :
    Tendsto (fun t => Force.chord (f t)^2 / t^2) l (𝓝 (Tree.lengthSq v / 4)) := by
  have he := (show Tendsto (secant f) l _ from h).norm.pow 2
  rw [Tree.norm_sq] at he
  exact he.congr' (Eventually.of_forall fun t => by
    rw [secant,norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,inv_mul_eq_div]
    rfl)

theorem face_limit (h : Flow l f v) :
    Tendsto (fun t => Force.energy (f t) / t^2) l (𝓝 (Tree.lengthSq v / 8)) := by
  have he := (norm_limit h).div_const 2
  rw [show Tree.lengthSq v / 4 / 2 = Tree.lengthSq v / 8 by ring] at he
  exact he.congr' (Eventually.of_forall fun t => by rw [← Force.energy_eq]; ring)

theorem trace_limit (h : Flow l f v) (ha : Approach l) :
    Tendsto (fun t => Force.tr (f t)) l (𝓝 2) := by
  have he := (Complex.continuous_re.comp
    (Continuous.matrix_trace (continuous_id (X:=Mat)))).continuousAt (x:=1) |>.tendsto.comp
    (h.base ha)
  simpa [Function.comp_def,Force.tr] using he

theorem logarithm (h : Flow l f v) (ha : Approach l) (β : ℝ) :
    Tendsto (fun t =>
      (Tree.logFace K β 2 - Tree.logFace K β (Force.tr (f t))) / t^2)
      l (𝓝 ((β/2 + Tree.shift K) * (Tree.lengthSq v / 4))) := by
  have ht := (continuousAt_dslope_same.mpr (Tree.log_deriv K β).differentiableAt).tendsto.comp
    (trace_limit h ha)
  rw [dslope_same,(Tree.log_deriv K β).deriv] at ht
  refine (ht.mul (norm_limit h)).congr' (Eventually.of_forall fun t => ?_)
  have he := sub_smul_dslope (Tree.logFace K β) 2 (Force.tr (f t))
  have hc : Force.chord (f t)^2 = 2 - Force.tr (f t) := by
    rw [← Force.energy_eq,Force.energy]; ring
  rw [smul_eq_mul] at he
  simp only [Function.comp_apply,hc]
  rw [← mul_div_assoc,← neg_sub (Force.tr (f t)),mul_neg,mul_comm,he,neg_sub]

end ChargeLimit.Optimum

import ChargeLimit.OptSlope

/-! A secant cluster value is a physical Lie velocity, without a differentiable selection. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec gen Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {f g : ℝ → SU2} {X Y : Mat} {v w : Vec}

lemma det_two (X : Mat) (t : ℝ) :
    (1 + t • X).det = 1 + (t:ℂ) * (trace X + t * X.det) := by
  simp [det_fin_two,trace_fin_two,Complex.real_smul]
  ring

lemma trace_secant (f : ℝ → SU2) {t : ℝ} (ht : t ≠ 0) :
    trace (secant f t) = -(t:ℂ) * (secant f t).det := by
  have he := det_two (secant f t) t
  have hs : 1 + t • secant f t = (f t).val := by
    rw [secant,smul_inv_smul₀ ht,add_comm,sub_add_cancel]
  rw [hs,(mem_specialUnitaryGroup_iff.mp (f t).property).2,eq_comm,
    add_eq_left] at he
  rw [neg_mul,eq_neg_iff_add_eq_zero]
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast ht)

variable [l.NeBot]

theorem Slope.traceless (h : Slope l f X) (ha : Approach l) :
    trace X = 0 := by
  change Tendsto (secant f) l (𝓝 X) at h
  have ht := (continuous_id (X:=Mat)).matrix_trace.continuousAt.tendsto.comp h
  have hd := (continuous_id (X:=Mat)).matrix_det.continuousAt.tendsto.comp h
  have he := ha.zero.ofReal.neg.mul hd
  simp only [Complex.ofReal_zero,neg_zero,zero_mul] at he
  exact tendsto_nhds_unique ht (he.congr' (ha.ne.mono fun t h => (trace_secant f h).symm))

theorem Slope.skew (h : Slope l f X) (ha : Approach l) :
    star X = -X := by
  have he := h.product h.inverse ha
  have he' : X + star X = 0 := by
    apply tendsto_nhds_unique he
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
    simp [secant]
  exact eq_neg_of_add_eq_zero_right he'

theorem Slope.recover (h : Slope l f X) (ha : Approach l) :
    Tree.gen (Tree.coordinates X) = X := Tree.reconstruct (h.skew ha) (h.traceless ha)

end ChargeLimit.Optimum

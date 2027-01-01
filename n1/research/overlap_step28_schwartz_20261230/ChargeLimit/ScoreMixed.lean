import ChargeLimit.ScoreTrace

/-! Mixed variation of an actual Wilson plaquette, at any zero-curvature base. Only continuity of the inserted velocity is required. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

lemma pair_gen (v w : Vec) :
    realTrace (star (gen v) * gen w) = (∑ a, v a * w a) / 2 := by
  rw [skew,neg_mul,realTrace_apply,trace_neg]
  conv_lhs =>
    enter [1,1,1,1]
    rw [gen]
  simp only [Finset.sum_mul,smul_mul_assoc,trace_sum,trace_smul,smul_eq_mul,recover]
  rw [Finset.sum_div,← Finset.sum_neg_distrib,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [Complex.mul_re,Complex.mul_im]
  ring

lemma product_at_zero {F G : ℝ → Mat} {X : Mat} (h : HasDerivAt F X 0) (hz : F 0 = 0)
    (k : ContinuousAt G 0) : HasDerivAt (fun t => F t * G t) (X * G 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h.tendsto_slope.mul (k.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  exact Eventually.of_forall fun t => by
    simp only [slope_def_module,hz,zero_mul,sub_zero,smul_mul_assoc]

theorem mixed {F : ℝ → ℝ → SU2} {X : ℝ → Mat}
    (h : Path (fun t => F t 0) v) (k : Path (F 0) w)
    (hd : ∀ t, HasDerivAt (fun s => (F t s).val) (X t) 0) (hc : ContinuousAt X 0) :
    HasDerivAt (fun t => _root_.deriv (fun s => Force.tr (F t s)) 0)
      (-(∑ a, v a * w a) / 2) 0 := by
  have he := product_at_zero (h.matrix.sub_const (1:Mat)).star
    (by simp [h.initial]) hc
  have hu := (realTrace.hasFDerivAt.comp_hasDerivAt _ he).neg
  rw [(hd 0).unique k.matrix,pair_gen,← neg_div] at hu
  simp_rw [fun t => displace (hd t)]
  exact hu

end ChargeLimit.Tree

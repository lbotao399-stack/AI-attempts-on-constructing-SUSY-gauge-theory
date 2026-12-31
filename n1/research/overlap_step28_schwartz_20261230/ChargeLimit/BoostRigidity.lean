import ChargeLimit.WedgeUniqueness
import ChargeLimit.JostPeriod

/-! Constancy on the quarter-turn configurations determines the
entire vector by tube uniqueness, distributional boundary values and
cyclicity. The approximation at zero then removes the smoothing. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology InnerProductSpace Real
namespace ChargeLimit.Wedge
open Physical Ordered Tubes
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ}

lemma reading_ext {x y : T.H} (he : ∀ w, reading W x w = reading W y w) : x = y := by
  apply W.cyclic.eq_of_inner_left ℂ
  intro u hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    rw [← product_word]
    exact he w
  | zero => rw [inner_zero_right,inner_zero_right]
  | add _ _ _ _ hu hv => rw [inner_add_right,inner_add_right,hu,hv]
  | smul z _ _ hu => rw [inner_smul_right,inner_smul_right,hu]

lemma tuple_agree (hs : SpectrumCondition T) {x y : Vacua.Fixed W}
    (l : Fin k → Paper.Field)
    (he : ∀ v ∈ region k true, amplitude W x l (turn true v) = amplitude W y l (turn true v))
    (f : Fin k → Test) : reading W x (tuple l f) = reading W y (tuple l f) := by
  have hu := unique (amplitude_analytic W hs x l) (amplitude_analytic W hs y l) he
  refine tendsto_nhds_unique_of_eventuallyEq ((amplitude_boundary W hs x l).2 f)
    ((amplitude_boundary W hs y l).2 f) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply integral_congr_ae
  filter_upwards with v
  rw [hu (shifted_inside hε v)]

theorem amplitude_injective (hs : SpectrumCondition T) {x y : Vacua.Fixed W}
    (he : ∀ {n} (l : Fin n → Paper.Field) v, v ∈ region n true →
      amplitude W x l (turn true v) = amplitude W y l (turn true v)) : x = y := by
  apply Subtype.ext
  apply reading_ext W
  intro w
  have hh := tuple_agree W hs (x:=x) (y:=y) _ (he (fun i => (w.get i).1))
    (fun i => (w.get i).2)
  simpa only [tuple,Prod.mk.eta,List.ofFn_get] using hh

variable (x : Vacua.Fixed W)

theorem gamma_constant (hs : SpectrumCondition T) {a : ℝ} (ha : a ≠ 0) (u v : ℂ) :
    gamma W a x u = gamma W a x v := by
  apply amplitude_injective W hs
  exact fun l _ hy => turn_constant W x hs ha hy l u v

theorem boost_fixed (hs : SpectrumCondition T) (t : ℝ) : T.poincare 0 (boost t) x = x := by
  let L := T.poincare 0 (boost t)
  have hi (n : ℕ) : L (gamma W (node n)⁻¹ x 0) = gamma W (node n)⁻¹ x 0 := by
    have h := gamma_constant W x hs (inv_ne_zero (node_pos n).ne') (0 + ((-t:ℝ):ℂ)) 0
    rw [gamma_shift W (inv_ne_zero (node_pos n).ne')] at h
    have hh := congrArg Subtype.val h
    rw [travel_apply,neg_neg] at hh
    exact hh
  have hc := (L.continuous.tendsto _).comp (gamma_limit W x)
  have he := tendsto_nhds_unique_of_eventuallyEq hc (gamma_limit W x)
    (Eventually.of_forall hi)
  have hp : (Real.sqrt π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [← Complex.coe_smul,map_smul] at he
  exact smul_right_injective _ hp he

end ChargeLimit.Wedge

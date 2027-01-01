import ChargeLimit.ScoreLog

/-! The derivative of a complete positive Wilson factor. The term differentiating the collar coefficient vanishes by the flat trace derivative. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

lemma multiplier_cont (β : ℝ) : ContinuousAt (multiplier K β) 2 :=
  continuousAt_const.add ((K.dd 2).continuousAt.div (K.d 2).continuousAt (top K).ne')

lemma flat_trace (h : Tangent u D) (p : Force.Face N) : Force.tr (Force.loop p (u 0)) = 2 := by
  simp [h.cold,Force.loop,plaquette,Force.tr]

lemma zero_product {f g : ℝ → ℝ} {z : ℝ} (hf : HasDerivAt f z 0) (hz : f 0 = 0)
    (hg : ContinuousAt g 0) : HasDerivAt (fun t => f t * g t) (z * g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hf.tendsto_slope.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  exact Eventually.of_forall fun t => by
    simp only [slope_def_module,hz,zero_mul,sub_zero,smul_eq_mul,mul_assoc]

theorem Tangent.term (h : Tangent u D) (β : ℝ) (r : Bool) (e : Edge N)
    (a : Fin 3) (p : Force.Face N) :
    HasDerivAt (fun t => Tree.term K β r e a p (u t))
      ((-(∑ b, flux D p b * flux (pulse (spot r e) a) p b) / 2) * (β/2 + shift K)) 0 := by
  have hf : ContinuousAt (multiplier K β) (Force.tr (Force.loop p (u 0))) :=
    (flat_trace h p).symm ▸ multiplier_cont K β
  have hg : ContinuousAt (fun t => multiplier K β (Force.tr (Force.loop p (u t)))) 0 :=
    hf.tendsto.comp (((Force.trace_cont p).tendsto (u 0)).comp h.cont.tendsto)
  have he := zero_product (h.strike r e a p) (by rw [h.cold,cold_strike]) hg
  rw [flat_trace h] at he
  exact he

end ChargeLimit.Tree

import ChargeLimit.LeafSample

/-! A differentiated clover times a continuous letter. No derivative of the moving letter is needed at flat field. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Adapter (Colors contracted)
def measured (D : Links (N*2)) (x : Sites N) : Colors :=
  fun i j a => sample (curl (D a)) i j x

lemma cold_color (a : Fin 3) : Clover.color 1 a = 0 := by
  fin_cases a <;> simp [Clover.color,pauli,trace_fin_two]

lemma cold_physical (x : Sites N) : Adapter.physical 1 x = 0 := by
  funext i j a
  simp [Adapter.physical,Clover.strength,Clover.curvature,Clover.loop,Clover.link,cold_color]

lemma cold_contraction (h : Tangent u D) (x : Sites N) (α r : Fin 4) (a : Fin 3) :
    contracted (Adapter.physical (u 0) x) α r a = 0 := by
  rw [h.cold,cold_physical]
  simp [contracted]

theorem Tangent.contraction (h : Tangent u D) (x : Sites N) (α r : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => contracted (Adapter.physical (u t) x) α r a)
      (contracted (measured D x) α r a) 0 :=
  HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h.physical x i j a).mul_const _

lemma first_product {f g : ℝ → ℂ} {z : ℂ} (hf : HasDerivAt f z 0) (hz : f 0 = 0)
    (hg : ContinuousAt g 0) : HasDerivAt (fun t => f t * g t) (z * g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hf.tendsto_slope.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  exact Eventually.of_forall fun t => by
    simp only [slope_def_module,hz,zero_mul,sub_zero,Complex.real_smul,mul_assoc]

end ChargeLimit.Tree

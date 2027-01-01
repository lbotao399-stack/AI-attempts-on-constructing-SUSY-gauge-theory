import ChargeLimit.TreeVelocity
import ChargeLimit.ForceTrace

/-! The first trace derivative along any unitary path can be paired with the displacement from the identity. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

def realTrace : Mat →L[ℝ] ℝ :=
  Complex.reCLM.comp (traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap

lemma realTrace_apply (X : Mat) : realTrace X = (trace X).re := rfl

lemma trace_star (X : Mat) : realTrace (star X) = realTrace X := by
  change (trace Xᴴ).re = (trace X).re
  rw [trace_conjTranspose,Complex.star_def,Complex.conj_re]

lemma orthogonal {X : Mat} (h : HasDerivAt (fun s => (f s).val) X 0) :
    realTrace (star (f 0).val * X) = 0 := by
  have he : HasDerivAt (fun t => star (f t).val * (f t).val)
      (star X * (f 0).val + star (f 0).val * X) 0 := h.star.mul h
  have hc : (fun t => star (f t).val * (f t).val) = fun _ => 1 := funext fun t =>
    mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp (f t).property).1
  rw [hc] at he
  have ht := congrArg realTrace (he.unique (hasDerivAt_const (0:ℝ) (1:Mat)))
  rw [map_add,map_zero,← trace_star (star X * _),star_mul,star_star] at ht
  linarith only [ht]

theorem displace {X : Mat} (h : HasDerivAt (fun s => (f s).val) X 0) :
    _root_.deriv (fun s => Force.tr (f s)) 0 =
      -realTrace (star ((f 0).val-1)*X) := by
  have ht : HasDerivAt (fun s => Force.tr (f s)) (realTrace X) 0 :=
    realTrace.hasFDerivAt.comp_hasDerivAt _ h
  rw [ht.deriv,star_sub,star_one,sub_mul,one_mul,map_sub,orthogonal h,zero_sub,neg_neg]

end ChargeLimit.Tree

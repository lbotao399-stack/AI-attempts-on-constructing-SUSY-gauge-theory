import ChargeLimit.TreeTrace
import ChargeLimit.ForceCollar
import Mathlib.Analysis.Calculus.DSlope

/-! The exact logarithmic slope of the article cutoff, with no flat-collar hypothesis. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

variable {c : SU2 → ℝ} (K : Force.Collar c)

def shift := _root_.deriv K.k 2 / K.k 2
def factor (β : ℝ) := 1 + 2 * shift K / β
def logFace (β s : ℝ) := β/2 * s + Real.log (K.k s)

lemma top : 0 < K.k 2 := by
  have hp := K.valid.one
  rw [K.eq] at hp
  simpa [Force.tr] using hp

theorem log_deriv (β : ℝ) : HasDerivAt (logFace K β) (β/2 + shift K) 2 := by
  have hl : HasDerivAt (fun s : ℝ => β/2 * s) (β/2) 2 := by
    simpa using (hasDerivAt_id' (2:ℝ)).const_mul (β/2)
  exact hl.add ((K.d 2).log (top K).ne')

theorem trace_limit (h : Path f v) :
    Tendsto (fun t => Force.tr (f t)) (𝓝[≠] 0) (𝓝 2) := by
  have ht := (Complex.continuous_re.comp
    (Continuous.matrix_trace (continuous_id (X:=Mat)))).continuousAt
    (x:=(f 0).val) |>.tendsto.comp
      (h.matrix.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
  simpa [Function.comp_def,h.initial,Force.tr] using ht

theorem cost_face (h : Path f v) (β : ℝ) :
    Tendsto (fun t => (logFace K β 2 - logFace K β (Force.tr (f t))) / t^2)
      (𝓝[≠] 0) (𝓝 ((β/2 + shift K) * (lengthSq v / 4))) := by
  have ht := (continuousAt_dslope_same.mpr (log_deriv K β).differentiableAt).tendsto.comp
    (trace_limit h)
  rw [dslope_same,(log_deriv K β).deriv] at ht
  refine (ht.mul (gap h)).congr' (Eventually.of_forall fun t => ?_)
  have he := sub_smul_dslope (logFace K β) 2 (Force.tr (f t))
  rw [smul_eq_mul] at he
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,← neg_sub (Force.tr (f t)),mul_neg,mul_comm,he,neg_sub]

end ChargeLimit.Tree

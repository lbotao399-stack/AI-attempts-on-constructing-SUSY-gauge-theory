import ChargeLimit.FreeGramSmear
import ChargeLimit.FreeGramOrder

/-! Reflection in both coordinates followed by interchange preserves the product volume. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

def flip (p : Space × Space) := (theta p.2,theta p.1)

lemma flip_integral (f : Space × Space → ℂ) : (∫ p, f (flip p)) = ∫ p, f p := by
  have hm := theta.measurePreserving
  have he := theta.toHomeomorph.measurableEmbedding
  rw [Measure.volume_eq_prod Space Space]
  exact (integral_prod_swap (μ:=volume) (ν:=volume)
    (fun p => f (Prod.map theta theta p))).trans ((hm.prod hm).integral_comp (he.prodMap he) f)

lemma flip_weight (g : Test) (p : Space × Space) :
    Free.weight g (flip p) = star (Free.weight g p) := by
  simp [Free.weight,flip,reflect_apply,mul_comm]

lemma flip_sep (p : Space × Space) :
    Born.sep (flip p) = -theta (Born.sep p) := by
  change theta p.1 - theta p.2 = -theta (p.2-p.1)
  rw [map_sub,neg_sub]

theorem hermitian (g : Test) : (smear g).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [smear,Matrix.of_apply,Complex.star_def,← integral_conj]
  symm
  rw [← flip_integral]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [flip_weight,flip_sep,order,Complex.star_def,map_mul]

end ChargeLimit.FreeGram

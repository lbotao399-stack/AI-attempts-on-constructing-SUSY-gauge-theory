import ChargeLimit.FreeGramMirror
import ChargeLimit.CubeRegulator

/-! Contracting any one component of T with its own gamma matrix already gives γ(F)λ. The T output has the opposite chirality. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {Z : Normalizer}

def out (α : Fin 4) := !side α
def factorT (Z : Normalizer) (α : Fin 4) := scaleT (out α) Z

def contractRow (v : Row) (x : Cube.Input → E) : E := ∑ a, v a • x a

lemma coeff_trace (μ α : Fin 4) (a : Cube.Input) :
    (∑ k, gamma μ α (idx (out α) k) * full (out α) (T (out α)) (μ,k) a) =
      word (unitSpin α) a := by
  obtain ⟨d,b⟩ := a
  simp only [full,Matrix.smul_apply,pack_apply,smul_eq_mul,
    mul_left_comm (gamma μ α _),← Finset.mul_sum]
  rw [short_sum ((T_current (out α)).chiral _ _ _),gamma_T,word_unit,wedge,
    if_neg (ne_of_lt d.property),proj,Matrix.diagonal_mul,mask,out,Bool.not_not,
    if_pos rfl,one_mul]
  rfl

theorem one_trace (μ α : Fin 4) (x : Cube.Input → E) :
    (∑ k, gamma μ α (idx (out α) k) • act (full (out α) (T (out α))) x (μ,k)) =
      contractRow (word (unitSpin α)) x := by
  simp only [act,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,coeff_trace,contractRow]

theorem normalize (h : Equivariant Z) (α : Fin 4) (x : Cube.Input → E) :
    contractRow (word (unitSpin α)) (act Z x) =
      factorT Z α • contractRow (word (unitSpin α)) x := by
  have ht : full (out α) (T (out α)) * Z = factorT Z α • full (out α) (T (out α)) := by
    rw [full,Matrix.smul_mul,h.second,smul_comm]
    rfl
  rw [← one_trace 0,← one_trace 0,act_mul,ht,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm]
  simp only [act,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem mirror_normalize (h : Equivariant Z) (α : Fin 4) (x : Cube.Input → E) :
    contractRow (mirrorRow (unitSpin α)) (act Z x) =
      scaleT (side α) Z • contractRow (mirrorRow (unitSpin α)) x := by
  have hm (y : Cube.Input → E) : contractRow (mirrorRow (unitSpin α)) y =
      parity α • contractRow (word (unitSpin (mate α))) y := by
    simp only [contractRow,mirror_unit,mul_smul,Finset.smul_sum]
  rw [hm,hm,normalize h,factorT,out,mate_side,Bool.not_not,smul_comm]

end ChargeLimit.FreeGram

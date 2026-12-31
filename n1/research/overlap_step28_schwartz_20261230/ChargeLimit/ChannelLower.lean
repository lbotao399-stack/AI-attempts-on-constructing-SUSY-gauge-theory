import ChargeLimit.CubeProject

/-! A curvature–spinor row without a derivative lifts to a pure gamma trace. This classifies the lower reading without enumerating the double cover. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

abbrev Bare := Fin 4 → Fin 4 → Mat

structure Lowest (c : Bool) (X : Bare) : Prop where
  skew : ∀ r s, X s r = - X r s
  chiral : ∀ r s, proj c * X r s = X r s
  move : ∀ i j : Fin 4, i < j → ∀ r s,
    turn i j * X r s =
      (sign i r * sign i s) • (X (Equiv.swap i j r) (Equiv.swap i j s) * turn i j)

variable {X : Bare}

def raise (X : Bare) : Kernel := fun μ r s => gamma μ * X r s

theorem Lowest.current (h : Lowest c X) : Current (!c) (raise X) := by
  constructor
  · intro μ r s
    rw [raise,raise,h.skew r s,Matrix.mul_neg]
  · intro μ r s
    rw [raise,← Matrix.mul_assoc,proj_slide,Bool.not_not,Matrix.mul_assoc,h.chiral]
  intro i j hij μ r s
  rw [raise,raise,← Matrix.mul_assoc,turn_gamma hij.ne,
    Matrix.smul_mul,Matrix.mul_assoc,h.move i j hij,Matrix.mul_smul,
    smul_smul,mul_comm (sign i μ),orient,Matrix.mul_assoc]

lemma pure (X : Bare) : project (raise X) = raise X := by
  funext μ r s
  simp only [project,contracted,raise,cancel,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,Matrix.mul_smul,smul_smul]
  norm_num

theorem Lowest.classify (h : Lowest c X) :
    X = right (!c) (raise X) • wedge c := by
  have he := h.current.pure_trace (pure _)
  funext r s
  have hp := congrArg (fun K : Kernel => gamma 0 * K 0 r s) he
  simpa only [raise,cancel,Pi.smul_apply,Matrix.mul_smul,gamma_T,Bool.not_not] using hp

lemma raise_wedge (c : Bool) : raise (wedge c) = T (!c) := by
  funext μ r s
  simpa only [raise,Bool.not_not] using gamma_wedge (!c) μ r s

lemma raise_injective : Function.Injective raise := by
  intro X Y h
  funext r s
  have e := congrArg (fun K : Kernel => gamma 0 * K 0 r s) h
  simpa only [raise,cancel] using e

end ChargeLimit.Channel

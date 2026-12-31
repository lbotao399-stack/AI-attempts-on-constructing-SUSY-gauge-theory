import ChargeLimit.CrossJet
import ChargeLimit.CenterInsert
import ChargeLimit.TailSwap

/-! A charged deletion costs exactly one right derivative because C
has one entry of modulus one in each column. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Center (delta)
open Contact (C)
open Tail (partner)

lemma column (q p : Component N) :
    ‖C N p q‖ = ‖(1 : FieldOp N) (partner q) p‖ := by
  rw [Center.skew q,norm_neg]
  simpa only [Matrix.mul_one] using Tail.charged_norm (1 : FieldOp N) q p

lemma delta_one (q : Component N) (X : Grassmann N) :
    delta q X = C N (partner q) q • Paper.deriv (partner q) X := by
  rw [Center.delta_eq,Finset.sum_eq_single (partner q)]
  · intro p _ hp
    have hz := column q p
    rw [Matrix.one_apply_ne hp.symm,norm_zero,norm_eq_zero] at hz
    rw [hz,zero_smul]
  simp

lemma deletion (q : Component N) (h : ∀ p, Cover (Paper.deriv p X) b ρ) :
    Cover (delta q X) b ρ := by
  rw [delta_one]
  have v := (h (partner q)).smul (C N (partner q) q)
  rwa [column,Matrix.one_apply_eq,norm_one,one_mul] at v

lemma Jet.delta (h : Jet ρ d X b) (q : Component N) :
    Cover (Center.delta q X) (d*b) ρ := deletion q h.first

lemma Jet.double (h : Jet ρ d X b) (p q : Component N) :
    Cover (Center.delta q (Paper.deriv p X)) (d^2*b) ρ := deletion q (h.second p)

end ChargeLimit.Cross

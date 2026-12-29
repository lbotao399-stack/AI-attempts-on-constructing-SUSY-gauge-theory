import XuGap.WardDrift
import XuGap.WardJetAction

/-! # Direct gauge jet on the finite skew Majorana matrix -/

noncomputable section
open Finset
open scoped Matrix BigOperators
namespace XuGap.Measured

variable {I : Type} {J E : Type*} [Fintype I] [DecidableEq I] {C b : Matrix I I ℂ}

theorem response_skew (hc : Cᵀ = -C) (hi : -C * C = 1) (hb : (C * b)ᵀ = -(C * b)) :
    (b * (-C))ᵀ = -(b * (-C)) := by
  have e := halfSpin_charge hc hi hb
  rw [halfSpin_diff hb] at e
  rw [Matrix.transpose_mul,Matrix.transpose_neg,hc,neg_neg,← e,
    ← Matrix.mul_assoc,mul_neg,← neg_mul C (C * b),← Matrix.mul_assoc,hi,one_mul,
    mul_neg,neg_neg]

theorem response_pair (hc : Cᵀ = -C) (hi : -C * C = 1) (hb : (C * b)ᵀ = -(C * b))
    (f g : I → ℂ) :
    chargePair C (f ᵥ* b) g = -chargePair C (g ᵥ* b) f := by
  rw [chargePair_inverse hc,chargePair_inverse hc,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul]
  exact chargePair_skew (response_skew hc hi hb) g f

variable [AddCommGroup E] [Module ℂ E] (P : Frame ℂ (I → ℂ) E)

def spinMatrix (C b : Matrix I I ℂ) : E →ₗ[ℂ] E :=
  P.rotation (univ : Finset (I × I)) (fun e => halfSpin C b e.1 e.2)
    (fun e => axis e.1) (fun e => axis e.2)

theorem spin_drift (hp : P.k = chargePair C)
    (hc : Cᵀ = -C) (hi : -C * C = 1) (hb : (C * b)ᵀ = -(C * b)) (f : I → ℂ) :
    P.drift (univ : Finset (I × I)) (fun e => halfSpin C b e.1 e.2)
      (fun e => axis e.1) (fun e => axis e.2) f = f ᵥ* b := by
  unfold Frame.drift
  rw [hp]
  exact matrix_drift hc hi hb f

theorem full_gauge_action (h : P.Linear) (hp : P.k = chargePair C)
    (hc : Cᵀ = -C) (hi : -C * C = 1) (hb : (C * b)ᵀ = -(C * b))
    (f r : J → I → ℂ) (n : J → J → ℂ) (df dr : J → I → ℂ) (dn : J → J → ℂ)
    (force : ℂ) (x : Jet E) (l : List J) :
    Frame.gaugeJet force (spinMatrix P C b) (P.jetPacket f r n df dr dn l x) =
      packet (P.entry f r) (P.joint f r n) l (Frame.gaugeJet force (spinMatrix P C b) x) +
      shuffle (packet (P.entry f r) (P.joint f r n))
        (variation (P.entry df (fun i => dr i + f i ᵥ* b))
          (P.gaugePair f r df (fun i => f i ᵥ* b) dn) (Jet.value x)) l :=
  P.jet_action f r n df dr dn h force univ (fun e : I × I => halfSpin C b e.1 e.2)
    (fun e => axis e.1) (fun e => axis e.2) (fun i => f i ᵥ* b)
    (fun _ => spin_drift P hp hc hi hb _) x l

#print axioms XuGap.Measured.response_skew
#print axioms XuGap.Measured.response_pair
#print axioms XuGap.Measured.spinMatrix
#print axioms XuGap.Measured.spin_drift
#print axioms XuGap.Measured.full_gauge_action

end XuGap.Measured

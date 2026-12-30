import Recon.Proof.FlowDeriv

/-! # `BoostTranslation`: at a fixed boost, both sides are flows with one derivative on the frame -/

noncomputable section

open scoped InnerProductSpace Topology

namespace Recon
namespace FD

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The flow `W` seen after a fixed isometry. -/
def conj (W B : Flow H) (t : ℝ) : Flow H where
  u x := (B.u (-t)).trans ((W.u x).trans (B.u t))
  add x y v := by simp only [LinearIsometryEquiv.trans_apply, neg_u, W.add]
  cont v := (B.u t).continuous.comp (W.cont _)

/-- The product of two flows that commute, with speeds `a` and `b`. -/
def both (T Y : Flow H) (h : ∀ s t v, T.u s (Y.u t v) = Y.u t (T.u s v)) (a b : ℝ) : Flow H where
  u x := (Y.u (b * x)).trans (T.u (a * x))
  add x y v := by
    change T.u (a * (x + y)) (Y.u (b * (x + y)) v) = T.u (a * x) (Y.u (b * x) (T.u (a * y) (Y.u (b * y) v)))
    rw [mul_add, mul_add, Y.add, T.add, h]
  cont v := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have t (w : H) : Continuous fun x => T.u (a * x) w := (T.cont w).comp (continuous_const.mul continuous_id)
    have y : Continuous fun x => Y.u (b * x) v := (Y.cont v).comp (continuous_const.mul continuous_id)
    exact tends (U := fun x => T.u (a * x)) (V := T.u (a * x)) (w := fun x => Y.u (b * x) v) ((t (Y.u (b * x) v)).tendsto x) (y.tendsto x)

theorem both_der (T Y : Flow H) (h : ∀ s t v, T.u s (Y.u t v) = Y.u t (T.u s v)) (a b : ℝ) {v d e : H} (hT : HasDerivAt (fun t => T.u t v) d 0)
    (hY : HasDerivAt (fun t => Y.u t v) e 0) : HasDerivAt (fun t => (both T Y h a b).u t v) (a • d + b • e) 0 := by
  have l (c : ℝ) : HasDerivAt (fun t : ℝ => c * t) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have y := chain Y (l b) hY
  have t := chain T (l a) hT
  simp only [mul_zero, zero] at y t
  have := prod (U := fun t => T.u (a * t)) (w := fun t => Y.u (b * t) v) 
    (fun v => ((T.cont v).comp (continuous_const.mul continuous_id)).continuousAt) y
    (by simpa only [mul_zero, zero] using t)
  simpa only [mul_zero, zero] using this

theorem law (B T Y W : Flow H) (h : ∀ s t v, T.u s (Y.u t v) = Y.u t (T.u s v)) (S : Submodule ℂ (Fin 4 → H)) (hS : MotionFrame B T Y S) (t a b : ℝ)
    (keep : ∀ p ∈ S, ∀ x, ∃ q ∈ S, W.u x (p 0) = q 0)
    (der : ∀ p ∈ S, HasDerivAt (fun x => W.u x (B.u (-t) (p 0))) (B.u (-t) (a • p 2 + b • p 3)) 0) (x : ℝ) (v : H) :
    B.u t (W.u x v) = T.u (a * x) (Y.u (b * x) (B.u t v)) := by
  have := unique (conj W B t) (both T Y h a b) _ hS.dense ?_ ?_ x (B.u t v)
  · simpa only [conj, both, LinearIsometryEquiv.trans_apply, neg_u] using this
  · rintro _ ⟨p, hp, rfl⟩ x
    obtain ⟨q, hq, e⟩ := keep _ (hS.movB p hp (-t)) x
    refine ⟨_, hS.movB q hq t, ?_⟩
    simpa [conj] using e
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨_, ?_, both_der T Y h a b (hS.derT p hp) (hS.derY p hp)⟩
    simpa only [u_neg] using iso (B.u t) (der p hp)

end FD

theorem boostTranslation : BoostTranslation := by
  intro H _ _ _ B T Y S hS h t x v
  refine ⟨FD.law B T Y T h S hS t _ _ (fun p hp x => ⟨_, hS.movT p hp x, rfl⟩) (fun p hp => ?_) x v,
    FD.law B T Y Y h S hS t _ _ (fun p hp x => ⟨_, hS.movY p hp x, rfl⟩) (fun p hp => ?_) x v⟩
  · refine (hS.derT _ (hS.movB p hp (-t))).congr_deriv (congrArg (B.u (-t)) ?_)
    simp only [Complex.ofReal_neg, Complex.cosh_neg, Complex.sinh_neg, neg_smul, sub_neg_eq_add, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.coe_smul]
  · refine (hS.derY _ (hS.movB p hp (-t))).congr_deriv (congrArg (B.u (-t)) ?_)
    simp only [Complex.ofReal_neg, Complex.cosh_neg, Complex.sinh_neg, neg_smul, sub_neg_eq_add, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.coe_smul]
    exact add_comm _ _

example : BoostTranslation := boostTranslation

end Recon

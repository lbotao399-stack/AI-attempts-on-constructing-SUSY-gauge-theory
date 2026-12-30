import Recon.Proof.FamilyIntegral
import Recon.Proof.ShiftFamily

/-! # Translations are smooth in the Schwartz space

`translateSmooth`: `a ↦ Φ (tr (fun _ => a) P)` is smooth for a continuous linear map `Φ` of the Schwartz functions of `m` points. The first derivative
is the fundamental theorem of calculus along a segment, as an identity of Schwartz functions (`Family.exists_integral`). -/

noncomputable section

open scoped ContDiff SchwartzMap Topology

open MeasureTheory Filter GoT

namespace Recon

/-- A continuous linear map of a translated function depends smoothly on the translation. -/
def TranslateSmooth : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (m : ℕ) (Φ : 𝓢(Fin m → E4, ℂ) →L[ℂ] H) (P : 𝓢(Fin m → E4, ℂ)),
    ContDiff ℝ ∞ fun a : E4 => Φ (tr (fun _ => a) P)

namespace TowerAux

variable {m : ℕ}

local notation "X" => Fin m → E4

/-- The derivative in the direction `e`. -/
abbrev pd (e : X) : 𝓢(X, ℂ) →L[ℂ] 𝓢(X, ℂ) := _root_.LineDeriv.lineDerivOpCLM ℂ 𝓢(X, ℂ) e

theorem segment (P : 𝓢(X, ℂ)) (L : 𝓢(X, ℂ) →L[ℂ] ℂ) (a b : X) :
    L (tr (a + b) P) - L (tr a P) = ∫ t in Set.Icc (0 : ℝ) 1, -L (tr (a + t • b) (pd b P)) := by
  have c : Continuous fun t : ℝ => -tr (a + t • b) (pd b P) :=
    ((Shift.continuous_tr (pd b P)).comp (by fun_prop : Continuous fun t : ℝ => a + t • b)).neg
  obtain ⟨F, hF, hL⟩ := Family.exists_integral (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) _ c fun k n =>
    (((schwartz_withSeminorms ℂ X ℂ).continuous_seminorm (k, n)).comp c).continuousOn.integrableOn_compact isCompact_Icc
  have e : F = tr (a + b) P - tr a P := by
    ext x
    rw [hF]
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => P (x - (a + t • b))) (-(fderiv ℝ P (x - (a + t • b)) b)) t := by
      have h : HasDerivAt (fun t : ℝ => x - (a + t • b)) (-b) t := by
        simpa using (((hasDerivAt_id t).smul_const b).const_add a).const_sub x
      simpa using! (P.differentiableAt (x := x - (a + t • b))).hasFDerivAt.comp_hasDerivAt t h
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => d t)
      (((((pd b P).continuous.comp (by fun_prop : Continuous fun t : ℝ => x - (a + t • b))).neg)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at i
    refine i.trans ?_
    simp
  rw [← map_sub, ← e, ← hL]
  simp only [map_neg]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The coordinates on the space of all points. -/
abbrev bas (m : ℕ) := Module.finBasis ℝ (Fin m → E4)

/-- The derivative of the translated function in the direction `b`, after `Φ`. -/
def grad (Φ : 𝓢(X, ℂ) →L[ℂ] H) (P : 𝓢(X, ℂ)) (a : X) : X →L[ℝ] H :=
  ∑ i, (LinearMap.toContinuousLinearMap ((bas m).coord i)).smulRight (-Φ (tr a (pd (bas m i) P)))

theorem grad_apply (Φ : 𝓢(X, ℂ) →L[ℂ] H) (P : 𝓢(X, ℂ)) (a b : X) : grad Φ P a b = -Φ (tr a (pd b P)) := by
  have e : pd b P = ∑ i, (((bas m).repr b i : ℝ) : ℂ) • pd (bas m i) P := by
    ext x
    have : (∑ i, (((bas m).repr b i : ℝ) : ℂ) • pd (bas m i) P : 𝓢(X, ℂ)) x =
        ∑ i, (((bas m).repr b i : ℝ) : ℂ) • (pd (bas m i) P) x := by
      exact map_sum ({ toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl } : 𝓢(X, ℂ) →+ ℂ) _ _
    rw [this]
    simp only [pd, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    conv_lhs => rw [← (bas m).sum_repr b, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; simp
  rw [e, grad, _root_.sum_apply]
  simp only [map_sum, map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem hasGrad (Φ : 𝓢(X, ℂ) →L[ℂ] H) (P : 𝓢(X, ℂ)) (cont : Continuous (grad Φ P)) (a : X) :
    HasFDerivAt (fun a => Φ (tr a P)) (grad Φ P a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := a)) c hc
  filter_upwards [Metric.ball_mem_nhds (0 : X) r0] with b hb
  refine NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun l => ?_
  have s := segment P (l.comp Φ) a b
  have g (t : ℝ) : -l (Φ (tr (a + t • b) (pd b P))) = l (grad Φ P (a + t • b) b) := by rw [grad_apply, map_neg]
  have cg : Continuous fun t : ℝ => l (grad Φ P (a + t • b) b) :=
    l.continuous.comp ((cont.comp (by fun_prop : Continuous fun t : ℝ => a + t • b)).clm_apply continuous_const)
  have e : l (Φ (tr (a + b) P) - Φ (tr a P) - grad Φ P a b) =
      ∫ t in Set.Icc (0 : ℝ) 1, (l (grad Φ P (a + t • b) b) - l (grad Φ P a b)) := by
    rw [integral_sub (cg.continuousOn.integrableOn_compact isCompact_Icc) (by simp), map_sub, map_sub]
    simp only [ContinuousLinearMap.comp_apply, g] at s
    rw [s]; simp
  rw [e]
  refine (norm_setIntegral_le_of_norm_le_const (C := c * ‖b‖ * ‖l‖) (by simp) fun t ht => ?_).trans (by simp)
  rw [← map_sub, ← _root_.sub_apply]
  have n : dist (a + t • b) a < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa using hb)
  have q := (hr n).le
  rw [dist_eq_norm] at q
  calc _ ≤ ‖l‖ * (‖grad Φ P (a + t • b) - grad Φ P a‖ * ‖b‖) := (l.le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ‖l‖ * (c * ‖b‖) := by gcongr
    _ = _ := by ring

theorem smooth_nat (Φ : 𝓢(X, ℂ) →L[ℂ] H) (n : ℕ) : ∀ P : 𝓢(X, ℂ), ContDiff ℝ n fun a => Φ (tr a P) := by
  have c0 (P : 𝓢(X, ℂ)) : Continuous fun a => Φ (tr a P) := Φ.continuous.comp (Shift.continuous_tr P)
  induction n with
  | zero => exact fun P => contDiff_zero.mpr (c0 P)
  | succ n ih =>
    intro P
    have cg (N : WithTop ℕ∞) (h : ∀ P : 𝓢(X, ℂ), ContDiff ℝ N fun a => Φ (tr a P)) : ContDiff ℝ N (grad Φ P) :=
      ContDiff.sum fun i _ => contDiff_const.smulRight (h _).neg
    have c := (cg 0 fun P => contDiff_zero.mpr (c0 P)).continuous
    exact_mod_cast (contDiff_succ_iff_hasFDerivAt (n := n)).mpr ⟨grad Φ P, cg n ih, hasGrad Φ P c⟩

end TowerAux

theorem translateSmooth : TranslateSmooth := by
  intro H _ _ m Φ P
  have d : ContDiff ℝ ∞ fun a : E4 => (fun _ => a : Fin m → E4) := contDiff_pi.mpr fun _ => contDiff_id
  exact (contDiff_infty.mpr fun n => TowerAux.smooth_nat Φ n P).comp d

end Recon

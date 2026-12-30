import Recon.Compose.Kernels
import Recon.Proof.Attach
import Recon.Proof.Cutoff
import Recon.Proof.ConeDecay
import Recon.Proof.ExpFactor
import Recon.Proof.ExpFamily
import Recon.Proof.Transform

/-! # The kernels of `Kernels` with their construction

The construction of `kernels_of_nodes` again. The conclusion also gives the bound on the support of the cutoff, and the kernels as the image of the
exponential family under one continuous linear map. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology GoT.FourierTransform
open MeasureTheory Filter Complex GoT LatticeGap

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.WedgeK

/-- The cutoff in all momenta. -/
def cut (β : E4 → ℂ) (n : ℕ) (p : Fin n → E4) : ℂ := ∏ j, β (p j)

theorem exists_data : ∃ (β : E4 → ℂ) (C : ℝ), (∀ p ∈ forwardCone, β p = 1) ∧ (∀ n, (cut β n).HasTemperateGrowth) ∧
    (∀ p, β p ≠ 0 → √(spaceSq p) ≤ p 0 + C) ∧
    ∃ κ : ℝ → Test, (∀ ε > 0, ∀ p, PoincareRep.symbol (κ ε) p = β p * cexp (-(ε * p 0 : ℝ))) ∧ ∃ ρ : Test, ∫ x, ρ x = 1 ∧ ∀ n : ℕ,
      ∃ (E : ((Fin n → E4) →L[ℝ] ℂ) → 𝓢(Fin n → E4, ℂ)) (L : 𝓢(Fin n → E4, ℂ) →L[ℂ] 𝓢(Fin (n + 1) → E4, ℂ)),
        (∀ z ∈ tube (n + 1), phaseL z ∈ Decaying (cut β n)) ∧ (∀ l ∈ Decaying (cut β n), ∀ p, E l p = cut β n p * cexp (l p)) ∧
        ContinuousOn E (Decaying (cut β n)) ∧ (∀ w : 𝓢(Fin n → E4, ℂ) →L[ℂ] ℂ, DifferentiableOn ℂ (fun l => w (E l)) (Decaying (cut β n))) ∧
        ∀ ε > 0, ∀ x y : Fin (n + 1) → E4, L (E (phaseL (bd x ε))) y =
          ρ (y 0) * ∏ j : Fin n, κ ε ((y j.succ - x j.succ) - (y j.castSucc - x j.castSucc)) := by
  obtain ⟨β, β1, βt, C, βC⟩ := cutoff
  have dec (n : ℕ) (z) (hz : z ∈ tube (n + 1)) : phaseL (n := n) z ∈ Decaying fun p : Fin n → E4 => ∏ j, β (p j) := by
    obtain ⟨c, c0, C', h⟩ := coneDecay n C z hz
    exact ⟨c, c0, C', fun p hp => h p fun j => βC _ (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j))⟩
  have B (n : ℕ) := expFamily_of expFactor (Fin n → E4) (fun p => ∏ j, β (p j)) (βt n)
  -- the one-point functions
  have one (ε : ℝ) (h : 0 < ε) : ∃ s : Test, ∀ p, s p = β p * cexp (-(ε * p 0 : ℝ)) := by
    obtain ⟨E, e, -, -⟩ := B 1
    have m := dec 1 _ (bd_mem (0 : Fin 2 → E4) h)
    let ι : E4 →L[ℝ] (Fin 1 → E4) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E4
    let ι' : E4 ≃L[ℝ] (Fin 1 → E4) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ E4).symm
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ι' (E (phaseL (bd 0 ε))), fun p => ?_⟩
    have a : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ι' (E (phaseL (bd 0 ε)))) p = E (phaseL (bd 0 ε)) fun _ => p := rfl
    rw [a, e _ m, phaseL_apply, phase_bd]
    simp
  choose! s hs using one
  obtain ⟨ρ, ρ1⟩ : ∃ ρ : Test, ∫ x, ρ x = 1 := by
    let φ : ContDiffBump (0 : E4) := ⟨1, 2, one_pos, one_lt_two⟩
    let ρ : Test :=
      { toFun := fun x => ((φ.normed volume x : ℝ) : ℂ)
        smooth' := (Complex.ofRealCLM.contDiff.comp φ.contDiff_normed)
        decay' := fun k n => by
          have cs : HasCompactSupport fun x => ((φ.normed volume x : ℝ) : ℂ) := φ.hasCompactSupport_normed.comp_left (g := ofReal) rfl
          have sm : ContDiff ℝ ∞ fun x => ((φ.normed volume x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp φ.contDiff_normed
          have c : Continuous fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => ((φ.normed volume x : ℝ) : ℂ)) x‖ :=
            (continuous_norm.pow k).mul (sm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
          have k' : HasCompactSupport fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => ((φ.normed volume x : ℝ) : ℂ)) x‖ :=
            (cs.iteratedFDeriv n).norm.mul_left
          obtain ⟨M, hM⟩ := k'.exists_bound_of_continuous c
          exact ⟨M, fun x => (le_abs_self _).trans (hM x)⟩ }
    refine ⟨ρ, ?_⟩
    change ∫ x, ((φ.normed volume x : ℝ) : ℂ) = 1
    exact (integral_ofReal (𝕜 := ℂ) (f := φ.normed volume)).trans (by rw [φ.integral_normed]; exact ofReal_one)
  refine ⟨β, C, β1, βt, βC, fun ε => Band.ofSym (s ε), fun ε h p => ?_, ρ, ρ1, fun n => ?_⟩
  · rw [← Band.coe_sym, Band.sym_ofSym]; exact hs ε h p
  obtain ⟨E, e, cE, dE⟩ := B n
  obtain ⟨F, hF⟩ := transform n
  obtain ⟨A, a⟩ := attach n ρ
  refine ⟨E, A.comp F, dec n, e, cE, dE, fun ε h x y => ?_⟩
  · change A (F (E (phaseL (bd x ε)))) y = _
    let t : Fin n → Test := fun j => Band.sym (SchwartzMap.compSubConstCLM ℂ (x j.succ - x j.castSucc) (Band.ofSym (s ε)))
    have ht (j : Fin n) (p : E4) : t j p = cexp (I * (((x j.succ - x j.castSucc) 0 * p 0 -
        ∑ s : Fin 3, (x j.succ - x j.castSucc) s.succ * p s.succ : ℝ) : ℂ)) * (β p * cexp (-(ε * p 0 : ℝ))) := by
      change Band.sym _ p = _
      rw [Band.coe_sym, symbol_tr, ← Band.coe_sym (Band.ofSym (s ε)), Band.sym_ofSym, hs ε h]
    rw [a, hF t (E (phaseL (bd x ε))) (fun p => ?_)]
    · congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      change Band.ofSym (Band.sym _) _ = _
      rw [Band.ofSym_sym, SchwartzMap.compSubConstCLM_apply]
      congr 1; abel
    · rw [e _ (dec n _ (bd_mem x h)), phaseL_apply, phase_bd, Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ht, Complex.exp_add]; push_cast; ring

end Recon.WedgeK

import Recon.Stmt.Tube

/-! # The family of kernels from the nodes about Schwartz functions -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology GoT.FourierTransform
open MeasureTheory Filter Complex GoT LatticeGap

namespace Recon

theorem phase_sum {n : ℕ} (z : Fin (n + 1) → Fin 4 → ℂ) (p : Fin n → E4) : phase z p = ∑ j : Fin n, I *
    ((p j 0 : ℂ) * (z j.succ 0 - z j.castSucc 0) - ∑ s : Fin 3, (p j s.succ : ℂ) * (z j.succ s.succ - z j.castSucc s.succ)) := by
  rw [phase, Finset.mul_sum]

/-- The phase as a real linear map of the momenta. -/
def phaseL {n : ℕ} (z : Fin (n + 1) → Fin 4 → ℂ) : (Fin n → E4) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := phase z
      map_add' := fun p q => by
        rw [phase_sum, phase_sum, phase_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, PiLp.add_apply, ofReal_add, Fin.sum_univ_three]; ring
      map_smul' := fun c p => by
        rw [phase_sum, phase_sum, RingHom.id_apply, real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ofReal_mul, Fin.sum_univ_three]; ring }

theorem phaseL_apply {n : ℕ} (z : Fin (n + 1) → Fin 4 → ℂ) (p : Fin n → E4) : phaseL z p = phase z p := rfl

/-- The phase is linear in the points. -/
def phaseLin (n : ℕ) : (Fin (n + 1) → Fin 4 → ℂ) →ₗ[ℂ] ((Fin n → E4) →L[ℝ] ℂ) where
  toFun := phaseL
  map_add' z w := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [ContinuousLinearMap.add_apply, phaseL_apply, phaseL_apply, phaseL_apply, phase_sum, phase_sum, phase_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Fin.sum_univ_three]; ring
  map_smul' c z := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [RingHom.id_apply, ContinuousLinearMap.smul_apply, phaseL_apply, phaseL_apply, phase_sum, phase_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

theorem phase_diff (n : ℕ) : Differentiable ℂ (phaseL (n := n)) :=
  (LinearMap.toContinuousLinearMap (phaseLin n)).differentiable

/-- The points of the boundary value. -/
def bd {k : ℕ} (x : Fin k → E4) (ε : ℝ) : Fin k → Fin 4 → ℂ := fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0

theorem bd_mem {k : ℕ} (x : Fin k → E4) {ε : ℝ} (h : 0 < ε) : bd x ε ∈ tube k := by
  have := pt_mem x (w := ε * I) (by simpa [upper] using h)
  convert this using 1
  funext j μ
  simp only [bd, pt]
  split_ifs <;> push_cast <;> ring

/-- The phase at a boundary point is a sum over the momenta. -/
theorem phase_bd {n : ℕ} (x : Fin (n + 1) → E4) (ε : ℝ) (p : Fin n → E4) :
    phase (bd x ε) p = ∑ j : Fin n, (I * (((x j.succ - x j.castSucc) 0 * p j 0 -
      ∑ s : Fin 3, (x j.succ - x j.castSucc) s.succ * p j s.succ : ℝ) : ℂ) + (-(ε * p j 0 : ℝ) : ℂ)) := by
  rw [phase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bd, if_true, Fin.succ_ne_zero, if_false, add_zero, PiLp.sub_apply, Fin.sum_univ_three, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  linear_combination (p j 0 * ε : ℂ) * I_sq

/-- The symbol of a translated function. -/
theorem symbol_tr (f : Test) (a p : E4) : PoincareRep.symbol (SchwartzMap.compSubConstCLM ℂ a f) p =
    cexp (I * ((a 0 * p 0 - ∑ s : Fin 3, a s.succ * p s.succ : ℝ) : ℂ)) * PoincareRep.symbol f p := by
  simp only [PoincareRep.symbol, SchwartzMap.compSubConstCLM_apply]
  rw [← integral_sub_right_eq_self _ (-a), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [sub_neg_eq_add, add_sub_cancel_right, PiLp.add_apply]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  simp only [Fin.sum_univ_three]; push_cast; ring

theorem kernels_of_nodes (hE : ExpFamily) (hC : Cutoff) (hD : ConeDecay) (hT : Transform) (hA : Attach) : Kernels := by
  obtain ⟨β, β1, βt, C, βC⟩ := hC
  have dec (n : ℕ) (z) (hz : z ∈ tube (n + 1)) : phaseL (n := n) z ∈ Decaying fun p : Fin n → E4 => ∏ j, β (p j) := by
    obtain ⟨c, c0, C', h⟩ := hD n C z hz
    exact ⟨c, c0, C', fun p hp => h p fun j => βC _ (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j))⟩
  have B (n : ℕ) := hE (Fin n → E4) (fun p => ∏ j, β (p j)) (βt n)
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
  refine ⟨β, β1, fun ε => Band.ofSym (s ε), fun ε h p => ?_, ρ, ρ1, fun n => ?_⟩
  · rw [← Band.coe_sym, Band.sym_ofSym]; exact hs ε h p
  obtain ⟨E, e, cE, dE⟩ := B n
  obtain ⟨F, hF⟩ := hT n
  obtain ⟨A, a⟩ := hA n ρ
  refine ⟨fun z => A (F (E (phaseL z))), ?_, fun w => ?_, fun ε h x y => ?_⟩
  · exact (A.comp F).continuous.comp_continuousOn (cE.comp (phase_diff n).continuous.continuousOn (dec n))
  · exact (dE (w.comp (A.comp F))).comp (phase_diff n).differentiableOn (dec n)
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

end Recon

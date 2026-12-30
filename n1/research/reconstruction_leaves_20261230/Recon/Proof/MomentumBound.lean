import Recon.Stmt.Fibres
import GoT.Lib.Energy

/-! # The momentum is bounded by the energy -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT

namespace Recon.Fib

theorem quot_symbol (μ : Fin 4) (n : ℕ) : ∃ f : Test, ∀ p ∈ forwardCone,
    ‖PoincareRep.symbol f p‖ ≤ 1 ∧ (p 0 ≤ n → PoincareRep.symbol f p = p μ / (1 + p 0)) := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := Band.exists_cutoff (Band.isCompact_cone_le n) (W := {p : E4 | -1 < p 0})
    (isOpen_lt continuous_const (by fun_prop)) fun p hp => by have := hp.1.1; simp only [Set.mem_setOf_eq]; linarith
  let g (p : E4) : ℂ := χ p * ((p μ / (1 + p 0) : ℝ) : ℂ)
  have cg : HasCompactSupport g := h1.mul_right
  have sg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport χ
    · have p0 : 1 + p 0 ≠ 0 := by have : -1 < p 0 := h2 hp; linarith
      have c (i : Fin 4) : ContDiffAt ℝ ∞ (fun p : E4 => p i) p := (contDiff_apply ℝ ℝ i |>.comp (EuclideanSpace.equiv (Fin 4) ℝ).contDiff).contDiffAt
      exact (χ.smooth ⊤).contDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp p ((c μ).div (contDiffAt_const.add (c 0)) p0))
    · have : g =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
        simp only [g, image_eq_zero_of_nmem_tsupport hq, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  refine ⟨Band.ofSym (cg.toSchwartzMap sg), fun p hp => ?_⟩
  have e : PoincareRep.symbol (Band.ofSym (cg.toSchwartzMap sg)) p = g p := by rw [Band.symbol_ofSym]; rfl
  rw [e]
  have q0 : 0 ≤ p 0 := hp.1
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨r, r0, r1, hr⟩ := h4 p
    have a : |p μ| ≤ p 0 := by
      refine Fin.cases (abs_of_nonneg q0).le (fun k => ?_) μ
      refine abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun k : Fin 3 => p k.succ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans hp.2) q0
    have b : |p μ / (1 + p 0)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + p 0), div_le_one (by linarith)]; linarith
    simp only [g]
    rw [hr, norm_mul, norm_real, norm_real, Real.norm_of_nonneg r0, Real.norm_eq_abs]
    nlinarith [abs_nonneg (p μ / (1 + p 0))]
  · simp only [g]
    rw [(eventually_nhdsSet_iff_forall.1 h3 p ⟨hp, h⟩).self_of_nhds, one_mul]
    push_cast; rfl

theorem momentumBound : MomentumBound := by
  intro H _ _ _ U sp μ v
  have bound := GoT.Proof.SymbolBound
  have key (n : ℕ) : ‖Band.smear U (Energy.cut n) (U.P μ v)‖ ≤ ‖(U.energy 1 v : H)‖ := by
    obtain ⟨f, hf⟩ := quot_symbol μ (n + 1)
    set c := Energy.cut n
    set u := Energy.act U c v
    have e1 : Band.smear U c (U.P μ v) = Band.smear U (Band.mom μ c) v := by
      rw [← Band.P_smear U μ c v u rfl, Energy.P_act]; rfl
    have e2 : (U.energy 1 u : H) = Band.smear U (c + Band.mom 0 c) v := by
      rw [Band.smear_add, ← Band.P_smear U 0 c v u rfl]
      simp only [PoincareRep.energy, pow_one, LinearMap.add_apply, Module.End.one_apply, Submodule.coe_add]
      rfl
    have e3 : Band.smear U (Band.mom μ c) v = Band.smear U f (U.energy 1 u) := by
      rw [e2, ← Band.smear_conv, ← sub_eq_zero, ← Band.smear_sub, ← norm_le_zero_iff, Band.smear_apply]
      refine (bound H U forwardCone Band.isClosed_forwardCone sp _ 0 (fun p hp => ?_) v).trans (by simp)
      have sa (a b : Test) : PoincareRep.symbol (a + b) p = PoincareRep.symbol a p + PoincareRep.symbol b p := by
        have := Band.symbol_sub (a + b) b p
        rw [add_sub_cancel_right] at this; rw [this]; ring
      rw [Band.symbol_sub, Band.symbol_conv, Band.symbol_mom, sa, Band.symbol_mom]
      refine le_of_eq (norm_eq_zero.2 ?_)
      by_cases h0 : PoincareRep.symbol c p = 0
      · rw [h0]; ring
      · have l : p 0 < (n : ℝ) + 1 := Energy.cut_supp n (subset_tsupport _ h0)
        rw [(hf p hp).2 (by push_cast; exact l.le)]
        have : (1 + p 0 : ℂ) ≠ 0 := by
          have q0 : 0 ≤ p 0 := hp.1
          rw [show (1 : ℂ) + (p 0 : ℂ) = ((1 + p 0 : ℝ) : ℂ) by push_cast; rfl]
          exact ofReal_ne_zero.2 (by linarith : (0 : ℝ) < 1 + p 0).ne'
        field_simp
        ring
    rw [e1, e3]
    have a := bound H U forwardCone Band.isClosed_forwardCone sp f 1 (fun p hp => (hf p hp).1) (U.energy 1 u : H)
    rw [← Band.smear_apply, one_mul] at a
    refine a.trans ?_
    rw [Energy.energy_act]
    exact Energy.cut_norm U bound sp n _
  exact le_of_tendsto (Energy.cut_tendsto U bound sp _).norm (Eventually.of_forall key)

end Recon.Fib

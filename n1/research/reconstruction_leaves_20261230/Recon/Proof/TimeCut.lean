import Recon.Proof.TimeCut2
import Recon.Proof.LimitWords

/-!
# The node `TimeCut`: all labels

The bound for labels of the generating set (`TC.time_gen`) is extended by linearity, one place at a time.
-/

noncomputable section
open scoped Topology ContDiff
open Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

/-- A small cut of tests near an ordered point is ordered. -/
theorem cut_ordered {k : ℕ} {y : Fin k → E4} {ρ r : ℝ} (o : ∀ i j, i < j → ∀ x ∈ closedBall (y i) ρ, ∀ x' ∈ closedBall (y j) ρ, x 0 < x' 0) (h : r < ρ)
    {f : Fin k → Test} (hf : In y r f) (j : Fin k) (n : E4) : ∀ᶠ t : ℝ in 𝓝 0, TimeOrdered (cut j (t • n) f) := by
  have c : Tendsto (fun t : ℝ => r + ‖t • n‖) (𝓝 0) (𝓝 (r + ‖(0 : ℝ) • n‖)) := (Continuous.tendsto (by fun_prop) 0)
  rw [zero_smul, norm_zero, add_zero] at c
  filter_upwards [c.eventually_lt_const h] with t ht
  exact (cut_in hf j ht.le).ordered o

theorem iteratedDeriv_add_at {l : ℕ} {f g : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    iteratedDeriv l (fun t => f t + g t) x = iteratedDeriv l f x + iteratedDeriv l g x := by
  have le : (l : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  simp only [← iteratedDerivWithin_univ]
  exact iteratedDerivWithin_add (Set.mem_univ x) uniqueDiffOn_univ (hf.of_le le).contDiffWithinAt (hg.of_le le).contDiffWithinAt

theorem iteratedDeriv_mul_at {l : ℕ} {f : ℝ → ℂ} {x : ℝ} (c : ℂ) (hf : ContDiffAt ℝ ∞ f x) :
    iteratedDeriv l (fun t => c * f t) x = c * iteratedDeriv l f x := by
  have le : (l : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  simp only [← iteratedDerivWithin_univ]
  exact iteratedDerivWithin_const_smul (R := ℂ) (Set.mem_univ x) uniqueDiffOn_univ c (hf.of_le le).contDiffWithinAt

theorem timeCut (hA : Leaves R z D) (hT : LatticeTranslation R) (smooth : CutSmooth R) (kern : TimeKernel R D) : TimeCut R := by
  intro s k V y hy j
  classical
  have hm := limitMulti (R := R) s k
  obtain ⟨ρ, hρ, o⟩ := exists_apart hy
  have cd : ∀ (V : Fin k → Label) (f : Fin k → Test), In y (ρ / 2) f → ContDiffAt ℝ ∞ (fun t : ℝ => s.S k V (cut j (t • e0) f)) 0 := fun V f hf =>
    smooth s k V f ((hf.mono (by linarith)).ordered o) j e0
  let Q : (Fin k → Label) → Prop := fun V => ∃ r > 0, ∃ m, CutBdd y r m (s.S k V) j e0
  have add : ∀ V (i : Fin k) a b, Q (update V i a) → Q (update V i b) → Q (update V i (a + b)) := by
    rintro V i a b ⟨r, hr, m, h⟩ ⟨r', hr', m', h'⟩
    refine ⟨min (ρ / 2) (min r r'), by positivity, max m m', fun l => ?_⟩
    obtain ⟨C, hC⟩ := h.mono ((min_le_right _ _).trans (min_le_left _ _) : min (ρ / 2) (min r r') ≤ r) (le_max_left m m') l
    obtain ⟨C', hC'⟩ := h'.mono ((min_le_right _ _).trans (min_le_right _ _) : min (ρ / 2) (min r r') ≤ r') (le_max_right m m') l
    refine ⟨C + C', fun f hf => ?_⟩
    have hf' := hf.mono (min_le_left _ _)
    have ev : (fun t : ℝ => s.S k (update V i (a + b)) (cut j (t • e0) f)) =ᶠ[𝓝 0]
        fun t : ℝ => s.S k (update V i a) (cut j (t • e0) f) + s.S k (update V i b) (cut j (t • e0) f) := by
      filter_upwards [cut_ordered o (by linarith) hf' j e0] with t ht
      exact hm.addL V _ i a b ht
    rw [ev.iteratedDeriv_eq, iteratedDeriv_add_at (cd _ _ hf') (cd _ _ hf'), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC f hf) (hC' f hf))
  have smul : ∀ V (i : Fin k) (c : ℂ) a, Q (update V i a) → Q (update V i (c • a)) := by
    rintro V i c a ⟨r, hr, m, h⟩
    refine ⟨min (ρ / 2) r, by positivity, m, fun l => ?_⟩
    obtain ⟨C, hC⟩ := h.mono (min_le_right (ρ / 2) r) le_rfl l
    refine ⟨‖c‖ * C, fun f hf => ?_⟩
    have hf' := hf.mono (min_le_left _ _)
    have ev : (fun t : ℝ => s.S k (update V i (c • a)) (cut j (t • e0) f)) =ᶠ[𝓝 0] fun t : ℝ => c * s.S k (update V i a) (cut j (t • e0) f) := by
      filter_upwards [cut_ordered o (by linarith) hf' j e0] with t ht
      exact hm.smulL V _ i c a ht
    rw [ev.iteratedDeriv_eq, iteratedDeriv_mul_at c (cd _ _ hf'), norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC f hf) (norm_nonneg _)
  have key : ∀ (σ : Finset (Fin k)) (V : Fin k → Label), (∀ i, i ∉ σ → V i ∈ D.G) → Q V := by
    intro σ
    induction σ using Finset.induction_on with
    | empty => exact fun V hV => TC.time_gen hA hT kern s V (fun i => hV i (by simp)) hy j (limitBdd hA)
    | insert i σ hi ih =>
      intro V hV
      have gen : ∀ x ∈ D.G, Q (update V i x) := fun x hx => ih _ fun a ha => by
        by_cases h : a = i
        · subst h; simpa using hx
        · rw [update_of_ne h]; exact hV a (by simp [h, ha])
      have : ∀ X ∈ Submodule.span ℂ D.G, Q (update V i X) := by
        intro X hX
        induction hX using Submodule.span_induction with
        | mem x hx => exact gen x hx
        | zero =>
          refine ⟨ρ / 2, by positivity, 0, fun l => ⟨0, fun f hf => ?_⟩⟩
          have ev : (fun t : ℝ => s.S k (update V i 0) (cut j (t • e0) f)) =ᶠ[𝓝 0] fun _ : ℝ => (0 : ℂ) * 0 := by
            filter_upwards [cut_ordered o (by linarith) hf j e0] with t ht
            have := hm.smulL V _ i 0 0 ht
            rwa [zero_smul, zero_mul, ← zero_mul (0 : ℂ)] at this
          rw [ev.iteratedDeriv_eq, iteratedDeriv_mul_at (f := fun _ => 0) 0 contDiffAt_const, zero_mul, zero_mul, norm_zero]
        | add x y _ _ hx hy => exact add V i x y hx hy
        | smul c x _ hx => exact smul V i c x hx
      have := this (V i) (by rw [hA.conventions.span]; trivial)
      rwa [update_eq_self] at this
  exact key Finset.univ V (by simp)

example (hA : Leaves R z D) (hT : LatticeTranslation R) (smooth : CutSmooth R) (kern : TimeKernel R D) : TimeCut R := timeCut hA hT smooth kern

end Recon.Smooth

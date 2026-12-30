import Recon.Stmt.Smooth

/-!
# Small lemmas for the nodes of `Stmt/Smooth.lean`
-/

noncomputable section
open scoped ContDiff SchwartzMap Topology ComplexConjugate
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

variable {k : ℕ}

theorem In.mono {y : Fin k → E4} {r r' : ℝ} (h : r ≤ r') {f : Fin k → Test} (hf : In y r f) : In y r' f :=
  fun j => (hf j).trans (closedBall_subset_closedBall h)

theorem sub_time (x y : E4) : |x 0 - y 0| ≤ ‖x - y‖ := by
  simpa using PiLp.norm_apply_le (x - y) 0

/-- Small balls around a point with ordered times are ordered. -/
theorem exists_apart {y : Fin k → E4} (hy : y ∈ Later (k := k)) :
    ∃ r > 0, ∀ i j, i < j → ∀ x ∈ closedBall (y i) r, ∀ x' ∈ closedBall (y j) r, x 0 < x' 0 := by
  obtain ⟨r, hr, h⟩ := exists_small (fun p : Fin k × Fin k => if p.1 < p.2 then (y p.2 0 - y p.1 0) / 3 else 1) fun p => by
    dsimp only; split_ifs with l
    · have := hy p.1 p.2 l; linarith
    · exact one_pos
  refine ⟨r, hr, fun i j l x hx x' hx' => ?_⟩
  have h1 := (sub_time _ _).trans (mem_closedBall_iff_norm.1 hx)
  have h2 := (sub_time _ _).trans (mem_closedBall_iff_norm.1 hx')
  have h3 := h (i, j); rw [if_pos l] at h3
  have := hy i j l
  rw [abs_le] at h1 h2; dsimp only at h3; linarith [h1.2, h2.1]

/-- Tests in such balls are ordered. -/
theorem In.ordered {y : Fin k → E4} {r : ℝ} (h : ∀ i j, i < j → ∀ x ∈ closedBall (y i) r, ∀ x' ∈ closedBall (y j) r, x 0 < x' 0) {f : Fin k → Test}
    (hf : In y r f) : TimeOrdered f :=
  ⟨fun j => (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hf j), fun i j l x hx x' hx' => h i j l x (hf i hx) x' (hf j hx')⟩

/-- A small shift keeps the tests in a larger ball. -/
theorem cut_in {y : Fin k → E4} {r r' : ℝ} {f : Fin k → Test} (hf : In y r f) (j : Fin k) {v : E4} (hv : r + ‖v‖ ≤ r') : In y r' (cut j v f) := by
  intro i x hx
  unfold cut at hx
  split_ifs at hx with l
  · rw [tsupport_shiftT] at hx
    have h := mem_closedBall_iff_norm.1 (hf i hx)
    refine mem_closedBall_iff_norm.2 ?_
    calc ‖x - y i‖ = ‖(x - v - y i) + v‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ r' := by linarith
  · exact closedBall_subset_closedBall (by linarith [norm_nonneg v]) (hf i hx)

theorem CutBdd.mono {y : Fin k → E4} {r r' : ℝ} {m m' : ℕ} {T : (Fin k → Test) → ℂ} {j : Fin k} {n : E4} (h : CutBdd y r m T j n) (hr : r' ≤ r) (hm : m ≤ m') :
    CutBdd y r' m' T j n := fun l => by
  obtain ⟨C, hC⟩ := h l
  refine ⟨|C|, fun f hf => (hC f (hf.mono hr)).trans ?_⟩
  exact mul_le_mul (le_abs_self C) (Finset.prod_le_prod (fun i _ => sn_nonneg _ _) fun i _ => sn_mono hm _) (Finset.prod_nonneg fun i _ => sn_nonneg _ _) (abs_nonneg C)

/-- The bounds in a shift depend only on the functional near the point. -/
theorem CutBdd.congr {y : Fin k → E4} {r r' : ℝ} {m : ℕ} {T W : (Fin k → Test) → ℂ} {j : Fin k} {n : E4} (h : CutBdd y r m T j n) (hr : r < r')
    (e : ∀ f, In y r' f → W f = T f) : CutBdd y r m W j n := fun l => by
  obtain ⟨C, hC⟩ := h l
  refine ⟨C, fun f hf => ?_⟩
  have ev : (fun t : ℝ => W (cut j (t • n) f)) =ᶠ[𝓝 0] fun t : ℝ => T (cut j (t • n) f) := by
    have c : Tendsto (fun t : ℝ => r + ‖t • n‖) (𝓝 0) (𝓝 (r + ‖(0 : ℝ) • n‖)) := (Continuous.tendsto (by fun_prop) 0)
    rw [zero_smul, norm_zero, add_zero] at c
    filter_upwards [c.eventually_lt_const hr] with t ht
    exact e _ (cut_in hf j ht.le)
  rw [ev.iteratedDeriv_eq]; exact hC f hf

/-- A cutoff on a ball. -/
theorem exists_window (y : Fin k → E4) {r r' : ℝ} (h0 : 0 < r) (h : r < r') : ∃ χ : Fin k → Test, (∀ j, HasCompactSupport (χ j)) ∧ In y r' χ ∧
    ∀ j, ∀ x ∈ closedBall (y j) r, χ j x = 1 := by
  have key (c : E4) : ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ closedBall c r' ∧ ∀ x ∈ closedBall c r, g x = 1 := by
    let b : ContDiffBump c := ⟨r, r', h0, h⟩
    have hs : HasCompactSupport fun x => (b x : ℂ) := b.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
    refine ⟨⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff, fun p q => ?_⟩, hs, ?_, fun x hx => ?_⟩
    · exact (hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)).decay' p q
    · refine (closure_mono fun x hx => ?_ : tsupport (fun x => (b x : ℂ)) ⊆ tsupport b).trans b.tsupport_eq.subset
      simpa using hx
    · change (b x : ℂ) = 1; rw [b.one_of_mem_closedBall hx]; simp
  choose g h1 h2 h3 using fun j => key (y j)
  exact ⟨g, h1, h2, h3⟩

end Recon.Smooth

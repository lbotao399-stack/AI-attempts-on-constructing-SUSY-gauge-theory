import ChargedWave.Lattice

/-! Positive realization of OA (18) inside the unit ball. Adapted from LatticeDag.Decay.exists_integral with smaller supports and a real conclusion. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

open Complex Matrix

def profileValue (f g : Test) : ℂ :=
  ∫ x : E4 × E4, f x.1 * g x.2 / (‖x.1 - x.2‖ : ℂ) ^ 6

theorem positive_profile : ∃ f g : Test, TimeOrdered ![f,g] ∧
    (∀ x ∈ tsupport f, ‖x‖ < 1) ∧ (∀ x ∈ tsupport g, ‖x‖ < 1) ∧
    ∃ I : ℝ, 0 < I ∧ profileValue f g = I := by
  let e : E4 := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have e0 : e 0 = 1 / 2 := by norm_num [e]
  let b : ContDiffBump (0 : E4) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let b' : ContDiffBump e := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let f : Test := (b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g : Test := (b'.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b'.contDiff)
  have fv (x) : f x = (b x : ℂ) := rfl
  have gv (x) : g x = (b' x : ℂ) := rfl
  have fs : tsupport f ⊆ Metric.closedBall 0 (1 / 8) := (closure_mono (support_comp_subset (g := Complex.ofReal) rfl b)).trans b.tsupport_eq.le
  have gs : tsupport g ⊆ Metric.closedBall e (1 / 8) := (closure_mono (support_comp_subset (g := Complex.ofReal) rfl b')).trans b'.tsupport_eq.le
  have co {x c : E4} (h : x ∈ Metric.closedBall c (1 / 8)) : |x 0 - c 0| ≤ 1 / 8 := by
    have := (EuclideanSpace.norm_eq (x - c)).symm ▸ (mem_closedBall_iff_norm.1 h)
    refine le_trans ?_ this
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.single_le_sum (f := fun i => ‖(x - c) i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
    simpa using this
  have ne : ‖e‖ = 1 / 2 := by norm_num [e]
  refine ⟨f, g, ⟨fun j => ?_, fun i j h x hx y hy => ?_⟩, ?_, ?_, ?_⟩
  · fin_cases j
    · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) fs
    · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) gs
  · fin_cases i <;> fin_cases j <;> simp at h
    have a := abs_le.1 (co (fs hx))
    have b := abs_le.1 (co (gs hy))
    rw [e0] at b
    have z : (0 : E4) 0 = 0 := rfl
    rw [z] at a
    linarith [a.2, b.1]
  · intro x hx
    have t := mem_closedBall_iff_norm.1 (fs hx)
    rw [sub_zero] at t
    linarith
  · intro x hx
    have t := mem_closedBall_iff_norm.1 (gs hx)
    linarith [norm_sub_norm_le x e]
  · let w : E4 × E4 → ℝ := fun x => b x.1 * b' x.2 * ((max (1/4) ‖x.1 - x.2‖) ^ 6)⁻¹
    have ew (x : E4 × E4) : f x.1 * g x.2 / (‖x.1 - x.2‖ : ℂ) ^ 6 = (w x : ℂ) := by
      rw [fv, gv]
      by_cases h : b x.1 = 0
      · simp [w, h]
      by_cases h' : b' x.2 = 0
      · simp [w, h']
      have p1 : x.1 ∈ Metric.closedBall (0 : E4) (1 / 8) := fs (subset_tsupport _ (by rw [mem_support, fv]; exact_mod_cast h))
      have p2 : x.2 ∈ Metric.closedBall e (1 / 8) := gs (subset_tsupport _ (by rw [mem_support, gv]; exact_mod_cast h'))
      have d : 1/4 ≤ ‖x.1 - x.2‖ := by
        have t1 := mem_closedBall_iff_norm.1 p1
        have t2 := mem_closedBall_iff_norm.1 p2
        rw [sub_zero] at t1
        have : ‖e‖ ≤ ‖x.1‖ + ‖x.1 - x.2‖ + ‖x.2 - e‖ := by
          calc ‖e‖ = ‖x.1 - (x.1 - x.2) - (x.2 - e)‖ := by congr 1; abel
            _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        linarith
      simp only [w, max_eq_right d]; push_cast; ring
    unfold profileValue
    simp only [ew]
    rw [integral_complex_ofReal]
    refine ⟨_,?_,rfl⟩
    have cw : Continuous w := by
      refine ((b.continuous.comp continuous_fst).mul (b'.continuous.comp continuous_snd)).mul (Continuous.inv₀ (by fun_prop) fun x => ?_)
      positivity
    have sw : HasCompactSupport w := by
      refine ((isCompact_closedBall (0 : E4) (1 / 8)).prod (isCompact_closedBall e (1 / 8))).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => ⟨?_, ?_⟩) (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall))
      · exact fs (subset_tsupport _ (by rw [mem_support, fv]; exact_mod_cast left_ne_zero_of_mul (left_ne_zero_of_mul hx)))
      · exact gs (subset_tsupport _ (by rw [mem_support, gv]; exact_mod_cast right_ne_zero_of_mul (left_ne_zero_of_mul hx)))
    refine cw.integral_pos_of_hasCompactSupport_nonneg_nonzero sw (fun x => ?_) (x := (0, e)) ?_
    · have := b.nonneg' x.1
      have := b'.nonneg' x.2
      positivity
    · have h1 : b (0 : E4) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      have h2 : b' e = 1 := b'.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      simp only [w, h1, h2]
      positivity

end ChargedWave

#print axioms ChargedWave.positive_profile

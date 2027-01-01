import VacuumShare.Excess

/-! One point passes all prescribed tests and pays for a subsequence of periods. No common interval of pointwise lower bounds is needed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]

theorem returns {R : ℕ → ℝ → ℝ} {Q : ℝ → Prop} {ε : ℝ}
    (q : ∀ᵐ x ∂volume.restrict I, Q x) (p : 0 < ε)
    (a : ∀ i, IntegrableOn (R i) I)
    (b : ∀ i, ∀ᵐ x ∂volume.restrict I, 0 ≤ R i x ∧ R i x ≤ 1)
    (u : ∀ᶠ i in atTop, ε ≤ ∫ x in I, R i x) :
    ∃ x, Q x ∧ ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ n, 0 < R (t n) x := by
  by_contra bad
  have h : ∀ᵐ x ∂volume.restrict I, Tendsto (fun i => R i x) atTop (𝓝 0) := by
    filter_upwards [q,ae_all_iff.2 b] with x hx v
    have d : ¬ ∃ᶠ i in atTop, 0 < R i x :=
      fun z => bad ⟨x,hx,extraction_of_frequently_atTop z⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [not_frequently.mp d] with i hi
    exact (v i).1.antisymm (le_of_not_gt hi)
  have e : Tendsto (fun i => ∫ x in I, R i x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
      (fun i => (a i).aestronglyMeasurable) (integrable_const _)
      (fun i => (b i).mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2) h
  exact p.not_le (ge_of_tendsto e u)

theorem cross {M η : ℝ} {f h : ℕ → ℝ → ℝ} {Q : ℝ → Prop}
    (q : ∀ᵐ x ∂volume.restrict I, Q x) (m : 0 ≤ M) (p : 0 < η)
    (a : ∀ i, IntegrableOn (f i) I) (b : ∀ i, IntegrableOn (h i) I)
    (d : ∀ i, ∀ᵐ x ∂volume.restrict I, f i x ≤ 1 ∧ 0 ≤ h i x)
    (u : ∀ᶠ i in atTop, η ≤ ∫ x in I, f i x)
    (v : ∀ i, (∫ x in I, h i x) ≤ M) :
    ∃ x, Q x ∧ ∃ δ > 0, ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ n, δ < f (t n) x ∧ h (t n) x < 1/δ := by
  obtain ⟨δ,k,r⟩ := cheap I m p
  let R i := excess δ (f i) (h i)
  have hi (i : ℕ) : IntegrableOn (R i) I :=
    (surplus k (a i) (b i) le_rfl (v i)).1
  have hb (i : ℕ) : ∀ᵐ x ∂volume.restrict I, 0 ≤ R i x ∧ R i x ≤ 1 := by
    filter_upwards [d i] with x hx
    exact ⟨le_max_right _ _,max_le (by linarith [mul_nonneg k.le hx.2,hx.1]) zero_le_one⟩
  have ue : ∀ᶠ i in atTop, η - δ * (volume.real I + M) ≤ ∫ x in I, R i x :=
    u.mono fun i j => (surplus k (a i) (b i) j (v i)).2
  obtain ⟨x,⟨hx,w⟩,t,ht,hw⟩ := returns (q.and (ae_all_iff.2 d)) (sub_pos.mpr r) hi hb ue
  exact ⟨x,hx,δ,k,t,ht,fun n => paid k (w _).1 (w _).2 (hw n)⟩

end VacuumShare

#print axioms VacuumShare.returns
#print axioms VacuumShare.cross

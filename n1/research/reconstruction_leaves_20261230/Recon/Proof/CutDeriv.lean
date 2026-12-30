import Recon.Proof.ShiftDeriv

/-! # Node `CutDeriv` of `Stmt/Smooth.lean`: the derivative of a bounded functional along a shift -/

noncomputable section
open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

/-- The test functions with one seminorm as the norm. -/
def TN (_ : ℕ) : Type := Test

instance (m : ℕ) : AddCommGroup (TN m) := inferInstanceAs (AddCommGroup Test)
instance (m : ℕ) : Module ℂ (TN m) := inferInstanceAs (Module ℂ Test)

def normTN (m : ℕ) : AddGroupNorm (TN m) where
  toFun f := sn (V := E4) m f
  map_zero' := map_zero (sn (V := E4) m)
  add_le' f g := map_add_le_add (sn (V := E4) m) f g
  neg' f := map_neg_eq_map (sn (V := E4) m) f
  eq_zero_of_map_eq_zero' f h := by
    refine SchwartzMap.ext fun x => ?_
    have := norm_le_sn (V := E4) m f x
    rw [show sn (V := E4) m f = 0 from h] at this
    exact norm_le_zero_iff.1 this

instance (m : ℕ) : NormedAddCommGroup (TN m) := (normTN m).toNormedAddCommGroup
instance (m : ℕ) : NormedSpace ℂ (TN m) where
  norm_smul_le c f := (map_smul_eq_mul (sn (V := E4) m) c f).le

theorem norm_TN {m : ℕ} (f : TN m) : ‖f‖ = sn (V := E4) m f := rfl

/-- A test function as an element of the normed space. -/
def toN (m : ℕ) (f : Test) : TN m := f

theorem shift_hasDerivAt (m : ℕ) (f : Test) (n : E4) (t : ℝ) :
    HasDerivAt (fun t : ℝ => toN m (shiftT (t • n) f)) (toN m (-(shiftT (t • n) (pd n f)))) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨C, hC, b⟩ := shift_remainder (shiftT (t • n) f) n m
  have o : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h := by simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound C ?_) o
  have nb : ∀ᶠ h : ℝ in 𝓝 0, |h| * ‖n‖ ≤ 1 := by
    have : Continuous fun h : ℝ => |h| * ‖n‖ := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).eventually_le_const one_pos
  filter_upwards [nb] with h hh
  have e : toN m (shiftT ((t + h) • n) f) - toN m (shiftT (t • n) f) - h • toN m (-(shiftT (t • n) (pd n f))) =
      toN m (shiftT (h • n) (shiftT (t • n) f) - shiftT (t • n) f + (h : ℂ) • pd n (shiftT (t • n) f)) := by
    rw [shift_shift, ← add_smul, pd_shift]
    change (shiftT ((t + h) • n) f - shiftT (t • n) f - (h : ℂ) • (-(shiftT (t • n) (pd n f))) : Test) = (_ : Test)
    rw [smul_neg, sub_neg_eq_add]; rfl
  rw [norm_TN, e, Real.norm_of_nonneg (sq_nonneg h)]
  exact b h hh

theorem cutDeriv : CutDeriv := by
  intro k W m ⟨C, hC⟩ j n f t
  let W₁ : MultilinearMap ℂ (fun _ : Fin k => TN m) ℂ := W
  let W₂ := (W₁.mkContinuous C hC).restrictScalars ℝ
  have d (i : Fin k) : HasDerivAt (fun t : ℝ => toN m (cut j (t • n) f i)) (toN m (if j ≤ i then -(shiftT (t • n) (pd n (f i))) else 0)) t := by
    by_cases h : j ≤ i
    · simp only [cut, if_pos h]; exact shift_hasDerivAt m (f i) n t
    · simp only [cut, if_neg h]; exact hasDerivAt_const t (toN m (f i))
  have D := (HasFDerivAt.multilinear_comp W₂ fun i => (d i).hasFDerivAt).hasDerivAt
  refine D.congr_deriv ?_
  rw [Finset.sum_filter, ← Finset.sum_neg_distrib, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]
  change W (update (cut j (t • n) f) i (if j ≤ i then (-(shiftT (t • n) (pd n (f i))) : Test) else (0 : Test))) = _
  by_cases h : j ≤ i
  · rw [if_pos h, if_pos h, W.map_update_neg]
    congr 2
    funext l
    by_cases hl : l = i
    · subst hl; simp [cut, h]
    · simp [cut, hl]
  · rw [if_neg h, if_neg h, W.map_update_zero, neg_zero]

end Recon.Smooth

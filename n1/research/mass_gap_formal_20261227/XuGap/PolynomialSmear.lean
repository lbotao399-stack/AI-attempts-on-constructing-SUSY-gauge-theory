import XuGap.PolynomialIntegral
import XuGap.SliceExtension

/-!
# Identifying spectral smears with finite-input integrals on each leg
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)
variable (e : GapScale) {m : ℕ} {C : ℝ}
variable (h : SliceGrowth (A.corner e) m C)

def CoreField.testField := (polynomialOrbit (S := S) e h).field

theorem CoreField.test_entry (f : TimeTest) (j k : ℕ) (u v : H) :
    ⟪(S.sliceInput e j u : H),
      ((A.testField e h).smear f (S.sliceInput e k v) : H)⟫_ℂ =
    ∫ t, f t * ⟪(S.sliceInput e j u : H),A.intervalVector e k v t⟫_ℂ := by
  let T := A.testField e h
  let R := (S.rescale e).resolution
  have hq (l : ℕ) : (S.rescaledPieces e).piece l (S.sliceInput e k v) =
      if l = k then R.band k v else 0 := R.diagonal l k v
  have hv : R.band j (T.smear f (S.sliceInput e k v)) =
      (∫ t, f t • T.block j k t) (R.band k v) := by
    refine tendsto_nhds_unique (T.resolve f (S.sliceInput e k v) j)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hn)]
    · simp [hq]
    · intro l _ hl
      simp [hq,hl]
  have hi : Integrable (fun t => f t • T.block j k t) :=
    (polynomialOrbit (S := S) e h).table.integrable f j k
  change ⟪R.band j u,(T.smear f (S.sliceInput e k v) : H)⟫_ℂ = _
  rw [(S.rescale e).band_self,hv,operator_inner_integral hi]
  have he : S.sliceInput e k (R.band k v) = S.sliceInput e k v := by
    apply Subtype.ext
    exact (R.diagonal k k v).trans (if_pos rfl)
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,inner_smul_right]
  change f t * ⟪u,polynomialTable S e (A.corner e) j k t (R.band k v)⟫_ℂ = _
  rw [A.table_element,he]
  rfl

theorem CoreField.test_right (f : TimeTest) (k : ℕ) (v : H) :
    ((A.testField e h).smear f (S.sliceInput e k v) : H) = A.intervalMean e k v f := by
  apply S.slice_ext e
  intro j u
  rw [A.test_entry,intervalMean,← integral_inner (A.interval_integrable e k v f)]
  simp_rw [inner_smul_right]

theorem CoreField.test_left (f : TimeTest) (j : ℕ) (u : H) (x : S.resolution.smooth) :
    ⟪(S.sliceInput e j u : H),((A.testField e h).smear f x : H)⟫_ℂ =
      ⟪A.intervalBack e j u f,(x:H)⟫_ℂ := by
  have hs (k : ℕ) (v : H) :
      ⟪(S.sliceInput e j u : H),((A.testField e h).smear f (S.sliceInput e k v) : H)⟫_ℂ =
      ⟪A.intervalBack e j u f,(S.sliceInput e k v : H)⟫_ℂ := by
    rw [A.test_entry,intervalBack,← inner_conj_symm,← integral_inner (A.interval_conjugate e j u f),
      ← integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    rw [inner_smul_right,map_mul,starRingEnd_self_apply,inner_conj_symm]
    exact congrArg (f t * ·) ((A.atTime e t).reverse.formal (S.sliceInput e j u) (S.sliceInput e k v)).symm
  have ht := ((A.testField e h).smear_bound f).truncate x
  have hp : Tendsto (fun n => ((S.sliceIn e n).includeBand x : H)) atTop (𝓝 (x:H)) := by
    simpa only [S.sliceIn_sum,Submodule.coe_sum] using (S.rescale e).resolution.exhaustive x
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := (S.sliceInput e j u : H))).inner
    (𝕜 := ℂ) ht) (((tendsto_const_nhds (x := A.intervalBack e j u f)).inner
    (𝕜 := ℂ) hp).congr' (Eventually.of_forall fun n => by
      simp only [S.sliceIn_sum,map_sum,Submodule.coe_sum,inner_sum,hs]))

#print axioms XuGap.CoreField.test_entry
#print axioms XuGap.CoreField.test_right
#print axioms XuGap.CoreField.test_left

end XuGap

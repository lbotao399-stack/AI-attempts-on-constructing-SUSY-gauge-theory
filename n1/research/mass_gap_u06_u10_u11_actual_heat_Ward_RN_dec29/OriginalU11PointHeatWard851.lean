import XuGap.OriginalU11CompactPointWard851
import XuGap.OriginalU06HeatRestore851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped InnerProductSpace
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)
 (M:OriginalU06HeatFamily851 S)

omit [CompleteSpace H] in
theorem originalU11PointRead_heat851 (x:Momentum) {t:ℝ} (ht:0<t) (u v:H):
    originalU06Read851 M x (originalWordHeatMap851 S ht u) (originalWordHeatMap851 S ht v)=
      ⟪S.move (-x) u,M.matrix t (S.move (-x) v)⟫_ℂ := by
  have h (w:H):S.translate (-x) (originalWordHeatMap851 S ht w)=
      originalWordHeatMap851 S ht (S.move (-x) w) := by
    apply Subtype.ext
    change S.move (-x) (S.read (originalWordHeatSymbol851 t) w)=
      S.read (originalWordHeatSymbol851 t) (S.move (-x) w)
    rw [←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,
      (actualSpectralRead_commMove S (originalWordHeatBounded851 ht.le) (-x)).eq]
  change originalU06Origin851 M (S.translate (-x) (originalWordHeatMap851 S ht u))
    (S.translate (-x) (originalWordHeatMap851 S ht v))=_
  rw [h,h,originalU06Origin_heat851 M ht]

omit [CompleteSpace H] in
theorem originalU11PointRead_heatLimit851 (x:Momentum) (u v:S.resolution.smooth):
    Tendsto (fun n=>originalU06Read851 M x
      (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) u)
      (originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v))
      atTop (𝓝 (originalU06Read851 M x u v)) := by
  let p:=S.resolution.pieces.p (M.degree+2)
  let C:=originalU06OriginCost851 M
  let A : ℕ→S.resolution.smooth := fun n=>originalWordHeatMap851 S (originalWordHeatTime_pos851 n) u
  let B : ℕ→S.resolution.smooth := fun n=>originalWordHeatMap851 S (originalWordHeatTime_pos851 n) v
  have hA:Tendsto (fun n=>p (A n-u)) atTop (𝓝 0):=originalWordHeatMap_approx851 S u _
  have hB:Tendsto (fun n=>p (B n-v)) atTop (𝓝 0):=originalWordHeatMap_approx851 S v _
  let R:=originalU06Read851 M x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun n=>‖R (A n) (B n)-R u v‖) atTop (𝓝 0)
  refine squeeze_zero (g:=fun n=>
    C*p (A n-u)*p (B n-v)+C*p (A n-u)*p v+C*p u*p (B n-v))
    (fun _=>norm_nonneg _) (fun n=>?_) ?_
  · have hEq : R (A n) (B n)-R u v=
        R (A n-u) (B n-v)+R (A n-u) v+R u (B n-v) := by
      simp only [map_sub,LinearMap.sub_apply]
      ring
    rw [hEq]
    have h1:=originalU06Read_bound851 M x (A n-u) (B n-v)
    have h2:=originalU06Read_bound851 M x (A n-u) v
    have h3:=originalU06Read_bound851 M x u (B n-v)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  · simpa using ((((hA.const_mul C).mul hB).add ((hA.const_mul C).mul_const (p v))).add
      (hB.const_mul (C*p u)))

variable (K:OriginalU11RawFlux851 (V:=V) S) (N:OriginalU06HeatFamily851 S)
omit [CompleteSpace H] in
theorem originalU11HeatWard_toPoint851 (p:Bool) (q b:Module.End ℂ V)
    (hHeat:∀ (n:ℕ) (x:Momentum) (u v:V),
      (if p then
        ⟪S.move (-x) (K.read (b v)),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read u))⟫_ℂ+
        ⟪S.move (-x) (K.read v),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read (q u)))⟫_ℂ
      else
        ⟪S.move (-x) (K.read (b v)),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read u))⟫_ℂ-
        ⟪S.move (-x) (K.read v),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read (q u)))⟫_ℂ)=
        ⟪S.move (-x) (K.read v),N.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read u))⟫_ℂ)
    (x:Momentum) (u v:V):
    (if p then originalU06Read851 M x (K.read (b v)) (K.read u)+
        originalU06Read851 M x (K.read v) (K.read (q u))
       else originalU06Read851 M x (K.read (b v)) (K.read u)-
        originalU06Read851 M x (K.read v) (K.read (q u))) =
        originalU06Read851 N x (K.read v) (K.read u) := by
  have ha:=originalU11PointRead_heatLimit851 S M x (K.read (b v)) (K.read u)
  have hb:=originalU11PointRead_heatLimit851 S M x (K.read v) (K.read (q u))
  have hc:=originalU11PointRead_heatLimit851 S N x (K.read v) (K.read u)
  cases p
  · apply tendsto_nhds_unique (ha.sub hb)
    exact hc.congr' (Eventually.of_forall fun n=>by
      simp only [originalU11PointRead_heat851 S _ x (originalWordHeatTime_pos851 n)]
      exact (hHeat n x u v).symm)
  · apply tendsto_nhds_unique (ha.add hb)
    exact hc.congr' (Eventually.of_forall fun n=>by
      simp only [originalU11PointRead_heat851 S _ x (originalWordHeatTime_pos851 n)]
      exact (hHeat n x u v).symm)

#print axioms originalU11PointRead_heat851
#print axioms originalU11PointRead_heatLimit851
#print axioms originalU11HeatWard_toPoint851
end
end XuGap.NativeSchwartz

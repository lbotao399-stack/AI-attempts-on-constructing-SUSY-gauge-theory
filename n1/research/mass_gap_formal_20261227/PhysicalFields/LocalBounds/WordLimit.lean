import LocalBounds.WordPoint

/-!
A single energy form for every band of a limiting word. The off-band
extension uses the convergent weighted table, and on every positive
band its block agrees in operator norm with the limit of the actual
full-word compressions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H


def Compose.limitPoint (m : Motion s) (h : wholeBounds s W M n) : Point s :=
  weightedForm s (n+3) (wordTable m h)

theorem Compose.table_on_band (m : Motion s) (A : Point s) (he : 0 < e)
    {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    ⟪energyWeight s (A.order+3) u,tableValue m A 0 (energyWeight s (A.order+3) v)⟫_ℂ =
      A.form u v := by
  obtain ⟨i,hi,hj⟩ := ((s.trunc_fixed he.le hu).and (s.trunc_fixed he.le hv)).exists
  have zero (x : D) : m.move 0 x = x := by
    apply Subtype.ext
    change m.U 0 x = (x:H)
    rw [m.zero,ContinuousLinearMap.one_apply]
  rw [← hi,← hj]
  simp only [Sector.trunc,map_sum,sum_inner,inner_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simpa only [zero] using table_shell A m 0 (s.part_mem b u) (s.part_mem a v)

theorem Compose.table_compress (m : Motion s) (A : Point s) (he : 0 < e) :
    (weightedForm s (A.order+3) (tableValue m A 0)).block e = A.block e := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [Point.matrix _ he,Point.matrix _ he]
  exact table_on_band m A he (s.cut.core_fixed he.le x) (s.cut.core_fixed he.le y)

theorem Compose.limit_point_forms (m : Motion s) (h : wholeBounds s W M n)
    (he : 0 < e) {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    Tendsto (fun j => ⟪u,(W j).act v⟫_ℂ) atTop (𝓝 ((limitPoint m h).form u v)) := by
  let L : (OpH) →L[ℂ] ℂ := (innerSL ℂ (energyWeight s (n+3) u)).comp
    (ContinuousLinearMap.apply ℂ H (energyWeight s (n+3) v))
  refine ((L.continuous.tendsto _).comp (word_table_limit m h)).congr'
    (Eventually.of_forall fun j => ?_)
  exact table_on_band m (wordPoint h j) he hu hv

theorem Compose.limit_point_block (m : Motion s) (h : wholeBounds s W M n) (he : 0 < e) :
    Tendsto (fun j => cutAt s e (W j)) atTop (𝓝 ((limitPoint m h).block e)) := by
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete (h.2 e he).1
  have eq : V = (limitPoint m h).block e := by
    ext y
    apply ext_inner_left ℂ
    intro x
    let L : (OpH) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
    rw [Point.matrix _ he]
    refine tendsto_nhds_unique (((L.continuous.tendsto V).comp hV).congr'
      (Eventually.of_forall fun j => word_matrix s he (W j) x y)) ?_
    exact limit_point_forms m h he (s.cut.core_fixed he.le x) (s.cut.core_fixed he.le y)
  exact eq ▸ hV

theorem Compose.limit_point_value (m : Motion s) (h : wholeBounds s W M n) (he : 0 < e) :
    limUnder atTop (fun j => cutAt s e (W j)) = (limitPoint m h).block e :=
  (limit_point_block m h he).limUnder_eq

#print axioms XuGap.Compose.table_on_band
#print axioms XuGap.Compose.table_compress
#print axioms XuGap.Compose.limit_point_forms
#print axioms XuGap.Compose.limit_point_block
#print axioms XuGap.Compose.limit_point_value
end XuGap

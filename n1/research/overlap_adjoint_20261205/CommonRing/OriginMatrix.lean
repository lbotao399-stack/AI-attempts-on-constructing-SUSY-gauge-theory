import CommonRing.OriginWard
import XuGap.ActualFreePointWard
import XuGap.ActualDiagonalPointSingleBand
import XuGap.ActualPhysicalCompactSmearSplit
import XuGap.WeakOrigin

/-! The literal energy matrix at the origin determines the field on all real compact smears, and conversely. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000

variable {H Λ ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)
local notation "D" => J.resolution.smooth

def originMatrix (i : ι) (j k : ℕ) (u v : H) :=
  ⟪J.resolution.band j u,(Z.fields.form i).block 0 j k (J.resolution.band k v)⟫_ℂ

theorem matrix_limit (i : ι) (u v : D) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      originMatrix Z i j k u v) atTop (𝓝 ((Z.fields.form i).read 0 u v)) :=
  (Z.fields.form i).resolve 0 u v

theorem matrix_of_zero (i : ι)
    (h : ∀ f : OriginalRealCompactTest, (Z.fields.smear i f.val).act = 0)
    (j k : ℕ) (u v : H) : originMatrix Z i j k u v = 0 := by
  unfold originMatrix
  rw [← actualDiagonalPoint_singleBand]
  let a : D := ⟨J.resolution.band j u,J.resolution.band_smooth j u⟩
  let b : D := ⟨J.resolution.band k v,J.resolution.band_smooth k v⟩
  have hs : OriginValue (fun f => ⟪(a:H),((Z.fields.smear i f).act b:H)⟫_ℂ)
      ((Z.fields.form i).read 0 a b) :=
    ⟨fun x => (Z.fields.form i).read x a b,(Z.fields.form i).continuous _ _,rfl,
      fun f hf => (Z.fields.sample i f hf a b).symm⟩
  apply hs.eq OriginValue.empty
  intro f hf
  have h1 := h ⟨actualChartReal f,actualChartReal_compact f hf,actualChartReal_real f⟩
  have h2 := h ⟨actualChartImag f,actualChartImag_compact f hf,actualChartImag_real f⟩
  rw [← actualPhysicalCompactSmear_split Z i f hf,h1,h2,smul_zero,add_zero,
    LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]

theorem compact_of_matrix (i k : ι)
    (h : ∀ j l u v, originMatrix Z i j l u v = originMatrix Z k j l u v)
    (f : OriginalRealCompactTest) :
    (Z.fields.smear i f.val).act = (Z.fields.smear k f.val).act := by
  have e (u v : D) : (Z.fields.form i).read 0 u v = (Z.fields.form k).read 0 u v :=
    tendsto_nhds_unique (matrix_limit Z i u v)
      ((matrix_limit Z k u v).congr fun n => by simp_rw [h])
  apply core_operator_ext
  intro u v
  rw [Z.fields.sample i f.val f.property.1,Z.fields.sample k f.val f.property.1]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Z.read_origin i x,e,Z.read_origin]

#print axioms XuGap.NativeSchwartz.originMatrix
#print axioms XuGap.NativeSchwartz.matrix_limit
#print axioms XuGap.NativeSchwartz.matrix_of_zero
#print axioms XuGap.NativeSchwartz.compact_of_matrix
end XuGap.NativeSchwartz

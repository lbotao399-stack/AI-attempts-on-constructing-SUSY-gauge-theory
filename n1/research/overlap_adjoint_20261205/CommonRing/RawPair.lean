import CommonRing.CommonRead
import CommonRing.CommonTable
import CommonRing.Regroup

/-! The two lists are measured on exactly the product and the unvaried words
of the complex that supplies the Ward identity. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    (C : CommonRead F S ξ)

def CommonRead.column (i : S.I) : ℂ × E →ₗ[ℂ] ℂ :=
  (C.field (C.word i)).comp (sendWithUnit C.one C.inc)

structure RawPair where
  U : Type
  [ug : NormedAddCommGroup U]
  [um : NormedSpace ℂ U]
  [uf : FiniteDimensional ℂ U]
  angle : S.G → U
  hint : Integrable angle S.μ
  mean : U
  hmean : (∫ g, angle g ∂S.μ) = mean
  n : ℕ
  a : Fin n → ℝ → ℂ
  op : Fin n → U →ₗ[ℂ] ℂ × E
  detect : ∀ v, (∀ i, C.column i v = 0) → v = 0
  expansion : ∀ g i, Tendsto (fun t => C.product g t (C.word i) F.φ F.φ -
    ξ * C.field (C.word i) C.one - C.field (C.word i) (C.inc (S.act g (C.D t)))) atTop (𝓝 0)
  modes : ∀ g i, Tendsto (fun t => C.product g t (C.word i) F.φ F.φ -
    C.column i ((∑ j, a j t • op j) (angle g))) atTop (𝓝 0)

attribute [local instance] RawPair.ug RawPair.um RawPair.uf
variable {C} (B : RawPair C)

def RawPair.table : CommonPairTable C.separated where
  U := B.U
  angle := B.angle
  hint := B.hint
  mean := B.mean
  hmean := B.hmean
  n := B.n
  a := B.a
  op := B.op
  J := S.I
  test := C.column
  detect := B.detect
  raw i g t := C.product g t (C.word i) F.φ F.φ
  canonical g i := by
    simpa only [CommonRead.column,LinearMap.comp_apply,sendWithUnit_apply,map_add,
      map_smul,smul_eq_mul,SeparatedVariation.D,CommonRead.separated,sub_add_eq_sub_sub]
      using B.expansion g i
  modes := B.modes

#print axioms XuGap.NativeSchwartz.CommonRead.column
#print axioms XuGap.NativeSchwartz.RawPair
#print axioms XuGap.NativeSchwartz.RawPair.table
end XuGap.NativeSchwartz

import XuGap.OriginalU10SlabHeatStrong851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped NNReal InnerProductSpace
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
 (r0:ℝ) (h0:0<r0)
 (l s d:X→ℝ≥0) (y:X→Momentum)
include h0 in
/-- Fixed positive symmetric height gives all actual slab kernel point
norms controlled by the very same original matrix at that height. -/
theorem originalU10SlabKernelBound851 (x:X):
    ‖originalU10SlabPointKernel851 M (l x) (r0+s x) (d x) (y x)‖≤‖M.matrix r0‖:=by
  unfold originalU10SlabPointKernel851
  rw [M.compatibility r0 (s x) h0 (s x).property]
  have hh (t:ℝ≥0):‖S.read (originalWordHeatSymbol851 t)‖≤1:=originalU06HeatOp_norm851 S t.property
  let A:=S.read (originalWordHeatSymbol851 (s x))
  let L:=S.read (originalWordHeatSymbol851 (l x))
  let D:=S.read (originalWordHeatSymbol851 (d x))
  let Y:=S.move (y x)
  let Z:=S.move (-y x)
  have ha:‖A‖≤1:=hh _
  have hl':‖L‖≤1:=hh _
  have hd':‖D‖≤1:=hh _
  have hy':‖Y‖≤1:=S.move_contract _
  have hz':‖Z‖≤1:=S.move_contract _
  have hLeft {B C:H→L[ℂ]H}(hB:‖B‖≤1):‖B*C‖≤‖C‖:=
    (norm_mul_le B C).trans (by nlinarith [norm_nonneg C])
  have hRight {B C:H→L[ℂ]H}(hC:‖C‖≤1):‖B*C‖≤‖B‖:=
    (norm_mul_le B C).trans (by nlinarith [norm_nonneg B])
  have hLY:‖L*Y‖≤1:=(hLeft hl').trans hy'
  calc
    ‖L*Y*(A*M.matrix r0*A)*Z*D‖≤‖L*Y*(A*M.matrix r0*A)*Z‖:=hRight hd'
    _≤‖L*Y*(A*M.matrix r0*A)‖:=hRight hz'
    _≤‖A*M.matrix r0*A‖:=hLeft hLY
    _≤‖A*M.matrix r0‖:=hRight ha
    _≤‖M.matrix r0‖:=hLeft ha
variable [TopologicalSpace X] (hl:Continuous l) (hs:Continuous s)
 (hd:Continuous d) (hy:Continuous y)
include h0 hl hs hd hy in
/-- Strong continuity of literal point heat kernel acting on a vector.
The translation family is never asserted continuous in operator norm. -/
theorem originalU10SlabKernelCont851 (v:H):
    Continuous (fun x=>originalU10SlabPointKernel851 M (l x) (r0+s x) (d x) (y x) v):=by
  have he: (fun x=>originalU10SlabPointKernel851 M (l x) (r0+s x) (d x) (y x) v)=
    (fun x=>S.read (originalWordHeatSymbol851 (l x)) (S.move (y x)
      (S.read (originalWordHeatSymbol851 (s x)) (M.matrix r0
        (S.read (originalWordHeatSymbol851 (s x)) (S.move (-y x)
          (S.read (originalWordHeatSymbol851 (d x)) v))))))):=by
    funext x
    unfold originalU10SlabPointKernel851
    rw [M.compatibility r0 (s x) h0 (s x).property]
    simp only [ContinuousLinearMap.mul_apply]
  rw [he]
  apply originalU10SlabHeatCont851 S hl
  apply S.move_cont hy
  apply originalU10SlabHeatCont851 S hs
  apply (M.matrix r0).continuous.comp
  apply originalU10SlabHeatCont851 S hs
  apply S.move_cont hy.neg
  exact originalU10SlabHeatCont851 S hd continuous_const
#print axioms originalU10SlabKernelBound851
#print axioms originalU10SlabKernelCont851
end
end XuGap.NativeSchwartz

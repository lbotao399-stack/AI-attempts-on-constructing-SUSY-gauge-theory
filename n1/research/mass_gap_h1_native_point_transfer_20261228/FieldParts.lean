import D4Bridge.FieldAxis

/-! Integration by parts with one real compactly supported function and one
operator orbit. No differentiability of an unbounded field is needed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

theorem hook_compact_deriv {f : HookFn} (hf : HasCompactSupport f.val) (i : Fin 4) :
    HasCompactSupport (hookD i f).val :=
  hf.of_isClosed_subset (isClosed_tsupport _) (hookD_support i f)

theorem fieldAxis_parts {d : ℝ} (hd : 0 ≤ d) (v : V) (i : Fin 4) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    (∫ x, f.val x • fieldAxis C (currentPartial F i v) d x) =
      -∫ x, (hookD i f).val x • fieldAxis C v d x := by
  have a (g : HookFn) (hg : HasCompactSupport g.val) (w : V) :
      Integrable (fun x => g.val x • fieldAxis C w d x) :=
    ((hook_smooth g).continuous.smul (fieldAxis_cont C hd w)).integrable_of_hasCompactSupport
      hg.smul_right
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (v := hookUnit i)
    (f := f.val) (f' := (hookD i f).val)
    (g := fieldAxis C v d) (g' := fieldAxis C (currentPartial F i v) d)
    (a _ (hook_compact_deriv hf i) v) (a _ hf _) (a _ hf _)
    (fun x => (hook_diff f x).hasFDerivAt.hasLineDerivAt (hookUnit i))
    (fun x => fieldAxis_line C hd v x i)

#print axioms XuGap.NativeSchwartz.hook_compact_deriv
#print axioms XuGap.NativeSchwartz.fieldAxis_parts
end XuGap.NativeSchwartz

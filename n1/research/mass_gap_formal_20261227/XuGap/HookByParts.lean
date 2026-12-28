import XuGap.HookLocality
import XuGap.HookDivergence
import XuGap.HookStrip

/-!
# Apply the two tensor divergences inside the localized pairing

In each slot we start from the distributional derivative on the
whole product. Locality discards its spatial boundary contribution.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {K : Set Momentum}
    {A : HookFn →ₗ[ℝ] M} {R : ℝ}

theorem BoundaryLocal.contract (ha : BoundaryLocal K A) (hr : 0 < R)
    (hs : apart (hookShell R) K) (f : HookIdx → HookFn) (hf : ∀ i, InStrip R (f i)) :
    A (∑ i, hookSign i • hookD i (hookChi R * f i)) =
      A (hookChi R * (∑ i, hookSign i • hookD i (f i))) := by
  let L : HookFn →ₗ[ℝ] HookFn := Algebra.lmul ℝ HookFn (hookChi R)
  change _ = A (L _)
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl (fun i _ => congrArg (hookSign i • ·) ?_)
  exact ha.parts hr hs (hf i) i

theorem BoundaryLocal.stress (ha : BoundaryLocal K A) (hr : 0 < R)
    (hs : apart (hookShell R) K) (a : HookIdx → ℝ) (j k : HookIdx) :
    A (∑ i, hookSign i • hookD i (hookChi R *
      hookGrad.C (hookPotential R a) i j k)) =
      A (hookChi R * hookD k (hookGrad.w (hookPotential R a) j)) := by
  have e := ha.contract hr hs _ (fun i => hook_strip_C hr a i j k)
  exact e.trans (congrArg (fun z => A (hookChi R * z)) (hookGrad.first_div _ j k))

theorem BoundaryLocal.axial (ha : BoundaryLocal K A) (hr : 0 < R)
    (hs : apart (hookShell R) K) (a : HookIdx → ℝ) (i j : HookIdx) :
    A (∑ k, hookSign k • hookD k (hookChi R *
      hookGrad.C (hookPotential R a) i j k)) =
      A (hookChi R * hookGrad.curl (hookGrad.w (hookPotential R a)) i j) := by
  have e := ha.contract hr hs _ (fun k => hook_strip_C hr a i j k)
  exact e.trans (congrArg (fun z => A (hookChi R * z)) (hookGrad.last_div _ i j))

#print axioms XuGap.BoundaryLocal.contract
#print axioms XuGap.BoundaryLocal.stress
#print axioms XuGap.BoundaryLocal.axial

end XuGap

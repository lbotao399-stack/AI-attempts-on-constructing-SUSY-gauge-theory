import XuGap.OriginalShortFlatGraph851
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Pi
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {J A B:Type} [Fintype J] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
 (t:J→ℝ) (X:J→A→ₗ[ℂ]B)
/-- Real spin-blind lifted alias multiplier (including fixed sign). The
same t acts on both chiral spaces; no independent endpoint fitting. -/
def originalShortAliasUp851:A→ₗ[ℂ](J→A) where
  toFun x j:=(t j:ℂ) • x
  map_add' x y:=by funext j;exact smul_add _ _ _
  map_smul' c x:=by funext j;exact smul_comm _ _ _
def originalShortAliasDown851:(J→B)→ₗ[ℂ]B where
  toFun y:=∑ j,(t j:ℂ) • y j
  map_add' x y:=by simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x:=by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj;exact smul_comm _ _ _
def originalShortAliasFineGraph851:(J→A)→ₗ[ℂ](J→B) where
  toFun x j:=X j (x j)
  map_add' x y:=by funext j;exact (X j).map_add _ _
  map_smul' c x:=by funext j;exact (X j).map_smul _ _
/-- Literal actual coarse graph, with squared normalization of each
fine alias. Spin history(2) fixes this same linear map. -/
def originalShortAliasCoarseGraph851:A→ₗ[ℂ]B:=
  ∑ j,((t j:ℂ)^2) • X j
/-- Exact graph recursion without an extra projected end hypothesis:
Xc=D X U, where all three maps use the same literal history t/X. -/
theorem originalShortAliasGraph_eq851 (z:A):
    originalShortAliasCoarseGraph851 t X z=originalShortAliasDown851 t
      (originalShortAliasFineGraph851 X (originalShortAliasUp851 t z)):=by
  simp only [originalShortAliasCoarseGraph851,LinearMap.sum_apply,LinearMap.smul_apply,
    originalShortAliasDown851,originalShortAliasFineGraph851,originalShortAliasUp851,LinearMap.coe_mk,
    AddHom.coe_mk,map_smul,pow_two,mul_smul]
/-- The actual weighted graph on the same history is the composition of
the physical spin-blind rectangular columns and all fine graph aliases. -/
theorem originalShortAliasGraph_linear851:
    originalShortAliasCoarseGraph851 t X=(originalShortAliasDown851 t).comp
      ((originalShortAliasFineGraph851 X).comp (originalShortAliasUp851 t)):=by
  ext z;exact originalShortAliasGraph_eq851 t X z
#print axioms originalShortAliasGraph_eq851
#print axioms originalShortAliasGraph_linear851
end
end XuGap.NativeSchwartz

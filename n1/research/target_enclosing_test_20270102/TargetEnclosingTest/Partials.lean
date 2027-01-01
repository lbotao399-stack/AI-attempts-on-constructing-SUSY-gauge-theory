import GoT.Defs

/-! Use the Euclidean test convention in §3. The differentiation argument follows HookDerivative in the 4.32 library, specialized to the original complex Schwartz space. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def e (i : I4) : E4 := EuclideanSpace.single i 1

def d (i : I4) : Tst →L[ℂ] Tst :=
  (SchwartzMap.evalCLM ℂ E4 ℂ (e i)).comp (SchwartzMap.fderivCLM ℂ E4 ℂ)

theorem d_apply (i : I4) (f : Tst) (x : E4) :
    d i f x = fderiv ℝ f x (e i) := rfl

theorem d_germ (i : I4) {f g : Tst} {x : E4} (h : ⇑f =ᶠ[𝓝 x] ⇑g) :
    ⇑(d i f) =ᶠ[𝓝 x] ⇑(d i g) := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y t
  exact DFunLike.congr_fun t (e i)

theorem d_pair (i j : I4) (f : Tst) (x : E4) :
    d i (d j f) x = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
  have h := ((f.smooth ⊤).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have b := h.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) x (𝕜 := ℝ))
  change fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i) = _
  rw [b.fderiv]
  simp

theorem commute (i j : I4) (f : Tst) : d i (d j f) = d j (d i f) := by
  ext x
  rw [d_pair,d_pair]
  exact ((f.smooth ⊤).contDiffAt.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))).eq _ _

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.e
#print axioms TargetEnclosingTest.d
#print axioms TargetEnclosingTest.d_apply
#print axioms TargetEnclosingTest.d_germ
#print axioms TargetEnclosingTest.d_pair
#print axioms TargetEnclosingTest.commute

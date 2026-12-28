import XuGap.HookSupport

/-!
# Locality on the annulus

A single geometric condition works for every component and derivative
and every field localized in the given cone, including a product.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

theorem hookShell_apart {r R : ℝ} (hr : r < R) :
    apart (hookShell R) (localCone r) := by
  rintro x ⟨⟨ht,_⟩,hs⟩ y hy
  change ‖timePart y‖ + ‖spatialPart y‖ ≤ r at hy
  have h : ‖timePart x‖ ≤ R := ht
  have hlt : ‖timePart (x-y)‖ < ‖spatialPart (x-y)‖ := by
    rw [map_sub,map_sub]
    linarith [norm_sub_le (timePart x) (timePart y),
      norm_sub_norm_le (spatialPart x) (spatialPart y)]
  have he : ‖x-y‖^2 = ‖timePart (x-y)‖^2 + ‖spatialPart (x-y)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  have e : (x 0-y 0)^2 = ‖timePart (x-y)‖^2 := (sq_abs _).symm
  rw [he,e,two_mul]
  exact add_lt_add_left (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)) _

theorem cone_of_compact {K : Set Momentum} (hK : IsCompact K) :
    ∃ r : ℝ, K ⊆ localCone r := by
  obtain ⟨r,hr⟩ := hK.exists_bound_of_continuousOn
    (timePart.continuous.norm.add spatialPart.continuous.norm).continuousOn
  exact ⟨r,fun x hx => (le_abs_self _).trans (hr x hx)⟩

theorem hookShell_eventual {K : Set Momentum} (hK : IsCompact K) :
    ∀ᶠ R in atTop, apart (hookShell R) K := by
  obtain ⟨r,hr⟩ := cone_of_compact hK
  filter_upwards [eventually_gt_atTop r] with R hR
  exact fun x hx y hy => hookShell_apart hR x hx y (hr hy)

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- A pairing with a commutator. Only compact tests will be used.
Values on the other smooth functions can be assigned by a linear
extension, and never enter any hypothesis below. -/
def BoundaryLocal (K : Set Momentum) (A : HookFn →ₗ[ℝ] M) : Prop :=
  ∀ f : HookFn, HasCompactSupport f.val → apart (tsupport f.val) K → A f = 0

theorem BoundaryLocal.parts {K : Set Momentum} {A : HookFn →ₗ[ℝ] M}
    (ha : BoundaryLocal K A) {R : ℝ} (hr : 0 < R) (hs : apart (hookShell R) K)
    {f : HookFn} (hf : InStrip R f) (i : HookIdx) :
    A (hookD i (hookChi R * f)) = A (hookChi R * hookD i f) := by
  have he := hookChi_boundary hr hf i
  rw [hookD_mul,map_add,ha _ ((hookShell_compact R).of_isClosed_subset
    (isClosed_tsupport _) he) (fun x hx => hs x (he hx)),zero_add]

#print axioms XuGap.hookShell_apart
#print axioms XuGap.cone_of_compact
#print axioms XuGap.hookShell_eventual
#print axioms XuGap.BoundaryLocal.parts

end XuGap

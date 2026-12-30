import OddMinimum
import OddOrthogonal

/-!
# Removing the translation invariant part by finite convex averages
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set

theorem small_orbit (T : Theory) (u : T.H)
    (hz : ∀ w : T.H, (∀ y, T.U.trans y w = w) → ⟪w, u⟫_ℂ = 0) :
    (0 : T.H) ∈ closure (convexHull ℝ (Set.range (fun y => T.U.trans y u))) := by
  letI : InnerProductSpace ℝ T.H := InnerProductSpace.complexToReal
  let O : Set T.H := Set.range (fun y => T.U.trans y u)
  let K := closure (convexHull ℝ O)
  have k : Convex ℝ K := (convex_convexHull ℝ O).closure
  have ne : K.Nonempty := ⟨_, subset_closure (subset_convexHull ℝ O ⟨0,rfl⟩)⟩
  obtain ⟨v, hv, m⟩ := min_point ne isClosed_closure k
  have hvf (y : E4) : T.U.trans y v = v := by
    refine m (T.U.trans y v) ?_ ((T.U.trans y).norm_map v)
    let A := (T.U.trans y).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    refine orbit_image A (S := O) ?_ v hv
    rintro _ ⟨x, rfl⟩
    exact ⟨y+x, T.U.trans_add _ _ _⟩
  have z : ⟪v, v⟫_ℂ = 0 := by
    refine orthogonal_hull v (S := O) ?_ v hv
    rintro _ ⟨y, rfl⟩
    rw [Move.inner_trans, hvf, hz v hvf]
  rwa [inner_self_eq_zero.mp z] at hv

#print axioms OddLocal.small_orbit
end OddLocal

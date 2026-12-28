import XuGap.AngularLift
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {A B:Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
 [NormedAddCommGroup B] [InnerProductSpace ℂ B]
 (U:ℝ→B≃ₗᵢ[ℂ]B) (J:B→L[ℂ]B)
 (h0:∀ b,U 0 b=b) (hD:∀ b,HasDerivAt (fun t=>U t b) (J b) 0)
include h0 hD in
theorem actualCompactGenerator_skew (x y:B):
    ⟪x,J y⟫_ℂ+⟪J x,y⟫_ℂ=0:=by
  have h:HasDerivAt (fun t=>⟪U t x,U t y⟫_ℂ)
      (⟪U 0 x,J y⟫_ℂ+⟪J x,U 0 y⟫_ℂ) 0:=(hD x).inner ℂ (hD y)
  have h1:HasDerivAt (fun _ :ℝ=>⟪x,y⟫_ℂ) (0:ℂ) 0:=hasDerivAt_const _ _
  simp only [LinearIsometryEquiv.inner_map_map,h0] at h
  exact h.unique h1
variable (T:ℝ→A≃ₗᵢ[ℂ]A) (K:A→L[ℂ]A)
 (hT:∀ a,HasDerivAt (fun t=>T t a) (K a) 0)
 (d:B→L[ℂ]A) (hInter:∀ t b,d (U t b)=T t (d b))
include hD hT hInter in
theorem actualCompactGenerator_intertwines (b:B):d (J b)=K (d b):=by
  have h:HasDerivAt (fun t=>d (U t b)) (d (J b)) 0:=
    (d.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hD b)
  simp_rw [hInter] at h
  exact h.unique (hT (d b))
include hT in
theorem actualCompactGenerator_fixed (x:A) (hfixed:∀ t,T t x=x):K x=0:=by
  have h:=hT x
  simp_rw [hfixed] at h
  exact h.unique (hasDerivAt_const _ _)
#print axioms XuGap.actualCompactGenerator_skew
#print axioms XuGap.actualCompactGenerator_intertwines
#print axioms XuGap.actualCompactGenerator_fixed
end XuGap

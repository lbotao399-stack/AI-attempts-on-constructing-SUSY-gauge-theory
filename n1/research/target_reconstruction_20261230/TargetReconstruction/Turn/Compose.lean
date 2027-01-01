import TargetReconstruction.Turn.Nodes
import TargetReconstruction.Periodic.PointGeometry

/-! # `RotationFromDefect` from its parts -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-- The turn of a point, as a linear map with inverse. -/
def quarterMap (i j : Fin 4) (h : i ≠ j) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := quarterPoint i j
      invFun := quarterPoint j i
      map_add' := by
        intro x y; ext k; simp only [quarterPoint, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := by
        intro r x; ext k; simp only [quarterPoint, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      left_inv := by
        intro x; ext k; simp only [quarterPoint]
        by_cases a : k = i
        · subst a; simp
        · by_cases b : k = j
          · subst b; simp [h, a]
          · simp [a, b]
      right_inv := by
        intro x; ext k; simp only [quarterPoint]
        by_cases a : k = j
        · subst a; simp
        · by_cases b : k = i
          · subst b; simp [h.symm, a]
          · simp [a, b] }

theorem rotationFromDefect_of (hp : QuarterPoints) (hg : QuarterGenerate) (hs : QuarterSeparate) (hq : QuarterStep) : RotationFromDefect := by
  intro V _ _ o d c β N F S hd hc hS hF A B hAB
  refine (hg (fun A B => ∀ w w' : Word V, Separate d w → Turned o A B w w' → S w' = S w ∧ Separate d w') ?_ ?_ A B hAB · · · · |>.1)
  · intro w w' h t
    have e : w' = w := by
      clear h
      induction t with
      | nil => rfl
      | @cons a b u u' ab _ ih =>
        rw [ih]; congr 1
        refine Prod.ext ?_ ?_
        · rw [ab.1]
          have : ((1 : SL2), (1 : SL2)) = 1 := rfl
          rw [this, map_one]; rfl
        · ext x; exact ab.2 x x (by simp)
    subst e; exact ⟨rfl, h⟩
  · intro i j ne A B C D q ih w w'' h t
    let w' : Word V := w''.map fun e => (o.rot (C,D)⁻¹ e.1, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (quarterMap i j ne) e.2)
    have t1 : Turned o A B w w' := by
      unfold Turned at t ⊢
      rw [List.forall₂_map_right_iff]
      refine t.imp ?_
      rintro a b ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [h1, ← Module.End.mul_apply, ← map_mul]
        congr 2
        change (C,D)⁻¹ * ((C,D) * (A,B)) = (A,B)
        rw [inv_mul_cancel_left]
      · intro x x' hx
        change b.2 (quarterPoint i j x') = a.2 x
        refine h2 x _ ?_
        rw [hp i j ne C D q, hx]
        change C.val * (A.val * quaternion x * B.valᵀ) * D.valᵀ = (C.val * A.val) * quaternion x * (D.val * B.val)ᵀ
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    have t2 : Turned o C D w' w'' := by
      unfold Turned
      rw [List.forall₂_map_left_iff, List.forall₂_same]
      intro b _
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      · intro x x' hx
        change b.2 x' = b.2 (quarterPoint i j x)
        rw [← hp i j ne C D q] at hx
        have inj : Function.Injective quaternion := Periodic.Point.quat_inj
        rw [inj hx]
    obtain ⟨e1, s1⟩ := ih w w' h t1
    exact ⟨(hq V o d c β N F S hd hc hS hF i j ne C D q w' w'' s1 t2).trans e1, hs V o d i j ne C D q w' w'' s1 t2⟩

end
end TargetReconstruction

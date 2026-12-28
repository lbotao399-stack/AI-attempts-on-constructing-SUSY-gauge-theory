import ColorTransport

/-!
# The three-color word uses one absolutely convergent order
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance Op)
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
variable {n : ℕ} [NeZero n]
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp)
variable {T : Directions (Section α)} {a : Fin 3 → ℂ}
  {p : Site n ≃ α} {A : Config n}
variable {q : Site n ≃ β} {r : Site n ≃ γ}
variable {U : Directions (Section β)} {V : Directions (Section γ)}

theorem offset_subtract (k : ℕ) (A : Config n) (u v : Fields n) (z : Index) :
    offset k A (u-v) z = offset k A u z - offset k A v z := by
  have e (l : List Step) (x : Site n) :
      along A (asSite (u-v)) l x = along A (asSite u) l x - along A (asSite v) l x := by
    induction l generalizing x with
    | nil => rfl
    | cons s l ih =>
      rw [along,along,along,ih,map_sub]
  apply PiLp.ext
  intro x
  change multiplier k z (along A (asSite (u-v)) (shortest (winding z)) x) =
    multiplier k z (along A (asSite u) (shortest (winding z)) x) -
    multiplier k z (along A (asSite v) (shortest (winding z)) x)
  rw [e,multiplier_sub]

theorem word_additive (k : ℕ) (A : Config n) (u v : Fields n) :
    word k A (asSite (u+v)) = word k A (asSite u) + word k A (asSite v) := by
  apply sub_eq_iff_eq_add.mp
  rw [word_sum,word_sum,word_sum,←(lift_summable k A (u+v)).tsum_sub (lift_summable k A v),
    ←funext (offset_subtract k A (u+v) v),add_sub_cancel_right]

theorem word_palette (d : stepsMatch A p upper T) (e : stepsMatch A q lowerColor U)
    (f : stepsMatch A r neutral V) (k : ℕ) (u : Section α) (v : Section β) (w : Section γ) :
    word k A (asSite (palette p q r (u,v,w))) =
      palette p q r (fullWord T k u,fullWord U k v,fullWord V k w) := by
  rw [palette_apply,palette_apply,word_additive,word_additive,word_paint d,word_paint e,word_paint f]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.offset_subtract
#print axioms XuGap.MagneticGrid.word_additive
#print axioms XuGap.MagneticGrid.word_palette

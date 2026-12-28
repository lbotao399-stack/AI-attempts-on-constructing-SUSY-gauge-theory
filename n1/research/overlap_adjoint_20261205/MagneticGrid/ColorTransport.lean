import ColorPalette
import WordPrice

/-!
# Transport of an entire color component and every winding of the word
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 525000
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

def stepsMatch (A : Config n) (p : Site n ≃ α) (a : Fin 3 → ℂ)
    (T : Directions (Section α)) : Prop :=
  ∀ i (v : Section α) x, fiberAct (A (x,i)) (tint a (v (p (advance x i)))) =
    tint a (moveOne T (turnStep (i,true)) v (p x))

theorem move_cancel (T : Directions (Section α)) (i : Fin 4) (v : Section α) :
    moveOne T (turnStep (i,true)) (moveOne T (turnStep (i,false)) v) = v := by
  by_cases e : i=2 <;> simp [turnStep,opposite,moveOne,e]

theorem steps_signed (d : stepsMatch A p a T) (s : Step) (v : Section α) (x : Site n) :
    fiberAct (carry A x s) (tint a (v (p (neighbor x s)))) =
      tint a (moveOne T (turnStep s) v (p x)) := by
  rcases s with ⟨i,_|_⟩
  · change fiberAct (A (retreat x i,i))⁻¹ (tint a (v (p (retreat x i)))) = _
    apply (fiberAct (A (retreat x i,i))).injective
    rw [fiber_cancel]
    have e := d i (moveOne T (turnStep (i,false)) v) (retreat x i)
    rw [back_forward,move_cancel] at e
    exact e.symm
  · exact d i v x

theorem steps_along (d : stepsMatch A p a T) (l : List Step) (v : Section α) (x : Site n) :
    along A (asSite (paint p a v)) l x =
      tint a (ride T (l.map turnStep) v (p x)) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [along,ih,List.map_cons,ride_cons,steps_signed d]

theorem color_multiplier (a : Fin 3 → ℂ) (k : ℕ) (z : Index) (v : Spin) :
    multiplier k z (tint a v) = tint a (KOp k z v) := by
  apply PiLp.ext
  intro j
  have e : fromSpin (toSpin v) = v :=
    (LinearIsometryEquiv.ofSurjective toSpin spin_surjective).symm_apply_apply _
  change toSpin (KOp k z (fromSpin (tint a v j))) = _
  rw [tint_eval,map_smul,e,map_smul,map_smul,tint_eval]

theorem offset_paint (d : stepsMatch A p a T) (k : ℕ) (v : Section α) (z : Index) :
    offset k A (paint p a v) z = paint p a (spinPath T k v z) := by
  apply PiLp.ext
  intro x
  change multiplier k z (along A (asSite (paint p a v)) (shortest (winding z)) x) = _
  rw [steps_along d,color_multiplier,paint_at,spinPath,spinOp_apply]
  rfl

theorem word_paint (d : stepsMatch A p a T) (k : ℕ) (v : Section α) :
    word k A (asSite (paint p a v)) = paint p a (fullWord T k v) := by
  rw [word_sum]
  have h := (paint p a).toContinuousLinearMap.hasSum (word_series T k v)
  change HasSum (fun z => paint p a (spinPath T k v z)) (paint p a (fullWord T k v)) at h
  rw [funext (offset_paint d k v)]
  exact h.tsum_eq

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.move_cancel
#print axioms XuGap.MagneticGrid.steps_signed
#print axioms XuGap.MagneticGrid.steps_along
#print axioms XuGap.MagneticGrid.color_multiplier
#print axioms XuGap.MagneticGrid.offset_paint
#print axioms XuGap.MagneticGrid.word_paint

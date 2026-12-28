import LinkChange

/-!
# Site permutations and operator changes along arbitrary signed lists
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

variable {n : ℕ} [NeZero n]
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp)
variable {A B : Config n} {r C : ℝ}

def nearby (A B : Config n) (r : ℝ) : Prop :=
  ∀ (x : Site n) (i : Fin 4), ‖fundamental (A (x,i)) - fundamental (B (x,i))‖ ≤ r

theorem signed_chord (h : nearby A B r) (x : Site n) (s : Step) :
    ‖fundamental (carry A x s) - fundamental (carry B x s)‖ ≤ r := by
  unfold carry
  split
  · exact h _ _
  · exact (inv_chord (unitaryLink (A (retreat x s.1,s.1))) (unitaryLink (B (retreat x s.1,s.1)))
      (special_link _) (special_link _)).trans (h (retreat x s.1) s.1)

theorem forward_back (x : Site n) (i : Fin 4) : retreat (advance x i) i = x := by
  fin_cases i <;> simp [advance,retreat]

def stepPerm (s : Step) : Equiv.Perm (Site n) where
  toFun x := neighbor x s
  invFun x := neighbor x (s.1,!s.2)
  left_inv x := by cases s with | mk i b => cases b <;> simp [neighbor,back_forward,forward_back]
  right_inv x := by cases s with | mk i b => cases b <;> simp [neighbor,back_forward,forward_back]

def moveBy : List Step → Equiv.Perm (Site n)
  | [] => Equiv.refl _
  | s::l => (stepPerm s).trans (moveBy l)

theorem along_norm (A : Config n) (V : Site n → Fiber) (l : List Step) (x : Site n) :
    ‖along A V l x‖ = ‖V (moveBy l x)‖ := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [along,LinearIsometry.norm_map,ih]; rfl

def actionPrice (C : ℝ) : Prop :=
  ∀ (g h : SU2) (v : Fiber),
    ‖fiberAct g v - fiberAct h v‖ ≤ C*‖fundamental g - fundamental h‖*‖v‖

theorem along_chord (p : actionPrice C) (hc : 0 ≤ C) (h : nearby A B r)
    (V : Site n → Fiber) (l : List Step) (x : Site n) :
    ‖along A V l x - along B V l x‖ ≤ C*r*l.length*‖V (moveBy l x)‖ := by
  induction l generalizing x with
  | nil => simp [along]
  | cons s l ih =>
    rw [along,along]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (fiberAct (carry A x s) (along B V l (neighbor x s))) _).trans ?_
    rw [←map_sub,LinearIsometry.norm_map]
    have b := (p (carry A x s) (carry B x s) (along B V l (neighbor x s))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (signed_chord h x s) hc)
        (norm_nonneg _))
    rw [along_norm] at b
    refine (add_le_add (ih (neighbor x s)) b).trans_eq ?_
    rw [List.length_cons,Nat.cast_succ,
      show moveBy (s::l) x = moveBy l (neighbor x s) from rfl]
    ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.signed_chord
#print axioms XuGap.MagneticGrid.forward_back
#print axioms XuGap.MagneticGrid.along_norm
#print axioms XuGap.MagneticGrid.along_chord

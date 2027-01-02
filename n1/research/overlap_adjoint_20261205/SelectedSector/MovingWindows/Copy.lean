import MovingWindows.Open

/-! Use the literal ordered link factors, followed by the unchanged link. Internal fine copies are constant and crossing copies move only on their parent bond. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (motionCost motion_nn ordered slots)
open LocalRows (tau tau_nn)
open HeldChart (speed)
open AxialCopies (copied crosses center bond)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m l n N P : ℕ} [NeZero m] [NeZero l] {t t₀ W L D : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m} {e : Link m}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {J : Type} [Fintype J] (links : J ↪ Link (l*m))

def copyRate (N : ℕ) (W L : ℝ) := 2*(motionCost N N*(W*L))

theorem copy_nn (N : ℕ) (hw : 0 ≤ W) (hl : 0 ≤ L) : 0 ≤ copyRate N W L :=
  mul_nonneg (by norm_num) (mul_nonneg (motion_nn _ _) (mul_nonneg hw hl))

variable (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)

include ht lt hw hl le scale hz in
theorem raw (V : Config m) (b : tau P o e.1 ≤ L) :
    FrozenLog.angular N 0 t (motionCost N N*(W*L))
      (fun y => ordered (slots h) V 1 y e) := by
  have d := mul_nonneg hw hl
  have k := OrderedLinks.slots_le (WindowLog.normalized ht scale hz)
  have p := OrderedLinks.motion (e:=e) (L:=slots (WindowLog.normalize t h)) N ht.le lt d
    (fun A hA => (k A hA e).trans (mul_le_mul_of_nonneg_left b hw))
  rw [OrderedLinks.length] at p
  have v := FrozenLog.product p (FrozenLog.stationary N 0 (V e) ht.le) lt
    (mul_nonneg (motion_nn _ _) d) le_rfl
  rw [add_zero] at v
  rw [← RatioDerivatives.rotations ht]
  exact FrozenLog.faster v ht.le (mul_nonneg (motion_nn _ _) d)
    (mul_le_mul_of_nonneg_right (motion_le N le) d)

def copies (links : J ↪ Link (l*m)) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (w : Fin n → ℝ) (i : J) := copied l (center l) (ordered (slots h) V 1 w) (links i)

include ht lt hw hl le scale hz in
theorem moving (V : Config m) (bound : ∀ i, tau P o (bond l m (links i)).1 ≤ L) :
    (∀ i, ContinuousAt (fun w => copies links V h w i) 0) ∧
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i, speed N w t (copyRate N W L+1)
      (fun y => fundamental (copies links V h y i)) := by
  have d := mul_nonneg (motion_nn N N) (mul_nonneg hw hl)
  constructor
  · intro i
    by_cases a : crosses l m (center l) (links i).1 (links i).2
    · simp only [copies,copied,if_pos a]
      exact (OrderedLinks.continuous_ordered _).continuousAt
    simp only [copies,copied,if_neg a]
    exact continuousAt_const
  refine eventually_all.mpr fun i => nearby ht (copy_nn _ hw hl) ?_
  apply FrozenLog.from_angular
  by_cases a : crosses l m (center l) (links i).1 (links i).2
  · simp only [copies,copied,if_pos a]
    exact raw ht lt hw hl le scale hz V (bound i)
  simp only [copies,copied,if_neg a]
  exact FrozenLog.faster (FrozenLog.stationary _ _ _ ht.le) ht.le le_rfl d

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.copyRate
#print axioms XuGap.MovingWindows.copy_nn
#print axioms XuGap.MovingWindows.raw
#print axioms XuGap.MovingWindows.copies
#print axioms XuGap.MovingWindows.moving

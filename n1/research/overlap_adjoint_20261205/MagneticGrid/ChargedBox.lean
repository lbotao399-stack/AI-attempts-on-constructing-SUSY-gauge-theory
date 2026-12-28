import DiscreteBox
import SpinFree

/-!
# The two charged subspaces have complex dimensions at most two each
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 370000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {α β : Type} [Fintype α] [Fintype β]
open XuGap.MagneticSpin947 (Spin gamma g1 g2 g3 g4)
open XuGap.MagneticGammaHermitian947 (gammaLI)

def complementBound (T : Directions (Section α)) (s : ℝ) (v : Section α) : Prop :=
  s*‖v‖^2 ≤ 2*‖discreteSlash T v‖^2 + 5000*∑ i, ‖laplace (T i) v‖^2

theorem turn_bound (T : Directions (Section α)) (a : spinFree T) (s : ℝ) (v : Section α)
    (h : complementBound T s (layerTurn v)) : complementBound (reverseTwo T) s v := by
  unfold complementBound at h
  simp only [reverse_slash a,reversed_lap a,layerTurn_norm] at h
  exact h

def oriented (b : Bool) (T : Directions E) := if b then reverseTwo T else T

def inFrame (b : Bool) : Section α →ₗ[ℂ] Section α := if b then layerTurn else LinearMap.id

theorem orient_bound (T : Directions (Section α)) (a : spinFree T) (b : Bool) (s : ℝ)
    (v : Section α) (h : complementBound T s (inFrame b v)) :
    complementBound (oriented b T) s v := by
  cases b
  · exact h
  · exact turn_bound T a s v h

variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open XuGap.MagneticSpin947 (Spin)
open AddChar
variable {t d : ℕ} [NeZero r] [NeZero t]
variable (h : n=m*r) (g : n=d*t)

theorem box_spin : spinFree (boxSteps h g) := by
  intro i f u
  fin_cases i
  · change firstEdge (m:ZMod n) (spinOp f u) = spinOp f (firstEdge _ u)
    rw [firstEdge,weighted_spin]
  · change secondEdge r n (spinOp f u) = spinOp f (secondEdge r n u)
    rw [secondEdge,weighted_spin]
  · change (thirdEdge (-(d:ZMod n))).symm (spinOp f u) = _
    apply (thirdEdge (-(d:ZMod n))).injective
    change thirdEdge _ ((thirdEdge _).symm _) = thirdEdge _ (spinOp f ((thirdEdge _).symm u))
    rw [LinearIsometryEquiv.apply_symm_apply,thirdEdge,weighted_spin,
      LinearIsometryEquiv.apply_symm_apply]
  · change fourthEdge t n (spinOp f u) = spinOp f (fourthEdge t n u)
    rw [fourthEdge,weighted_spin]

omit [NeZero n] in
theorem box_speed (a : 32 ≤ n) (b : 1 ≤ m) (c : m ≤ 2) (h : n=m*r) :
    6*(n:ℝ)⁻¹^2 ≤ speed (n*r) ∧ speed (n*r) ≤ 1/16 := by
  have an : (32:ℝ) ≤ n := by exact_mod_cast a
  have bm : (1:ℝ) ≤ m := by exact_mod_cast b
  have cm : (m:ℝ) ≤ 2 := by exact_mod_cast c
  have hn : (0:ℝ)<n := by linarith
  have hr : (0:ℝ)<r := by exact_mod_cast NeZero.pos r
  have e : (n:ℝ) = m*(r:ℝ) := by exact_mod_cast h
  have s : speed (n*r) = 2*Real.pi*m*(n:ℝ)⁻¹^2 := by
    rw [speed,Nat.cast_mul]
    field_simp
    nlinarith only [congrArg (fun z : ℝ => Real.pi*z) e]
  rw [s]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [Real.pi_gt_three]
  · rw [inv_pow,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_lt_four,Real.pi_pos]

def testCharge (b : Bool) := (testBox h g).comp (inFrame b)

theorem charge_result (a : 32 ≤ n) (e : Even n) (hm : m=1) (hd : d=2)
    (b : Bool) (v : Layer n) (test : testCharge h g b v = 0) :
    complementBound (oriented b (boxSteps h g)) (6*(n:ℝ)⁻¹^2) v := by
  apply orient_bound _ (box_spin h g)
  obtain ⟨lp,up⟩ := box_speed a (by omega) (by omega) h
  obtain ⟨lq,uq⟩ := box_speed a (by omega) (by omega) g
  exact discrete_box_bound h g up uq e (by positivity) lp lq _ test

theorem charge_size (a : 32 ≤ n) (hm : m=1) (hd : d=2) :
    finrank ℂ (ChargedRead (straight h) (reversed g)) ≤ 2 := by
  obtain ⟨_,up⟩ := box_speed a (by omega) (by omega) h
  obtain ⟨_,uq⟩ := box_speed a (by omega) (by omega) g
  exact (box_rank h g up uq).trans (by rw [hm,hd])

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.turn_bound
#print axioms XuGap.MagneticGrid.orient_bound
#print axioms XuGap.MagneticGrid.box_spin
#print axioms XuGap.MagneticGrid.box_speed
#print axioms XuGap.MagneticGrid.charge_result
#print axioms XuGap.MagneticGrid.charge_size

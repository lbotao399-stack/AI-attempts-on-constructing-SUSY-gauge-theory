import SignedSteps

/-!
# A path remainder with no upper restriction on the number of windings
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualMagneticPathTransport (displacement)
variable {n : ℕ} [NeZero n] {A : Config n} {V : Site n → Fiber}
    {W : Fin 4 → Site n → Fiber} {C : ℝ}

def along (A : Config n) (V : Site n → Fiber) : List Step → Site n → Fiber
  | [],x => V x
  | s::l,x => fiberAct (carry A x s) (along A V l (neighbor x s))

def linearTerm (W : Fin 4 → Site n → Fiber) : List Step → Site n → Fiber
  | [],_ => 0
  | s::l,x => (dir s * (n:ℝ)⁻¹) • W s.1 x + linearTerm W l x

omit [NeZero n] in
theorem term_sum (W : Fin 4 → Site n → Fiber) (l : List Step) (x : Site n) :
    linearTerm W l x = (n:ℝ)⁻¹ •
      ∑ i : Fin 4, ((displacement stepVector l i:ℤ):ℝ) • W i x := by
  induction l with
  | nil => simp [linearTerm,displacement]
  | cons s l ih =>
    have t : displacement stepVector (s::l) = stepVector s + displacement stepVector l := by
      simp [displacement]
    rw [linearTerm,ih,t]
    simp only [Pi.add_apply,Int.cast_add,add_smul,Finset.sum_add_distrib,smul_add]
    congr 1
    rw [Finset.sum_eq_single s.1]
    · rw [smul_smul,mul_comm]
      simp [stepVector,dir]
    · intro i _ e
      simp [stepVector,e]
    · simp

theorem term_step (p : forwardAccurate A V W C) (hc : 0 ≤ C)
    (x : Site n) (s : Step) (l : List Step) :
    ‖fiberAct (carry A x s) (linearTerm W l (neighbor x s)) - linearTerm W l x‖ ≤
      l.length * (C*(n:ℝ)⁻¹^2) := by
  induction l with
  | nil => simp [linearTerm]
  | cons a l ih =>
    rw [linearTerm,linearTerm,map_add,act_real,add_sub_add_comm,←smul_sub]
    refine (norm_add_le _ _).trans ?_
    have d : |dir a| = 1 := by unfold dir; split <;> norm_num
    rw [norm_smul,Real.norm_eq_abs,abs_mul,d,one_mul,abs_of_nonneg (mesh_range n).1]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((signed_step p hc x s).2 a.1) (mesh_range n).1)
      ih).trans_eq (by rw [List.length_cons]; push_cast; ring)

theorem path_error (p : forwardAccurate A V W C) (hc : 0 ≤ C)
    (l : List Step) (x : Site n) :
    ‖along A V l x - V x - linearTerm W l x‖ ≤
      2*C*(n:ℝ)⁻¹^2*(l.length:ℝ)^2 := by
  induction l generalizing x with
  | nil => simp [along,linearTerm]
  | cons a l ih =>
    let g := fiberAct (carry A x a)
    let y := neighbor x a
    have e : along A V (a::l) x - V x - linearTerm W (a::l) x =
        g (along A V l y - V y - linearTerm W l y) +
        (g (V y) - V x - (dir a * (n:ℝ)⁻¹) • W a.1 x) +
        (g (linearTerm W l y) - linearTerm W l x) := by
      rw [along,linearTerm,map_sub,map_sub]
      unfold g y
      abel
    rw [e]
    have first := (g.norm_map _).trans_le (ih y)
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add first (signed_step p hc x a).1))
      (term_step p hc x a l)).trans ?_)
    · rw [List.length_cons]
      push_cast
      nlinarith only [show 0 ≤ C*(n:ℝ)⁻¹^2*l.length by positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.term_sum
#print axioms XuGap.MagneticGrid.term_step
#print axioms XuGap.MagneticGrid.path_error

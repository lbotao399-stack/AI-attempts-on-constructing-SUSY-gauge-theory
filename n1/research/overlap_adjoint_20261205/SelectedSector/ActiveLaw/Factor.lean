import ActiveLaw.Inherited

/-! The scalar extraction in (11.4) keeps all three real colors and each frozen link once. This calculation uses a specified positive reference determinant and a positive Haar density at the origin. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix
open PhysicalWindows (Coordinate activeSet liveLinks frozen frame_union frame_disjoint)
open WindowLog (blockTrace)
open scoped Matrix.Norms.Operator

variable {l m : ℕ} [NeZero l] [NeZero m] {g J : ℝ}
    {X : Type} [Fintype X] [DecidableEq X]
    {A C D : Matrix (X × Fin 3) (X × Fin 3) ℝ}

def scale (g J : ℝ) := Real.sqrt (2*Real.pi*g^2)^3 * J

theorem count (l m : ℕ) [NeZero l] [NeZero m] (o : ActualNativeFaceSelectorBall851.Index)
    (s : Finset (ActualNativeFaceSelectorBall851.Site m)) (tree : Finset (Link (l*m))) (r : ℝ) :
    (activeSet (liveLinks l m o s tree r)).card = (liveLinks l m o s tree r).card*3 ∧
    (Finset.univ \ tree).card = (liveLinks l m o s tree r).card + (frozen l m o s tree r).card := by
  refine ⟨by simp [activeSet],?_⟩
  rw [← Finset.card_union_of_disjoint frame_disjoint,frame_union]

theorem log_ratio {a b : ℝ} {n f : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hj : 0 < J) :
    Real.log ((Real.sqrt (2*Real.pi*g^2)^(n*3) * Real.sqrt a * J^n) /
      (scale g J^(n+f) / Real.sqrt b)) =
      -(f:ℝ)*Real.log (scale g J) + (Real.log a + Real.log b)/2 := by
  have k : 0 < Real.sqrt (2*Real.pi*g^2) := by positivity
  have t : 0 < scale g J := by unfold scale; positivity
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_sqrt ha.le,
    Real.log_div (by positivity) (by positivity),Real.log_sqrt hb.le]
  simp only [Real.log_pow,scale,Real.log_mul (by positivity : Real.sqrt (2*Real.pi*g^2)^3 ≠ 0)
    hj.ne',Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  ring

theorem extraction {n f : ℕ} (a : A.PosDef) (c : C.PosDef) (d : D.PosDef)
    (small : ‖A*C-1‖ < 1) (hg : 0 < g) (hj : 0 < J) :
    Real.log ((Real.sqrt (2*Real.pi*g^2)^(n*3) * Real.sqrt C.det * J^n) /
      (scale g J^(n+f) / Real.sqrt D.det)) =
      -(f:ℝ)*Real.log (scale g J) - (Real.log A.det - Real.log D.det)/2 +
        (∑ x, ∑' k : ℕ, (-1:ℝ)^k / ((k:ℝ)+1) * blockTrace ((A*C-1)^(k+1)) x)/2 := by
  rw [log_ratio c.det_pos d.det_pos hg hj,WindowLog.blocks_covariance a c small]
  ring

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.scale
#print axioms XuGap.ActiveLaw.count
#print axioms XuGap.ActiveLaw.log_ratio
#print axioms XuGap.ActiveLaw.extraction

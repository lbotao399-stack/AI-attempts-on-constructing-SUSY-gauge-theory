import SelectedSector.GroundHeatPair

/-! Ordered two- and four-letter experiments at independent test
width and waiting time. The adjoint letters appear in reverse
order. The lattice law need not satisfy reflection positivity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}

def originPair (i : Bool × W) : List (Node (Bool × W)) :=
  [⟨i,0,0,0⟩,⟨i,0,0,0⟩]

def reflectedPair (i : Bool × W) (j : Bool × W) (n : ℕ) : List (Node (Bool × W)) :=
  [⟨j,0,0,0⟩,⟨j,0,0,n⟩,⟨i,0,0,0⟩,⟨i,0,0,0⟩]

omit [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Countable J] in
theorem origin_read (M : Bool × W → OriginalU06HeatFamily851 S)
    (h : ℕ) (u : H) :
    walk M h u (originPair i) =
    (M i).matrix (originalWordHeatTime851 h) ((M i).matrix (originalWordHeatTime851 h) u) := by
  simp only [originPair,walk,Node.op,map_zero,JointSpectrum.transport_zero,step_zero,
    one_mul,mul_one]

def Primary.reverseLabel (i : Bool × W) : Bool × W := (i.1,R.flip i.1 i.2)

omit [Countable J] in
theorem Primary.reflected_read (i : Bool × W) (h n : ℕ) :
    ⟪(R.Ω:H),walk R.M h R.Ω (reflectedPair i (R.reverseLabel i) n)⟫_ℂ =
      ⟪walk R.M h R.Ω (originPair i),euclideanStep S n (walk R.M h R.Ω (originPair i))⟫_ℂ := by
  have e (u v : H) :
      ⟪u,(R.M (R.reverseLabel i)).matrix (originalWordHeatTime851 h) v⟫_ℂ =
      ⟪(R.M i).matrix (originalWordHeatTime851 h) u,v⟫_ℂ :=
    (R.adjoint i _ (originalWordHeatTime_pos851 h) u v).trans (inner_conj_symm _ _)
  rw [origin_read]
  simp only [reflectedPair,walk,Node.op,map_zero,JointSpectrum.transport_zero,step_zero,
    one_mul,mul_one,ContinuousLinearMap.mul_apply,e]

theorem Primary.reflected_limit (hc : Chiral R.fields i) (h : ℕ)
    {a : OriginalRealCompactTest} (ha : (∫ x, a.val x) = 1) :
    Tendsto (fun n => ⟪(R.Ω:H),walk R.M h R.Ω (reflectedPair i (R.reverseLabel i) n)⟫_ℂ)
      atTop (𝓝 ((‖S.cut 0 (ordered R.fields i a a)‖^2 : ℝ) : ℂ)) := by
  simp_rw [R.reflected_read]
  have e := step_weight S (walk R.M h R.Ω (originPair i))
  rw [origin_read,R.ground_pair hc (originalWordHeatTime_pos851 h) ha] at e
  simpa only [origin_read] using e

#print axioms XuGap.SelectedSector.originPair
#print axioms XuGap.SelectedSector.reflectedPair
#print axioms XuGap.SelectedSector.origin_read
#print axioms XuGap.SelectedSector.Primary.reverseLabel
#print axioms XuGap.SelectedSector.Primary.reflected_read
#print axioms XuGap.SelectedSector.Primary.reflected_limit
end XuGap.SelectedSector

import SelectedSector.ChargeKernel
import SelectedSector.Current

/-! One nonzero odd smooth vector from the literal curl suffices
to separate all real supercharges at once. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)
variable (hd : 0 < d) (hm : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    {u : WeylPair} (hu : u ≠ 0)

theorem grade_odd (u : WeylPair) :
    (hermitian Z u).act * Z.fields.grade.core = -(Z.fields.grade.core * (hermitian Z u).act) := by
  simp only [hermitian,ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Z.fields.oddQ,Z.fields.oddBar,
    smul_neg,neg_add]

theorem grade_graph (u : WeylPair) :
    ((hermitian Z u).closure S.resolution.dense).Stable Z.fields.grade.sign
      (-Z.fields.grade.sign) := by
  apply (hermitian Z u).reduces
  intro v
  refine ⟨Z.fields.grade.core v,rfl,?_⟩
  rw [←Module.End.mul_apply,grade_odd]
  rfl

theorem odd_ground (v : S.resolution.smooth) (hv : Z.fields.grade.core v = -v) :
    S.cut 0 v = 0 := by
  have hg : Z.fields.grade.sign (v:H) = -(v:H) := congrArg Subtype.val hv
  have h : ⟪(Z.fields.vacuum:H),(v:H)⟫_ℂ = -⟪(Z.fields.vacuum:H),(v:H)⟫_ℂ := by
    calc
      _ = ⟪Z.fields.grade.sign Z.fields.vacuum,(v:H)⟫_ℂ := by rw [Z.fields.evenVacuum]
      _ = _ := by rw [←ContinuousLinearMap.adjoint_inner_right,Z.fields.grade.hermitian,
                    hg,inner_neg_right]
  have hz : ⟪(Z.fields.vacuum:H),(v:H)⟫_ℂ = 0 := by linear_combination (1/2:ℂ) * h
  rw [S.vacuum_projection Z.fields.vacuum Z.fields.normalized Z.ground Z.unique,hz,zero_smul]

theorem real_difference (u w : WeylPair) :
    (hermitian Z (u-w)).act = (hermitian Z u).act - (hermitian Z w).act := by
  simp only [hermitian,ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,
    map_sub,Pi.sub_apply,sub_smul]
  abel

include hd hm in
theorem odd_separates (v : S.resolution.smooth) (hv : Z.fields.grade.core v = -v) (hn : v ≠ 0) :
    Function.Injective (fun u => (hermitian Z u).act v) := by
  intro u w h
  by_contra he
  have hk : Z.coreQ (u-w) v + Z.coreBar (u-w) v = 0 := by
    change (hermitian Z (u-w)).act v = 0
    rw [real_difference,LinearMap.sub_apply,sub_eq_zero]
    exact h
  have hc := core_kernel Z hd hm (sub_ne_zero.mpr he) v hk
  rw [odd_ground Z v hv] at hc
  exact hn (Subtype.ext hc.symm)

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {F : ContinuumFields S.resolution (Bool × W)}

theorem Laws.state (N : Laws J F) :
    ∃ v : S.resolution.smooth, v ≠ 0 ∧ F.grade.core v = -v := by
  obtain ⟨f,hf⟩ := N.faithful.curl J.B J.evenB J.live
  rw [N.tags.read] at hf
  have hp : ∃ v, (F.smear (true,bar 1 J.B) f.val).act v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨v,hv⟩ := hp
  exact actualOriginalOddState F (N.tags.parity (true,bar 1 J.B)) f.val v hv

#print axioms XuGap.SelectedSector.grade_odd
#print axioms XuGap.SelectedSector.grade_graph
#print axioms XuGap.SelectedSector.odd_ground
#print axioms XuGap.SelectedSector.real_difference
#print axioms XuGap.SelectedSector.odd_separates
#print axioms XuGap.SelectedSector.Laws.state
end XuGap.SelectedSector

import CommonRing.VacuumProbes
import CommonRing.ObservedSquare
import CommonRing.ChiralCut
import XuGap.ActualFaithfulLabelForms

/-! Compare a single scalar angular measurement with finite energy matrix
elements of the literal unshifted field. Test weights may depend on tolerance.
No uniform control over the two energy windows or angular coordinates. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {s one : V} (sc : PointScalar F s)
    (un : ScalarIdentity F one) (hn : C.normalizedUnit one)
local notation "Ω" => Z.fields.vacuum

theorem literal_cut (Z : ContinuumSector J Λ ι) (K : ActualOperators8Labels Z.fields)
    (A : ActualFreeFZAnchors Z.fields) (D : ActualFreeLabelClosure Z.fields) (i : ι) (e : ℝ) :
    (actualFaithfulChart Z K A D).full (actualFaithfulLabel Z K A i) e =
      physicalPoint (Z.fields.form i) e 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [MultipletChart.split,ContinuousLinearMap.add_apply,inner_add_right]
  let X := actualFaithfulChart Z K A D
  let x := actualFaithfulLabel Z K A i
  change ⟪u,physicalPoint (Z.fields.form (X.label false x)) e 0 v⟫_ℂ +
    ⟪u,physicalPoint (Z.fields.form (X.label true x)) e 0 v⟫_ℂ = _
  rw [physicalPoint_element,physicalPoint_element,physicalPoint_element]
  exact actualFaithfulLabel_full_read Z K A D i 0 _ _

variable [MeasurableSpace Λ] (a : ScalarReference C s) (i : ι)
attribute [local instance] AngularReference.norm AngularReference.inner AngularReference.dim AngularReference.finite

def CutSamples : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : a.angle.I →₀ ℂ,
    Calibrated a.angle.O s a.angle.sep C.mean w ∧
    ∃ᶠ t in atTop, ∃ e d : ℝ, 0 ≤ e ∧ 0 ≤ d ∧ ∃ f : FourMomentum → ℂ,
      BoundedSymbol f ∧ f 0 = 1 ∧
      dist (∑ j ∈ w.support, w j * a.angle.ρ.meanTest a.angle.L s () j t)
        ⟪(Ω:H),physicalPoint (Z.fields.form i) e 0
          (J.read f (physicalPoint (Z.fields.form i) d 0 Ω))⟫_ℂ < ε

variable (actual : ∀ e, C.full s e = physicalPoint (Z.fields.form i) e 0)

include sc actual in
theorem cut_samples_of_empty (h : EmptyShell C a.angle.sep a.angle.L s) :
    CutSamples a i := by
  classical
  obtain ⟨j,hj,ht⟩ := empty_shell_read sc h a.angle.ρ
  intro ε he
  refine ⟨Finsupp.single j 1,fun k => ?_,?_⟩
  · simp [Finsupp.support_single_ne_zero _ one_ne_zero,hj]
  · apply Eventually.frequently
    filter_upwards [ht] with t htest
    refine ⟨0,0,le_rfl,le_rfl,energySymbol 0,energySymbol_bounded 0,if_pos le_rfl,?_⟩
    rw [← actual, chiral_cut C sc le_rfl le_rfl (energySymbol_bounded 0) (if_pos le_rfl)]
    simpa [Finsupp.support_single_ne_zero _ one_ne_zero,htest] using he

include sc un hn actual in
theorem square_of_samples (h : CutSamples a i) {ξ : ℂ}
    (relation : ∀ c : FinitePart, ∃ w, a.angle.O.collision c s - ξ • one =
      F.rightHook.q (spinUnit 1) w) : (C.mean s)^2 = ξ := by
  have hm (c : FinitePart) : C.mean (a.angle.O.collision c s) = ξ := by
    obtain ⟨v,hv⟩ := relation c
    have e := congrArg C.mean hv
    rw [show F.rightHook.q (spinUnit 1) = F.bar 1 from spinColumn_unit F.bar 1,
      map_sub,map_smul,smul_eq_mul,vacuum_unit un hn,mul_one,vacuum_bar C] at e
    exact sub_eq_zero.mp e
  by_contra hd
  have hp := half_pos (dist_pos.mpr hd)
  obtain ⟨w,hw,ht⟩ := h _ hp
  obtain ⟨t,⟨e,d,he,hd',f,hf,hz,heq⟩,ht'⟩ :=
    (ht.and_eventually (Metric.tendsto_nhds.mp (hw.limit a.angle.ordered.scalar hm) _ hp)).exists
  rw [← actual,← actual,chiral_cut C sc he hd' hf hz,dist_comm] at heq
  exact (lt_irrefl _ : ¬ dist ((C.mean s)^2) ξ < dist ((C.mean s)^2) ξ)
    ((dist_triangle _ _ _).trans_lt ((add_lt_add heq ht').trans_eq (add_halves _)))

#print axioms XuGap.NativeSchwartz.literal_cut
#print axioms XuGap.NativeSchwartz.CutSamples
#print axioms XuGap.NativeSchwartz.cut_samples_of_empty
#print axioms XuGap.NativeSchwartz.square_of_samples
end XuGap.NativeSchwartz

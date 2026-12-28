import XuGap.AxialMatrix
import XuGap.OneMultiplet

/-!
# From the axial vector to the odd boost of the physical supercurrent
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {u y : WeylPair} {T : SpinFrame Z u y}
    (j : ∀ i k, C.HasParity false (F.J i k))

theorem PointMultiplet.current_axial (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair) :
    F.rayCurrent u =
      (-1/(2*F.cX)) • F.rightHook.q (conj u) (F.axialState (u,conj u)) := by
  have k : F.axialState (u,conj u) = spinEval u (fun i => F.rightHook.j i (conj u)) := by
    simp only [axialState,axialForm,spinColumn,HookFrame.j,rightHook,spinEval,LinearMap.coe_mk,
      AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply]
  rw [F.ray_read,k,spinEval_map]
  unfold polarA spinEval
  module

include j in
theorem MultipletChart.current_parity (u : WeylPair) :
    C.HasParity true (F.rayCurrent u) := by
  rw [F.current_axial]
  exact ((MultipletChart.axial_parity j u).polarBar (conj u)).scale _

include j in
theorem MultipletChart.current_variation (u : WeylPair) {c : ℝ} (hc : 0 < c) :
    C.full (F.rayCurrent u) c = ((-1/(2*F.cX)) •
      variationSlice (Z.columnBar physicalUnit u) (C.full (F.axialState (u,conj u)))) c := by
  rw [F.current_axial,map_smul,Pi.smul_apply,Pi.smul_apply,
    C.polar_bar (MultipletChart.axial_parity j u).1 _ hc.le,starRingEnd_self_apply,
    Z.reference_bar]
  rfl

include j in
theorem SpinFrame.component.current
    (h : T.component C 1 (F.axialState (u,conj u)) (F.axialState (y,conj y))) :
    T.unitTurn (3/2) (C.full (F.rayCurrent u)) (C.full (F.rayCurrent y)) := by
  have k := h.fixed.right.scale (-1/(2*F.cX))
  rw [show (1:ℝ)+1/2=3/2 by norm_num] at k
  intro E b c i l hb hc hi hl wi wl
  rw [MultipletChart.current_variation j _ hc,MultipletChart.current_variation j _ hb]
  exact k E hb hc hi hl wi wl

include j in
theorem MultipletChart.current_boost (a : C.axialFrames) (P : CapLift Z.action)
    (hu : spinRay u 0 = 1) :
    ∃ K, ∀ E : GapScale, Nonempty (OddBoost E (3/2) K
      (fun x => J.fullShift E x (C.full (F.rayCurrent u) E))) := by
  obtain ⟨y,T,h⟩ := a u hu
  obtain ⟨K,⟨B⟩⟩ := (h.current j).odd_family (C.full_coherent _) (C.full_coherent _) P
    (Classical.choice ((MultipletChart.current_parity j y).fixed zero_lt_one)).outer
  refine ⟨K,fun E => ?_⟩
  rw [← J.physical_orbit (C.full (F.rayCurrent u)) E.property.1]
  exact ⟨B.frame E E.property.1 E.property.2⟩

#print axioms XuGap.PointMultiplet.current_axial
#print axioms XuGap.MultipletChart.current_parity
#print axioms XuGap.MultipletChart.current_variation
#print axioms XuGap.SpinFrame.component.current
#print axioms XuGap.MultipletChart.current_boost

end XuGap

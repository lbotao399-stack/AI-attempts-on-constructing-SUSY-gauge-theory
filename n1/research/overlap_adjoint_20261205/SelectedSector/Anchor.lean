import SelectedSector.Raw
import SelectedSector.Collision

/-! One fixed unit-mass member of the original compact roster, on the
same label. The pair need not occur in the roster. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {U : ∀ l, Raw (T l) W L}
    {R : Roster C T (fun l => (U l).fields)}
variable {s : W} {a : OriginalRealCompactTest}

def Anchored (C : Common S F Λ) (s : W) (a : OriginalRealCompactTest) : Prop :=
  ∃ i, C.r i = [⟨(false,s),a.val,a.property.1⟩]

omit [AddCommGroup W] [Module ℂ W] in
theorem single_word {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [CompleteSpace J] {P : JointSpectrum J} (G : ContinuumFields P.resolution (Bool × W)) :
    value G ([⟨(false,s),a.val,a.property.1⟩] : List (ActualGroundAtom F)) =
      single G (false,s) a := by
  rw [value_act]
  rfl

theorem Sample.single (h : Sample R) (ha : Anchored C s a) :
    R.carries (SelectedSector.single F (false,s) a)
      (fun l => SelectedSector.single (U l).fields (false,s) a) := by
  obtain ⟨i,hi⟩ := ha
  have hw := h.word i
  simp only [hi,single_word] at hw
  exact hw

theorem Sample.point (h : Sample R) (ha : Anchored C s a) (hm : (∫ x, a.val x) = 1) :
    C.rn (SelectedSector.single F (false,s) a) =ᵐ[C.ν]
      (fun l => SelectedSector.point (U l).fields (false,s)) := by
  refine (R.carries_vacuum.mixed (h.single ha)).trans ?_
  exact Eventually.of_forall fun l => smear_point (U l).translates (U l).ground _ a hm

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {Q bar : Fin 2 → Module.End ℂ W} {D : Direction A} {I : Labels b q bar}
    {ξ : ℂ} (P : Collision F s a ξ D I) (B : Tags F Q bar)
    (h : Sample R) (ha : Anchored C s a)

include h ha B P in
theorem Collision.selected :
    ∀ᵐ l ∂C.ν, Eligible C (T l) (U l).fields ∧
      (point (U l).fields (false,s))^2 = ξ := by
  filter_upwards [h.eligible,h.point ha P.mass,P.square C B] with l he hm hv
  exact ⟨he,by rw [←hm]; exact hv⟩

include h ha B P in
theorem Collision.registry :
    ∀ᵐ l ∂C.ν, ∃ e : Eligible C (T l) (U l).fields, ∀ o : (U l).odd,
      (((U l).registry e o).scalar (false,s))^2 = ξ := by
  filter_upwards [P.selected B h ha] with l hl
  exact ⟨hl.1,fun _ => hl.2⟩

#print axioms XuGap.SelectedSector.Anchored
#print axioms XuGap.SelectedSector.single_word
#print axioms XuGap.SelectedSector.Sample.single
#print axioms XuGap.SelectedSector.Sample.point
#print axioms XuGap.SelectedSector.Collision.selected
#print axioms XuGap.SelectedSector.Collision.registry
end XuGap.SelectedSector

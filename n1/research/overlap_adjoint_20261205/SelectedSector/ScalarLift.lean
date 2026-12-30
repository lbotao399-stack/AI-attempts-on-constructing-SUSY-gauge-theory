import SelectedSector.ScalarWindow

/-! Subtract the physical scalar mean. The dotted primitive is
then obtained on the same quotient. Only its image, and no other
element of the neutral space, has to be rotation invariant. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
variable {I : Labels b q bar}

variable {x : N.Space Z} {z : ℂ × neutral}

omit [MeasurableSpace L] [FiniteDimensional ℂ V] in
theorem remove_unit (shell : ScalarShell b q neutral) (e : window N I neutral z = x)
    (h : (N.fields Z).bar I.j x = 0) (a : ScalarSource (N.chart Z) (N.phi Z) (N.unit Z)) :
    ∃ v, x - (N.chart Z).mean x • N.unit Z = (N.fields Z).bar I.j v := by
  obtain ⟨y,hy⟩ := shell.scalar_exact z.2 z.2.property (window_closed e h a)
  let v := (N.equiv Z).symm (descentPhase⁻¹ • I.earlier y)
  have hv : (N.fields Z).bar I.j v = (N.equiv Z).symm (I.now z.2) := by
    rw [←hy]
    exact original_primitive I N y
  have hx : x = z.1 • N.unit Z + (N.fields Z).bar I.j v := by rw [hv]; exact e.symm
  refine ⟨v,?_⟩
  rw [hx,map_add,map_smul,a.one_mean,smul_eq_mul,mul_one,N.mean_bar,add_zero,add_sub_cancel_left]

theorem rotate_primitive (O : Orbit J M B) (j : Fin 2)
    (hx : ∀ g, (O.lorentz N).act g x = x) (v : N.Space Z)
    (e : x = (N.fields Z).bar j v) : ∃ u, x = (N.fields Z).bar 1 u := by
  obtain ⟨g,hg⟩ := turn_to_one B j
  refine ⟨M.act N g v,?_⟩
  have a : x = (N.fields Z).rightHook.q (spinUnit j) v := by rw [HookFrame.q_unit,e]; rfl
  have f := O.right_act N g (spinUnit j) v
  have hd : dottedMap (B.matrix g) (spinUnit j) = spinUnit 1 := by
    change conj (B.matrix g (conj (spinUnit j))) = spinUnit 1
    rw [spinUnit_real,hg,spinUnit_real]
  rw [←a,hd,HookFrame.q_unit] at f
  exact (hx g).symm.trans f

#print axioms XuGap.SelectedSector.remove_unit
#print axioms XuGap.SelectedSector.rotate_primitive
end XuGap.SelectedSector

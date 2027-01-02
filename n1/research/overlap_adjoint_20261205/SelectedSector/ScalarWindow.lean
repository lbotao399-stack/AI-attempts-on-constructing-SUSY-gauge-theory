import SelectedSector.VacuumMean
import SelectedSector.Aligned
import SelectedSector.EmptyTest
import SelectedSector.Annihilator

/-! It suffices to test the scalar window, including the unit,
against spectators annihilating that window. This criterion does
not identify or bound any of the individual OPE coefficients. -/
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

def window (N : Laws J Z.fields) (I : Labels b q bar) (neutral : Submodule ℂ E) :
    (ℂ × neutral) →ₗ[ℂ] N.Space Z where
  toFun z := z.1 • N.unit Z + (N.equiv Z).symm (I.now z.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_smul]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,map_smul,smul_add,smul_eq_mul,
      smul_smul,RingHom.id_apply]

variable {T : Type} {p : Separated T (N.Space Z)} {L₀ : SiteData T (N.Space Z)}
    {ρ : SphereLaw}

def Exclusion (N : Laws J Z.fields) (I : Labels b q bar) (neutral : Submodule ℂ E)
    (p : Separated T (N.Space Z)) (L₀ : SiteData T (N.Space Z)) (ρ : SphereLaw) : Prop :=
  ∀ j, (∀ z, p.eval j (window N I neutral z) = 0) →
    Tendsto (ρ.meanTest L₀.angular (N.phi Z) () j) atTop (𝓝 0)

omit [MeasurableSpace L] [FiniteDimensional ℂ V] in
theorem Exclusion.contains (h : Exclusion N I neutral p L₀ ρ) (w : SiteSum p L₀)
    (Φ : TestExpansion p (ρ.meanTest L₀.angular (N.phi Z))) (c : FinitePart) :
    ∃ z, window N I neutral z = Φ.word.part c () := by
  apply separated_range w.probes
  intro j hj
  rw [←Φ.word.test_part]
  exact c.limit (h j hj)

variable {x : N.Space Z} {z : ℂ × neutral}

omit [MeasurableSpace L] [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem window_closed (e : window N I neutral z = x)
    (h : (N.fields Z).bar I.j x = 0) (a : ScalarSource (N.chart Z) (N.phi Z) (N.unit Z)) :
    q z.2 = 0 := by
  have h₁ := congrArg (N.equiv Z) h
  rw [← e,show window N I neutral z = z.1 • N.unit Z + (N.equiv Z).symm (I.now z.2) from rfl,map_add,map_smul,a.one_bar,
    smul_zero,zero_add,N.bar_read,LinearEquiv.apply_symm_apply,←I.second,map_zero] at h₁
  apply I.faithfulLater
  rw [map_zero]
  exact (smul_eq_zero.mp h₁).resolve_left (Complex.exp_ne_zero _)

omit [MeasurableSpace L] [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem original_primitive (I : Labels b q bar) (N : Laws J Z.fields) (y : Y) :
    (N.fields Z).bar I.j ((N.equiv Z).symm (descentPhase⁻¹ • I.earlier y)) =
      (N.equiv Z).symm (I.now (b y)) := by
  apply (N.equiv Z).injective
  rw [N.bar_read,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      map_smul,smul_inv_smul₀ (show descentPhase ≠ 0 from Complex.exp_ne_zero _),I.first]

#print axioms XuGap.SelectedSector.window
#print axioms XuGap.SelectedSector.Exclusion
#print axioms XuGap.SelectedSector.Exclusion.contains
#print axioms XuGap.SelectedSector.window_closed
#print axioms XuGap.SelectedSector.original_primitive
end XuGap.SelectedSector

import D4Bridge.BorelSpin

/-! Recover all axial transformations using one more element exchanging the spin lines. The triangular case includes the vanishing lower-left entry. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {A : Λ →* Module.End ℂ V} {u g w : Λ}
    (diag : ∀ {l : Λ} {t : ℂ}, t ≠ 0 → B.matrix l = torusSpin t → lineAt F B A l t)
    (shear : B.matrix u = upperSpin 1) (us : lineAt F B A u 1)

include diag shear us in
theorem all_axial (hw : B.matrix w (spinUnit 0) = spinUnit 1)
    (aw : axialAt F B A w) (x : Λ) : axialAt F B A x := by
  let v := B.matrix x (spinUnit 0)
  by_cases h : v 1 = 0
  · have e : B.matrix x (spinUnit 0) = v 0 • spinUnit 0 := by
      change v = _
      ext i
      fin_cases i <;> simp [spinUnit,Pi.single_apply,h]
    exact (full_borel diag shear us e).1
  obtain ⟨l,hl⟩ := B.full _ (upper_unit (v 0 / v 1))
  have e : B.matrix ((l*w)⁻¹*x) (spinUnit 0) = v 1 • spinUnit 0 := by
    apply pull_column
    rw [map_mul,Module.End.mul_apply,map_smul,hw,map_smul,hl,upper_second]
    change _ = v
    ext i
    fin_cases i <;> simp [spinUnit,Pi.single_apply,h]
    field_simp
  have q := axial_mul (axial_mul (all_shears diag shear us hl).1 aw)
    (full_borel diag shear us e).1
  rwa [mul_inv_cancel_left] at q

def threeTransforms (C : MultipletChart Z F) (B : SpinKinematics Z.action) : Prop :=
  ∃ d u w : Λ, B.matrix d = torusSpin spinFrequency ∧ B.matrix u = upperSpin 1 ∧
    B.matrix w (spinUnit 0) = spinUnit 1 ∧ lineTable C B d spinFrequency ∧
    lineTable C B u 1 ∧ axialTable C B w

theorem three_of_laws (ax : C.axialCovariance B) (ch : lineCharacter C B) :
    threeTransforms C B := by
  obtain ⟨d,hd⟩ := B.full _ (torus_unit frequency_ne)
  obtain ⟨l,hl⟩ := B.full _ (upper_unit 1)
  obtain ⟨a,ha⟩ := B.full _ (chart_unit true 0)
  have h (g : Λ) : axialTable C B g := by
    intro i j
    have r := ax g (spinUnit i,spinUnit j)
    rwa [axial_units] at r
  refine ⟨d,l,a,hd,hl,?_,⟨h d,ch d _ ?_⟩,⟨h l,ch l _ ?_⟩,h a⟩
  · rw [ha,chart_south]
    ext i
    fin_cases i <;> simp [spinUnit,Pi.single_apply]
  · rw [hd,torus_first]
  · rw [hl,upper_first,one_smul]

#print axioms XuGap.NativeSchwartz.all_axial
#print axioms XuGap.NativeSchwartz.threeTransforms
#print axioms XuGap.NativeSchwartz.three_of_laws
end XuGap.NativeSchwartz

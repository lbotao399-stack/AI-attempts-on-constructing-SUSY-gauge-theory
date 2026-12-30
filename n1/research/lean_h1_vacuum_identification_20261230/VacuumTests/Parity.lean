import VacuumTests.Separate

/-! The same separation holds for finite linear combinations of arbitrary mixed grades. Project before commuting through the distant words. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

def polynomials {ι : Type} {R : UnitResolution H} (F : ContinuumFields R ι) :
    Submodule ℂ (Module.End ℂ R.smooth) :=
  Submodule.span ℂ {A | ∃ p, LocalPolynomial F univ p A}

variable {A B : Module.End ℂ J.resolution.smooth}

theorem homogeneous_part (ha : A ∈ polynomials Z.fields) (p : Bool) :
    LocalPolynomial Z.fields univ p (Z.fields.grade.project p A) := by
  induction ha using Submodule.span_induction with
  | mem X h =>
    obtain ⟨q,hq⟩ := h
    rw [Z.fields.grade.decompose (grade hq)]
    split
    · next he => rwa [he]
    · exact .zero p
  | zero => rw [map_zero]; exact .zero p
  | add a b _ _ h k => rw [map_add]; exact .add h k
  | smul c a _ h => rw [map_smul]; exact .scale c h

theorem polynomial_zero (ha : A ∈ polynomials Z.fields)
    (hv : A Z.fields.vacuum = 0) : A = 0 := by
  let G := Z.fields.grade
  have e : G.core Z.fields.vacuum = Z.fields.vacuum := Subtype.ext Z.fields.evenVacuum
  have h (p : Bool) : G.project p A = 0 := by
    apply homogeneous_zero (homogeneous_part ha p)
    change ((2:ℂ)⁻¹ • (A + if p then -(G.core * A * G.core) else G.core * A * G.core))
      Z.fields.vacuum = 0
    cases p <;> simp [Module.End.mul_apply,e,hv]
  have decomp : G.project false A + G.project true A = A := by
    change (2:ℂ)⁻¹ • (A + G.core * A * G.core) +
      (2:ℂ)⁻¹ • (A + -(G.core * A * G.core)) = A
    module
  rw [← decomp,h,h,add_zero]

theorem polynomial_ext (ha : A ∈ polynomials Z.fields) (hb : B ∈ polynomials Z.fields) :
    A = B ↔ A Z.fields.vacuum = B Z.fields.vacuum := by
  refine ⟨fun e => e ▸ rfl, fun h => sub_eq_zero.mp (polynomial_zero
    ((polynomials Z.fields).sub_mem ha hb) ?_)⟩
  rw [LinearMap.sub_apply,h,sub_self]

theorem smear_polynomial (Z : ContinuumSector J Λ ι)
    (i : ι) {f : SpaceTest} (hf : HasCompactSupport ⇑f) :
    (Z.fields.smear i f).act ∈ polynomials Z.fields :=
  Submodule.subset_span (show ∃ p, LocalPolynomial Z.fields univ p (Z.fields.smear i f).act
    from ⟨_,.basic i f hf (subset_univ _)⟩)

theorem polynomial_mul (ha : A ∈ polynomials Z.fields) (hb : B ∈ polynomials Z.fields) :
    A * B ∈ polynomials Z.fields := by
  induction ha using Submodule.span_induction with
  | mem X h =>
    obtain ⟨p,hp⟩ := h
    induction hb using Submodule.span_induction with
    | mem Y k =>
      obtain ⟨q,hq⟩ := k
      apply Submodule.subset_span
      exact ⟨_,hp.product hq⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ g k => rw [mul_add]; exact Submodule.add_mem _ g k
    | smul c a _ g => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ g
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ g k => rw [add_mul]; exact Submodule.add_mem _ g k
  | smul c a _ g => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ g

#print axioms XuGap.VacuumTests.polynomials
#print axioms XuGap.VacuumTests.homogeneous_part
#print axioms XuGap.VacuumTests.polynomial_zero
#print axioms XuGap.VacuumTests.polynomial_ext
#print axioms XuGap.VacuumTests.smear_polynomial
#print axioms XuGap.VacuumTests.polynomial_mul

end XuGap.VacuumTests

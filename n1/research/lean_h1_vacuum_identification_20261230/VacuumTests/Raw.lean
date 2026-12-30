import VacuumTests.Kernel

/-! The kernel is exactly the original joint null submodule, before any stress normalization or label closure. Both real test slots are retained. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz
variable (Z : ContinuumSector J Λ ι)

theorem real_projection (f : OriginalRealCompactTest) (p : Bool) (c : ι →₀ ℂ) :
    Z.fields.grade.project p (smear Z f.val c) = actualFreePointSmear Z.fields f p c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | single i d =>
    rw [smear,actualFreePointSmear,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,map_smul,
      Z.fields.grade.decompose (CoreField.grade_twice _ (Z.fields.odd_even i f.val))]
    simp only [eq_comm (a := p)]

theorem real_sum (f : OriginalRealCompactTest) (c : ι →₀ ℂ) :
    smear Z f.val c =
      actualFreePointSmear Z.fields f false c + actualFreePointSmear Z.fields f true c := by
  rw [← real_projection,← real_projection]
  let G := Z.fields.grade.core
  let A := smear Z f.val c
  change A = (2:ℂ)⁻¹ • (A+G*A*G) + (2:ℂ)⁻¹ • (A + -(G*A*G))
  module

def realSample (n : ℕ) : OriginalRealCompactTest :=
  ⟨localSample 0 n,localSample_compact _ _,fun _ => Complex.conj_ofReal _⟩

theorem real_kernel (c : ι →₀ ℂ) :
    state Z c = 0 ↔ ∀ f p, actualFreePointSmear Z.fields f p c = 0 := by
  constructor
  · intro h f p
    rw [← real_projection,zero_smear Z h f.property.1,map_zero]
  intro h
  apply (state_kernel Z c).mpr
  intro a b
  apply tendsto_nhds_unique (sampled_limit Z a b c)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  change 0 = ⟪a,smear Z (realSample n).val c b⟫_ℂ
  rw [real_sum,h,h,add_zero,LinearMap.zero_apply,inner_zero_right]

theorem raw_kernel (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields) :
    LinearMap.ker (state Z) = (actualFreeRawPointMultiplet Z.fields K A).null := by
  ext c
  rw [LinearMap.mem_ker,real_kernel,ActualRawPointMultiplet.mem_null]
  rfl

#print axioms XuGap.VacuumTests.real_projection
#print axioms XuGap.VacuumTests.real_sum
#print axioms XuGap.VacuumTests.realSample
#print axioms XuGap.VacuumTests.real_kernel
#print axioms XuGap.VacuumTests.raw_kernel

end XuGap.VacuumTests

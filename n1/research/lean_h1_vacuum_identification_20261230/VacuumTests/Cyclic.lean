import VacuumTests.LocalPoint
import D4Bridge.WordMatrix

/-! Density of the original compact field words restricted to any nonempty open region. Only global cyclicity is assumed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz
variable {O : Set Momentum}

theorem tested_smear (ho : IsOpen O) (hne : O.Nonempty) {v : J.resolution.smooth}
    (hv : tested Z O v) (i : ι) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    tested Z O ((Z.fields.smear i f).act v) := by
  intro u hu
  change ⟪(u:H),((Z.fields.smear i f).act v : H)⟫_ℂ = 0
  rw [Z.fields.sample i f hf]
  simp only [read_anywhere ho hne hu hv,mul_zero,integral_zero]

theorem tested_global (Z : ContinuumSector J Λ ι) (ho : IsOpen O) (hne : O.Nonempty)
    (w : List (Z.fields.fields univ)) : tested Z O (Z.fields.word w) := by
  induction w with
  | nil => exact fun _ hu => hu []
  | cons A w hw =>
    obtain ⟨i,f,hf,_,e⟩ := A.property
    rw [ContinuumFields.word,e]
    exact tested_smear ho hne hw i f hf

theorem local_detector (ho : IsOpen O) (hne : O.Nonempty)
    {u : H} (hu : silent Z.fields O u) : u = 0 := by
  apply buffer_faithful J
  apply matrix_detects Z.fields Z.cyclic
  intro w
  rw [inner_zero_right]
  exact inner_eq_zero_symm.mp (tested_global Z ho hne w (J.buffered u) (silent_buffer ho hu))

def localSpan (Z : ContinuumSector J Λ ι) (O : Set Momentum) : Submodule ℂ H :=
  Submodule.span ℂ (range (fun w => (word Z.fields O w : H)))

theorem local_cyclic (Z : ContinuumSector J Λ ι) (ho : IsOpen O) (hne : O.Nonempty) :
    Dense (localSpan Z O : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro u hu
  apply local_detector (Z := Z) ho hne
  intro w
  have hw : (word Z.fields O w : H) ∈ localSpan Z O := Submodule.subset_span ⟨w,rfl⟩
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hu _ ((localSpan Z O).le_topologicalClosure hw))

#print axioms XuGap.VacuumTests.tested_smear
#print axioms XuGap.VacuumTests.tested_global
#print axioms XuGap.VacuumTests.local_detector
#print axioms XuGap.VacuumTests.localSpan
#print axioms XuGap.VacuumTests.local_cyclic

end XuGap.VacuumTests

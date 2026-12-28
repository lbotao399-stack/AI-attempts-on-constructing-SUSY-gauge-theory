import XuGap.PhysicalMeasurement
import XuGap.SeedReading
import XuGap.UndoAverage
import XuGap.FifthLift

/-!
# The small local measurement estimate, Xu D.2

The constant is independent of the energy, radius and the bounded
local observable. Locality and the Ward relation are imposed on
the generating fields, with no extra first-variation premise.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open ContinuousLinearMap
variable {r E : ℝ} (f : ShortSeed (1/16))

theorem ContinuumSector.average_mean (A : H →L[ℂ] H) :
    ⟪(X.fields.vacuum:H),S.average r A f.f X.fields.vacuum⟫_ℂ =
    ⟪(X.fields.vacuum:H),A X.fields.vacuum⟫_ℂ := by
  rw [S.average_inner]
  simp only [JointSpectrum.timeOrbit,X.mean_fixed,integral_mul_const,f.mass,one_mul]

theorem ContinuumSector.unsmear (he : 0 < E) (hr : 0 < r)
    {A : H →L[ℂ] H} (ha : ‖A‖ ≤ 1) :
    ‖centeredOp (S.cut E) X.fields.vacuum A‖ ≤
      ‖centeredOp (S.cut E) X.fields.vacuum (S.average r A f.f)‖ + r*E := by
  rw [← sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev]
  simp only [centeredOp,LinearMap.coe_mk,AddHom.coe_mk,X.average_mean,sub_sub_sub_cancel_right]
  exact S.undo_average he.le hr.le ha f

variable (l : OperatorLocality X.fields) (w : WardLocality X.fields)
include l w

theorem ContinuumSector.measure_hermitian :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E r : ℝ}, 0 < E → 0 < r → r*E ≤ 1 →
      ∀ A : H →L[ℂ] H, EvenAt X.fields (localCone r) A → ‖A‖ ≤ 1 → adjoint A = A →
        ‖centeredOp (S.cut E) X.fields.vacuum A‖ ≤ C * (r*E) := by
  obtain ⟨u,_⟩ := short_seed (C := 0) (r := 1/16) (δ := 1) le_rfl (by norm_num) one_pos
  obtain ⟨C,hc,h⟩ := X.read_bound l w (slopeCost_nonneg u.f)
  refine ⟨C+1,by positivity,?_⟩
  intro E r he hr hu A hl ha hs
  have hk := h he hr hu (X.seedReading hr u hl ha hs) (X.average_local hr hl u)
  rw [add_mul,one_mul]
  exact (X.unsmear u he hr ha).trans (add_le_add_right hk _)

theorem ContinuumSector.small_measurement :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E r : ℝ}, 0 < E → 0 < r → r*E ≤ 1 → ∀ b,
      SmallBall (S.cut E) X.fields.vacuum (X.fields.tests (localCone r) b) (C * (r*E)) := by
  obtain ⟨C,hc,h⟩ := X.measure_hermitian l w
  refine ⟨2*C,by positivity,?_⟩
  intro E r he hr hu b
  rw [mul_assoc]
  apply smallBall_of_hermitian
  exact fun A hl => h he hr hu A (EvenAt.of_parity hl)

theorem ContinuumSector.uniform_ball (a : ι) :
    UniformBall lowScales (fun e => S.cut e) X.fields.vacuum (bandTests X.fields a) := by
  obtain ⟨C,hc,h⟩ := X.small_measurement l w
  refine ⟨C,hc,fun η hη hη' => Eventually.of_forall fun e => ?_⟩
  have he := e.property.1
  have ht : η / (e:ℝ) * e = η := div_mul_cancel₀ _ he.ne'
  have hx := h he (div_pos hη he) (ht.trans_le hη') (X.fields.parity a)
  rw [ht] at hx
  exact hx

#print axioms XuGap.ContinuumSector.average_mean
#print axioms XuGap.ContinuumSector.unsmear
#print axioms XuGap.ContinuumSector.measure_hermitian
#print axioms XuGap.ContinuumSector.small_measurement
#print axioms XuGap.ContinuumSector.uniform_ball

end XuGap

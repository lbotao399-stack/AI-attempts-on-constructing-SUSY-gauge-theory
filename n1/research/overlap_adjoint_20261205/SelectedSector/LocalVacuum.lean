import SelectedSector.Cells
import SelectedSector.TwoAxes

/-! The leading quadratic coefficient of each local test is fixed
by the spectral center of the given common vacuum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open scoped Classical
variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}

def localVacuum (G : ∀ l, ContinuumFields (T l).resolution ι) (A : Set Λ) (l : Λ) : K l :=
  if l ∈ A then (G l).vacuum else 0

omit [MeasurableSpace Λ] in
theorem localVacuum_inner (A : Set Λ) (v : ∀ l, K l) :
    (fun l => ⟪localVacuum G A l,v l⟫_ℂ) =
      A.indicator (fun l => ⟪((G l).vacuum:K l),v l⟫_ℂ) := by
  funext l
  by_cases h : l ∈ A <;> simp [localVacuum,h]

theorem localVacuum_self (C : Common S F Λ) (G : ∀ l, ContinuumFields (T l).resolution ι)
    (A : Set Λ) (hA : MeasurableSet A) :
    Read C.ν (C.p A F.vacuum) (localVacuum G A) (C.p A F.vacuum) (localVacuum G A) := by
  letI := C.probability
  have he : (fun l => ⟪localVacuum G A l,localVacuum G A l⟫_ℂ) =
      A.indicator (fun _ => (1:ℂ)) := by
    funext l
    by_cases hl : l ∈ A <;>
      simp [localVacuum,hl,inner_self_eq_norm_sq_to_K,(G l).normalized]
  unfold Read
  rw [he,integral_indicator hA,setIntegral_const,inner_self_eq_norm_sq_to_K]
  refine ⟨(integrable_const _).indicator hA,?_⟩
  simp [Measure.real,Common.ν,actualCommonCenterMeasure_apply _ _ _ hA,actualCommonCentralWeight,
    Complex.real_smul,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem localVacuum_read {x : H} {u : ∀ l, K l} (A : Set Λ) (hA : MeasurableSet A)
    (h : TwoAxes C.ν (C.p A F.vacuum) (localVacuum G A) x u) :
    Integrable (A.indicator (fun l => ⟪((G l).vacuum:K l),u l⟫_ℂ)) C.ν ∧
      (∫ l in A, ⟪((G l).vacuum:K l),u l⟫_ℂ ∂C.ν) = ⟪C.p A F.vacuum,x⟫_ℂ := by
  have he := h.read (localVacuum_self C G A hA)
  rw [Read,localVacuum_inner,integral_indicator hA] at he
  exact he

#print axioms XuGap.SelectedSector.localVacuum
#print axioms XuGap.SelectedSector.localVacuum_inner
#print axioms XuGap.SelectedSector.localVacuum_self
#print axioms XuGap.SelectedSector.localVacuum_read
end XuGap.SelectedSector

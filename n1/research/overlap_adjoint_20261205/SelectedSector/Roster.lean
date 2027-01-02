import SelectedSector.Common
import SelectedSector.Total

/-! A single countable fundamental register. The native carrier may
contain more rows than the original compact words. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}

structure Roster (C : Common S F Λ) (T : ∀ l, JointSpectrum (K l))
    (G : ∀ l, ContinuumFields (T l).resolution ι) where
  b : ℕ → H
  B : ∀ l, ℕ → K l
  gram : ∀ i j, actualCommonCentralRNGram C.p C.P (b i) (b j) =ᵐ[C.ν]
    fun l => ⟪B l i,B l j⟫_ℂ
  fundamental : ∀ᵐ l ∂C.ν, Dense (↑(Submodule.span ℂ (range (B l))) : Set (K l))
  vacuum : b 0 = F.vacuum
  vacuum_read : ∀ᵐ l ∂C.ν, B l 0 = (G l).vacuum

variable (R : Roster C T G)

def Roster.carries (x : H) (u : ∀ l, K l) : Prop :=
  ∃ i, R.b i = x ∧ ∀ᵐ l ∂C.ν, R.B l i = u l

theorem Roster.carries_vacuum :
    R.carries (F.vacuum:H) (fun l => ((G l).vacuum:K l)) :=
  ⟨0,R.vacuum,R.vacuum_read⟩

variable {R} {x y : H} {u v : ∀ l, K l}

theorem Roster.carries.mixed (h : R.carries x u) (k : R.carries y v) :
    actualCommonCentralRNGram C.p C.P x y =ᵐ[C.ν] fun l => ⟪u l,v l⟫_ℂ := by
  obtain ⟨i,rfl,hi⟩ := h
  obtain ⟨j,rfl,hj⟩ := k
  filter_upwards [R.gram i j,hi,hj] with l hl he hf
  rw [hl,he,hf]

theorem Roster.carries.read (h : R.carries x u) (k : R.carries y v) : Read C.ν x u y v := by
  have he := h.mixed k
  refine ⟨(actualCommonCentralRNGram_integrable C.p C.P x y).congr he,?_⟩
  rw [←integral_congr_ae he]
  simpa only [Measure.restrict_univ,C.P.one,ContinuousLinearMap.one_apply] using
    C.pair x y univ MeasurableSet.univ

theorem Roster.carries.vacuum_norm (h : R.carries x u) :
    Integrable (fun l => ‖⟪((G l).vacuum:K l),u l⟫_ℂ‖^2) C.ν ∧
    (∫ l, ‖⟪((G l).vacuum:K l),u l⟫_ℂ‖^2 ∂C.ν) = ‖S.cut 0 x‖^2 :=
  C.mixed_norm x _ (R.carries_vacuum.mixed h)

variable (R)

theorem Roster.basis_read (i j : ℕ) :
    Read C.ν (R.b i) (fun l => R.B l i) (R.b j) (fun l => R.B l j) :=
  Roster.carries.read (R:=R) ⟨i,rfl,Eventually.of_forall fun _ => rfl⟩
    ⟨j,rfl,Eventually.of_forall fun _ => rfl⟩

theorem Roster.total_words
    (hw : ∀ i, R.carries (value F (C.r i)) (fun l => value (G l) (C.r i))) :
    ∀ᵐ l ∂C.ν, Dense (↑(Submodule.span ℂ
      (range (fun i => value (G l) (C.r i)))) : Set (K l)) := by
  unfold carries at hw
  choose e he hlu using hw
  have href : R.b ∘ e = fun i => value F (C.r i) := funext he
  have ht := total_on_words R.b R.B R.basis_read e (by rw [href]; exact C.dense) R.fundamental
  filter_upwards [ht,ae_all_iff.2 hlu] with l hl he'
  have hs : R.B l ∘ e = fun i => value (G l) (C.r i) := funext he'
  rw [hs] at hl
  exact hl

#print axioms XuGap.SelectedSector.Roster
#print axioms XuGap.SelectedSector.Roster.carries
#print axioms XuGap.SelectedSector.Roster.carries_vacuum
#print axioms XuGap.SelectedSector.Roster.carries.mixed
#print axioms XuGap.SelectedSector.Roster.carries.read
#print axioms XuGap.SelectedSector.Roster.carries.vacuum_norm
#print axioms XuGap.SelectedSector.Roster.basis_read
#print axioms XuGap.SelectedSector.Roster.total_words
end XuGap.SelectedSector

import D4Bridge.ColumnMerge

/-! Separate the two chiralities before reducing products. Conjugation acts on the coefficients of the second column. -/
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


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
theorem word_columns (B : SpinKinematics Z.action) (w : List SpinEntry) :
    ∃ f ∈ columnSpan B, ∃ h ∈ columnSpan B, ∀ g,
      spinMonomial (B.matrix g) w = f g * conj (h g) := by
  induction w with
  | nil =>
    have h : (1 : Λ → ℂ) ∈ columnSpan B := by simpa using column_mem B 0 0 0
    exact ⟨1,h,1,h,by simp [spinMonomial]⟩
  | cons e w ih =>
    obtain ⟨f,hf,r,hr,he⟩ := ih
    obtain ⟨b,i,j⟩ := e
    have eq : ∀ g, spinMonomial (B.matrix g) ((b,i,j) :: w) =
        spinEntry (B.matrix g) (b,i,j) * (f g * conj (r g)) := by
      intro g
      rw [← he]
      simp [spinMonomial]
    cases b
    · refine ⟨_,column_mul hf (spinUnit i) j,r,hr,fun g => ?_⟩
      rw [eq]
      simp only [spinEntry,Bool.false_eq_true,↓reduceIte,Pi.mul_apply,columnEntry,
        LinearMap.coe_mk,AddHom.coe_mk]
      ring
    · refine ⟨f,hf,_,column_mul hr (spinUnit i) j,fun g => ?_⟩
      rw [eq]
      have hd : dottedMap (B.matrix g) (spinUnit i) j = conj (B.matrix g (spinUnit i) j) := by
        change (conj (B.matrix g (conj (spinUnit i)))) j = _
        rw [spinUnit_real]
        rfl
      simp only [spinEntry,↓reduceIte,hd,Pi.mul_apply,columnEntry,
        LinearMap.coe_mk,AddHom.coe_mk,map_mul]
      ring

theorem column_slot (B : SpinKinematics Z.action) (u : WeylPair) (i j : ℕ) (g : Λ) :
    (columnEntry B 0 u ^ i * columnEntry B 1 u ^ j) g =
      spinPower (i+j) (B.matrix g u) ⟨j,by omega⟩ := by
  simp [columnEntry,spinPower]

theorem column_conj_slot (B : SpinKinematics Z.action) (u : WeylPair) (i j : ℕ) (g : Λ) :
    conj ((columnEntry B 0 u ^ i * columnEntry B 1 u ^ j) g) =
      spinPower (i+j) (dottedMap (B.matrix g) (conj u)) ⟨j,by omega⟩ := by
  rw [column_slot]
  simp [spinPower,dottedMap]

#print axioms XuGap.NativeSchwartz.word_columns
#print axioms XuGap.NativeSchwartz.column_slot
#print axioms XuGap.NativeSchwartz.column_conj_slot
end XuGap.NativeSchwartz

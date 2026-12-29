import D4Bridge.ColumnSpan

/-! Polarization and the determinant relation resolve both products separately. The boundary cases need just one derivative. -/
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
theorem column_interior (B : SpinKinematics Z.action) (u v : WeylPair) (i j : ℕ) :
    (columnEntry B 0 u ^ i * columnEntry B 1 u ^ (j+1) * columnEntry B 0 v ∈ columnSpan B) ∧
    (columnEntry B 0 u ^ (i+1) * columnEntry B 1 u ^ j * columnEntry B 1 v ∈ columnSpan B) := by
  have h := column_split B u v (i+1) (j+1)
  simp only [Nat.add_sub_cancel] at h
  apply column_remove (Nat.succ_pos _) h
  have hd := (columnSpan B).smul_mem (u 0 * v 1 - u 1 * v 0) (column_mem B u i j)
  have he : ∀ (x : Λ → ℂ), (u 0 * v 1 - u 1 * v 0) • x =
      ((u 0 * v 1 - u 1 * v 0) • (1 : Λ → ℂ)) * x := by
    intro x
    rw [smul_mul_assoc,one_mul]
  rw [he,← column_det B] at hd
  convert hd using 1
  simp only [pow_succ]
  ring

theorem column_attach (B : SpinKinematics Z.action) (u v : WeylPair) (i j : ℕ) (k : Fin 2) :
    columnEntry B 0 u ^ i * columnEntry B 1 u ^ j * columnEntry B k v ∈ columnSpan B := by
  fin_cases k
  · cases j with
    | succ j => exact (column_interior B u v i j).1
    | zero =>
      have h := column_split B u v (i+1) 0
      have hi : ((i+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
      simp only [Nat.add_sub_cancel,Nat.cast_zero,zero_smul,add_zero] at h
      simpa only [inv_smul_smul₀ hi] using
        (columnSpan B).smul_mem ((i+1 : ℕ) : ℂ)⁻¹ h
  · cases i with
    | succ i => exact (column_interior B u v i j).2
    | zero =>
      have h := column_split B u v 0 (j+1)
      have hj : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
      simp only [Nat.add_sub_cancel,Nat.cast_zero,zero_smul,zero_add] at h
      simpa only [inv_smul_smul₀ hj] using
        (columnSpan B).smul_mem ((j+1 : ℕ) : ℂ)⁻¹ h

theorem column_mul {f : Λ → ℂ} (hf : f ∈ columnSpan B) (v : WeylPair) (k : Fin 2) :
    f * columnEntry B k v ∈ columnSpan B := by
  unfold columnSpan at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,i,j⟩,rfl⟩ := hx
    exact column_attach B u v i j k
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

#print axioms XuGap.NativeSchwartz.column_interior
#print axioms XuGap.NativeSchwartz.column_attach
#print axioms XuGap.NativeSchwartz.column_mul
end XuGap.NativeSchwartz

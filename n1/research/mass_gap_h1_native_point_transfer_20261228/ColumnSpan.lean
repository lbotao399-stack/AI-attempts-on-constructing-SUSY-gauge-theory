import D4Bridge.ColumnJet

/-! Single-column functions and their first variation. The determinant of two columns is constant along the orbit. -/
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
def columnEntry (B : SpinKinematics Z.action) (i : Fin 2) : WeylPair →ₗ[ℂ] (Λ → ℂ) where
  toFun u g := B.matrix g u i
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

def columnSpan (B : SpinKinematics Z.action) : Submodule ℂ (Λ → ℂ) :=
  Submodule.span ℂ (range fun v : WeylPair × ℕ × ℕ =>
    columnEntry B 0 v.1 ^ v.2.1 * columnEntry B 1 v.1 ^ v.2.2)

theorem column_mem (B : SpinKinematics Z.action) (u : WeylPair) (i j : ℕ) :
    columnEntry B 0 u ^ i * columnEntry B 1 u ^ j ∈ columnSpan B :=
  Submodule.subset_span ⟨(u,i,j),rfl⟩

theorem column_split (B : SpinKinematics Z.action) (u v : WeylPair) (i j : ℕ) :
    (i : ℂ) • (columnEntry B 0 u ^ (i-1) * columnEntry B 1 u ^ j * columnEntry B 0 v) +
    (j : ℂ) • (columnEntry B 0 u ^ i * columnEntry B 1 u ^ (j-1) * columnEntry B 1 v)
      ∈ columnSpan B := by
  apply column_membership (column_mixed _ _ _ _ i j)
  intro z
  simpa only [map_add,map_smul] using column_mem B (u + z • v) i j

theorem column_det (B : SpinKinematics Z.action) (u v : WeylPair) :
    columnEntry B 0 u * columnEntry B 1 v - columnEntry B 1 u * columnEntry B 0 v =
      (u 0 * v 1 - u 1 * v 0) • (1 : Λ → ℂ) := by
  funext g
  change B.matrix g u 0 * B.matrix g v 1 - B.matrix g u 1 * B.matrix g v 0 =
    (u 0 * v 1 - u 1 * v 0) * 1
  have h := B.proper g
  unfold unitSpin at h
  conv_lhs => rw [← spinUnit_expansion u,← spinUnit_expansion v]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (u 0 * v 1 - u 1 * v 0) * h

theorem column_remove {R : Type} [AddCommGroup R] [Module ℂ R] {S : Submodule ℂ R}
    {a b : R} {i j : ℕ} (hi : 0 < i)
    (h : (i : ℂ) • a + (j : ℂ) • b ∈ S)
    (hd : b - a ∈ S) : a ∈ S ∧ b ∈ S := by
  have hs : (i : ℂ) + (j : ℂ) ≠ 0 := by exact_mod_cast (show i + j ≠ 0 by omega)
  have ha : a ∈ S := by
    have e := S.sub_mem h (S.smul_mem (j : ℂ) hd)
    rw [smul_sub,add_comm ((i : ℂ) • a),add_sub_sub_cancel,← add_smul] at e
    simpa only [inv_smul_smul₀ hs] using S.smul_mem ((i : ℂ) + (j : ℂ))⁻¹ e
  exact ⟨ha,by simpa using S.add_mem hd ha⟩

#print axioms XuGap.NativeSchwartz.columnEntry
#print axioms XuGap.NativeSchwartz.columnSpan
#print axioms XuGap.NativeSchwartz.column_mem
#print axioms XuGap.NativeSchwartz.column_split
#print axioms XuGap.NativeSchwartz.column_det
#print axioms XuGap.NativeSchwartz.column_remove
end XuGap.NativeSchwartz

import SelectedSector.PauliInverse
import XuGap.OriginalU11HeatGraph851

/-! Only first descendants of raw OS words occur in the input
pairings. Products are constructed after polarization. The word
space may have a null space and has no assigned Hilbert norm. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup V] [Module ℂ V] {S : JointSpectrum H}

structure Variations (S : JointSpectrum H) (V : Type) [AddCommGroup V] [Module ℂ V] where
  read : V →ₗ[ℂ] S.resolution.smooth
  dense : DenseRange (fun v : V => (read v:H))
  heat : ∀ n w, ∃ z, read z = originalWordHeatMap851 S (originalWordHeatTime_pos851 n) (read w)
  q : Fin 2 → Module.End ℂ V
  bar : Fin 2 → Module.End ℂ V
  reflected : ∀ i w, ⟪read (q i w),read w⟫_ℂ = ⟪read w,read (bar i w)⟫_ℂ
  isotropic : ∀ i j w, ⟪read (bar i w),read (q j w)⟫_ℂ =
    -⟪read (bar j w),read (q i w)⟫_ℂ

variable (D : Variations S V)

theorem Variations.graph : OriginalWordGraphDense851 S (LinearMap.range D.read) := by
  refine originalGraphDense_of_heatWords851 S _
    (D.dense.mono ?_) (fun n => originalWordHeatMap851 S (originalWordHeatTime_pos851 n))
    (fun n m => originalWordHeatMap_bound851 S (originalWordHeatTime_pos851 n) m)
    (originalWordHeatMap_approx851 S) ?_
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  rintro n _ ⟨w,rfl⟩
  exact D.heat n w

theorem Variations.adjoint (i : Fin 2) (u v : V) :
    ⟪D.read (D.q i u),D.read v⟫_ℂ = ⟪D.read u,D.read (D.bar i v)⟫_ℂ :=
  polar_diagonal (D.read.comp (D.q i)) D.read D.read (D.read.comp (D.bar i))
    (D.reflected i) u v

theorem Variations.reverse (i : Fin 2) (u v : V) :
    ⟪D.read (D.bar i u),D.read v⟫_ℂ = ⟪D.read u,D.read (D.q i v)⟫_ℂ := by
  rw [←inner_conj_symm,←D.adjoint,inner_conj_symm]

theorem Variations.qq (i j : Fin 2) (w : V) :
    D.read (D.q i (D.q j w) + D.q j (D.q i w)) = 0 := by
  let A := D.q i * D.q j + D.q j * D.q i
  have hd (v : V) : ⟪D.read v,D.read (A v)⟫_ℂ = ⟪D.read v,(0 : S.resolution.smooth)⟫_ℂ := by
    simp only [A,LinearMap.add_apply,Module.End.mul_apply,map_add,inner_add_right,
      inner_zero_right]
    rw [←D.reverse i v (D.q j v),←D.reverse j v (D.q i v),D.isotropic,neg_add_cancel]
  have he := polar_diagonal D.read (D.read.comp A) D.read 0 hd (A w) w
  change ⟪D.read (A w),D.read (A w)⟫_ℂ = ⟪D.read (A w),(0:S.resolution.smooth)⟫_ℂ at he
  rw [inner_zero_right] at he
  exact inner_self_eq_zero.mp he

theorem Variations.bb (i j : Fin 2) (w : V) :
    D.read (D.bar i (D.bar j w) + D.bar j (D.bar i w)) = 0 := by
  suffices h : ∀ v, ⟪D.read v,D.read (D.bar i (D.bar j w) + D.bar j (D.bar i w))⟫_ℂ = 0 from
    inner_self_eq_zero.mp (h _)
  intro v
  rw [map_add,inner_add_right,←D.adjoint,←D.adjoint,←D.adjoint,←D.adjoint,
    ←inner_add_left,←map_add,D.qq,inner_zero_left]

#print axioms XuGap.SelectedSector.Variations
#print axioms XuGap.SelectedSector.Variations.graph
#print axioms XuGap.SelectedSector.Variations.adjoint
#print axioms XuGap.SelectedSector.Variations.reverse
#print axioms XuGap.SelectedSector.Variations.qq
#print axioms XuGap.SelectedSector.Variations.bb
end XuGap.SelectedSector

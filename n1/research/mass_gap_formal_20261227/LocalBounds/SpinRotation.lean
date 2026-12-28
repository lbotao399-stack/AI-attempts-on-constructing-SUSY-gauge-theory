import LocalBounds.SpinCone

/-!
# The compact special unitary subgroup of the spin group

We inherit the topology from SL(2,ℂ). The scalar conjugate-transpose
identity gives the entry bounds needed for compactness. Haar measure
is explicitly normalized on the whole subgroup.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

def Compose.rotationGroup : Subgroup SL2 where
  carrier := {g | (g : Mat2)ᴴ = ((g⁻¹ : SL2) : Mat2)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (g : Mat2)ᴴ = ((g⁻¹ : SL2) : Mat2) at hg
    change (h : Mat2)ᴴ = ((h⁻¹ : SL2) : Mat2) at hh
    change ((↑(g*h) : Mat2)ᴴ) = ↑((g*h)⁻¹ : SL2)
    rw [SpecialLinearGroup.coe_mul,conjTranspose_mul,hg,hh,_root_.mul_inv_rev,SpecialLinearGroup.coe_mul]
  inv_mem' := by
    intro g hg
    change (g : Mat2)ᴴ = ((g⁻¹ : SL2) : Mat2) at hg
    change ((↑(g⁻¹) : Mat2)ᴴ) = ↑((g⁻¹)⁻¹ : SL2)
    rw [inv_inv,← hg,conjTranspose_conjTranspose]

abbrev Compose.SU2 := ↥rotationGroup

theorem Compose.rotation_star (g : SU2) : (g.val : Mat2)ᴴ = ((g.val⁻¹ : SL2) : Mat2) :=
  g.property

theorem Compose.rotation_unitary (g : SU2) : (g.val : Mat2)ᴴ * (g.val : Mat2) = 1 := by
  rw [rotation_star,← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one]

theorem Compose.rotation_column (g : SU2) (j : Fin 2) :
    Complex.normSq ((g.val : Mat2) 0 j) + Complex.normSq ((g.val : Mat2) 1 j) = 1 := by
  have h := congrArg (fun a : Mat2 => a j j) (rotation_unitary g)
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
    Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_one,← Complex.mul_conj,← Complex.mul_conj]
  rw [mul_comm _ (conj _),mul_comm _ (conj _)]
  exact h

theorem Compose.rotation_bound (g : SU2) (i j : Fin 2) : ‖(g.val : Mat2) i j‖ ≤ 1 := by
  have h := rotation_column g j
  simp only [Complex.normSq_eq_norm_sq] at h
  fin_cases i
  · change ‖(g.val : Mat2) 0 j‖ ≤ 1
    nlinarith [sq_nonneg ‖(g.val : Mat2) 1 j‖]
  · change ‖(g.val : Mat2) 1 j‖ ≤ 1
    nlinarith [sq_nonneg ‖(g.val : Mat2) 0 j‖]

theorem Compose.rotation_compact : CompactSpace SU2 := by
  let V : Set SL2 := rotationGroup
  have closed : IsClosed V :=
    isClosed_eq spinMatrix.matrix_conjTranspose (spinMatrix.comp continuous_inv)
  have hc : IsClosed {a : Mat2 | a.det = 1} := isClosed_eq continuous_id.matrix_det continuous_const
  have h : IsClosed ((fun g : SL2 => (g : Mat2)) '' V) :=
    hc.isClosedEmbedding_subtypeVal.isClosedMap _ closed
  let B : Set Mat2 := Set.pi Set.univ fun _ : Fin 2 =>
    Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0:ℂ) 1
  have hb : IsCompact B := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall (0:ℂ) 1
  have incl : (fun g : SL2 => (g : Mat2)) '' V ⊆ B := by
    rintro _ ⟨g,hg,rfl⟩ i _ j _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact rotation_bound ⟨g,hg⟩ i j)
  have hv : IsCompact V := IsInducing.subtypeVal.isCompact_iff.mpr
    (hb.of_isClosed_subset h incl)
  exact isCompact_iff_compactSpace.mp hv

def Compose.rotationSpace : MeasurableSpace SU2 := borel SU2

attribute [local instance] rotation_compact rotationSpace

theorem Compose.rotationBorel : BorelSpace SU2 := ⟨rfl⟩

attribute [local instance] rotationBorel

theorem Compose.rotationMeasMul : MeasurableMul SU2 := by infer_instance

theorem Compose.rotation_haar :
    ∃ ν : Measure SU2, IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧ ν.IsOpenPosMeasure := by
  let K : TopologicalSpace.PositiveCompacts SU2 := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.haarMeasure K,⟨Measure.haarMeasure_self (K₀ := K)⟩,inferInstance,inferInstance⟩

theorem Compose.rotation_column_exists (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1) :
    ∃ g : SU2, (g.val : Mat2) 0 0 = a ∧ (g.val : Mat2) 1 0 = b := by
  let A : Mat2 := !![a,-conj b;b,conj a]
  have hd : A.det = 1 := by
    have k := congrArg Complex.ofReal h
    rw [Complex.ofReal_add,Complex.ofReal_one,← Complex.mul_conj,← Complex.mul_conj] at k
    rw [Matrix.det_fin_two]
    change a * conj a - (-conj b) * b = 1
    linear_combination k
  let G : SL2 := ⟨A,hd⟩
  have hu : G ∈ rotationGroup := by
    change (G : Mat2)ᴴ = ↑(G⁻¹ : SL2)
    rw [SpecialLinearGroup.coe_inv]
    change Aᴴ = A.adjugate
    rw [Matrix.adjugate_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.conjTranspose_apply,Complex.star_def]
  exact ⟨⟨G,hu⟩,rfl,rfl⟩

#print axioms XuGap.Compose.rotation_star
#print axioms XuGap.Compose.rotation_unitary
#print axioms XuGap.Compose.rotation_column
#print axioms XuGap.Compose.rotation_bound
#print axioms XuGap.Compose.rotation_compact
#print axioms XuGap.Compose.rotationBorel
#print axioms XuGap.Compose.rotationMeasMul
#print axioms XuGap.Compose.rotation_haar
#print axioms XuGap.Compose.rotation_column_exists
end XuGap

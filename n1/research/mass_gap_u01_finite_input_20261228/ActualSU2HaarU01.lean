import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
namespace XuGap.ActualSU2HaarU01
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory Complex Set TopologicalSpace
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
instance : SecondCountableTopology Mat2 := by
  change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
  infer_instance
abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ
instance : SecondCountableTopology U2 := Subtype.secondCountableTopology (Matrix.unitaryGroup (Fin 2) ℂ : Set Mat2)
def suGroup : Subgroup U2 where
  carrier := {u | Matrix.det u.val=1}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    change Matrix.det (u.val*v.val)=1
    rw [Matrix.det_mul,hu,hv,mul_one]
  inv_mem' := by
    intro u hu
    change Matrix.det (star u.val)=1
    rw [show star u.val=u.valᴴ from rfl,Matrix.det_conjTranspose,hu,star_one]
abbrev SU2 := suGroup
instance : SecondCountableTopology SU2 := Subtype.secondCountableTopology (suGroup : Set U2)
def mat (u : SU2) : Mat2 := u.val.val

instance : IsTopologicalGroup U2 where
  continuous_mul := by
    exact ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk (fun p => (p.1*p.2).property)
  continuous_inv := by
    exact (continuous_subtype_val.matrix_conjTranspose).subtype_mk (fun u => u⁻¹.property)

theorem unitary_closed : IsClosed {u : Mat2 | u ∈ Matrix.unitaryGroup (Fin 2) ℂ} := by
  convert isClosed_eq (continuous_id.matrix_conjTranspose.mul continuous_id : Continuous (fun u : Mat2 => uᴴ*u)) continuous_const using 1
  ext u
  exact Matrix.mem_unitaryGroup_iff'

theorem unitary_entry_norm (u : U2) (i j : Fin 2) : ‖u.val i j‖ ≤ 1 := by
  have h := congrArg (fun A : Mat2 => (A j j).re) u.property.1
  change ((u.valᴴ*u.val) j j).re=((1:Mat2) j j).re at h
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h
  have h0 : ‖u.val 0 j‖^2 = (u.val 0 j).re^2 + (u.val 0 j).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have h1 : ‖u.val 1 j‖^2 = (u.val 1 j).re^2 + (u.val 1 j).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  fin_cases i <;> simp only [Fin.mk_zero,Fin.mk_one] <;> nlinarith [norm_nonneg (u.val 0 j),norm_nonneg (u.val 1 j)]

theorem unitary_compact : IsCompact {u : Mat2 | u ∈ Matrix.unitaryGroup (Fin 2) ℂ} := by
  let s : Set Mat2 := Set.pi univ (fun _ => Set.pi univ (fun _ => Metric.closedBall (0:ℂ) 1))
  have hs : IsCompact s := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  apply hs.of_isClosed_subset unitary_closed
  intro u hu
  intro i hi j hj
  simpa [Metric.mem_closedBall,dist_zero_right] using unitary_entry_norm ⟨u,hu⟩ i j
instance : CompactSpace U2 := isCompact_iff_compactSpace.mp unitary_compact

theorem su_closed : IsClosed {u : U2 | u ∈ suGroup} := by
  change IsClosed {u : U2 | Matrix.det u.val=1}
  exact isClosed_eq (continuous_subtype_val.matrix_det) continuous_const
instance : CompactSpace SU2 := isCompact_iff_compactSpace.mp (isCompact_univ.of_isClosed_subset su_closed (subset_univ _))
instance : MeasurableSpace SU2 := borel SU2
instance : BorelSpace SU2 := ⟨rfl⟩
-- Compact group Haar normalized on the whole group.
def wholeSU2 : PositiveCompacts SU2 := ⟨⟨univ,isCompact_univ⟩,by simp⟩
def haar : Measure SU2 := Measure.haarMeasure wholeSU2
theorem haar_univ : haar univ=1 := Measure.haarMeasure_self
instance : IsProbabilityMeasure haar := ⟨haar_univ⟩
instance : Measure.IsMulLeftInvariant haar := Measure.isMulLeftInvariant_haarMeasure wholeSU2
theorem mat_mem_special (u : SU2) :
    mat u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨u.val.property,u.property⟩
theorem mat_surjective_special (A : Mat2)
    (h : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ u : SU2, mat u=A := ⟨⟨⟨A,h.1⟩,h.2⟩,rfl⟩
theorem mat_injective : Function.Injective mat := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  exact h
theorem haar_unique (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] : μ=haar := by
  rw [Measure.haarMeasure_unique μ wholeSU2]
  change μ univ • Measure.haarMeasure wholeSU2=haar
  rw [measure_univ,one_smul]
  rfl
#print axioms mat_mem_special
#print axioms mat_surjective_special
#print axioms mat_injective
#print axioms haar_unique
#print axioms unitary_closed
#print axioms unitary_entry_norm
#print axioms unitary_compact
#print axioms su_closed
#print axioms haar_univ
end
end XuGap.ActualSU2HaarU01

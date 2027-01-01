import TargetDistinctPairContacts.Kernel

/-! Unitarity exhausts the row inequalities. Every pre-endpoint kernel vector persists for the entire path. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
variable (cut : Paper.Lattice N) (U : GaugeField N)
theorem unitary_square (A : FieldOp N) (a : star A * A = 1) (v : Component N → ℂ) :
    ∑ i, Complex.normSq (v i) = ∑ i, Complex.normSq ((A *ᵥ v) i) := by
  have iso : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose,a,Matrix.vecMul_one]
  have e (x : Component N → ℂ) : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
    rw [dotProduct,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]
  rw [←e,←e,iso]

theorem rigidity (g : Regular U) (l : List (Slot N)) {t : ℝ} (r : t < 1)
    (v : Component N → ℂ) (e : switched (overlap cut U) l t *ᵥ v = 0) (s : ℝ) :
    switched (overlap cut U) l s *ᵥ v = 0 := by
  obtain ⟨A,a,_,f⟩ := overlap_form cut U g
  have p := (kernel_rows _ l t v).mp e
  have vo (i : Component N) : (overlap cut U *ᵥ v) i = (1/2 : ℝ) • (v i + (A *ᵥ v) i) := by
    rw [f, Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Pi.smul_apply,Pi.add_apply]
  have h (i : Component N) (u : selected l i) := selected_contraction r
    ((p i).1 u |>.trans (congrArg (fun z : ℂ => (t:ℂ) * z) (vo i)))
  have le (i : Component N) (_ : i ∈ Finset.univ) :
      Complex.normSq (v i) ≤ Complex.normSq ((A *ᵥ v) i) := by
    by_cases k : selected l i
    · exact (h i k).1
    have c := (p i).2 k
    rw [vo,smul_eq_zero] at c
    rw [eq_neg_of_add_eq_zero_left (c.resolve_left (by norm_num)),Complex.normSq_neg]
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp (unitary_square A a v)
  apply (kernel_rows _ _ _ _).mpr
  intro i
  refine ⟨fun k => ?_,(p i).2⟩
  obtain ⟨u,w⟩ := (h i k).2 (eq i (Finset.mem_univ i))
  rw [vo,u,w,add_zero,smul_zero,mul_zero]

theorem persistent (g : Regular U) (l : List (Slot N)) {t : ℝ} (r : t < 1)
    (z : det (switched (overlap cut U) l t) = 0) (s : ℝ) :
    det (switched (overlap cut U) l s) = 0 := by
  obtain ⟨v,n,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,n,rigidity cut U g l r v e s⟩

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.unitary_square
#print axioms TargetDistinctPairContacts.rigidity
#print axioms TargetDistinctPairContacts.persistent

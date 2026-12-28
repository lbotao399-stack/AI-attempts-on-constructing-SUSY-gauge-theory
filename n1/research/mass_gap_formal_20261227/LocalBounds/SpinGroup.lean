import LocalBounds.DualAction
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases

/-!
# The spin cover with its Borel structure and right Haar measure

All the new instances are scoped to this file. Matrix multiplication and
the adjugate give continuity on the closed determinant-one locus.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

abbrev Compose.Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Compose.SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ

def Compose.spinTopology : TopologicalSpace SL2 :=
  inferInstanceAs (TopologicalSpace {A : Mat2 // A.det = 1})

attribute [local instance] spinTopology

theorem Compose.spinT2 : T2Space SL2 :=
  inferInstanceAs (T2Space {A : Mat2 // A.det = 1})

theorem Compose.spinCompact : LocallyCompactSpace SL2 := by
  letI : LocallyCompactSpace Mat2 :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  have h : IsClosed {A : Mat2 | A.det = 1} :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  exact h.locallyCompactSpace

theorem Compose.spinCountable : SecondCountableTopology SL2 := by
  letI : SecondCountableTopology Mat2 :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology {A : Mat2 | A.det = 1}

theorem Compose.spinMatrix : Continuous fun g : SL2 => (g : Mat2) :=
  continuous_subtype_val

theorem Compose.spinContinuous : IsTopologicalGroup SL2 where
  continuous_mul := by
    change Continuous (fun p : SL2 × SL2 => (p.1 * p.2 : {A : Mat2 // A.det = 1}))
    exact continuous_induced_rng.mpr
      ((spinMatrix.comp continuous_fst).matrix_mul (spinMatrix.comp continuous_snd))
  continuous_inv := by
    change Continuous (fun g : SL2 => ((g⁻¹ : SL2) : {A : Mat2 // A.det = 1}))
    exact continuous_induced_rng.mpr spinMatrix.matrix_adjugate

def Compose.spinSpace : MeasurableSpace SL2 := borel SL2
attribute [local instance] spinSpace spinT2 spinCompact spinCountable spinContinuous

theorem Compose.spinBorel : BorelSpace SL2 := ⟨rfl⟩
attribute [local instance] spinBorel

theorem Compose.spinMeasMul : MeasurableMul SL2 := by infer_instance

theorem Compose.spinHaar : ∃ ν : Measure SL2, SFinite ν ∧ NeZero ν ∧ ν.IsMulRightInvariant := by
  exact ⟨Measure.haar.inv, inferInstance, inferInstance, inferInstance⟩

/-!
# The Pauli identification in the spectral coordinates of XuGap

Both four-vectors in the trace pairing have Euclidean spatial components.
The determinant has the opposite sign on those components. Test directions
and spectral covectors will therefore have different transformation laws.
-/

def Compose.pauli (x : D2.V) : Mat2 :=
  !![(x 0 : ℂ) + x 3, (x 1 : ℂ) - Complex.I * x 2;
     (x 1 : ℂ) + Complex.I * x 2, (x 0 : ℂ) - x 3]

def Compose.cartesian (A : Mat2) : D2.V :=
  ![((A 0 0).re + (A 1 1).re)/2, (A 1 0).re, (A 1 0).im, ((A 0 0).re - (A 1 1).re)/2]

theorem Compose.pauli_hermitian (x : D2.V) : (pauli x).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply,pauli,Complex.star_def,sub_eq_add_neg]

theorem Compose.cartesian_pauli (x : D2.V) : cartesian (pauli x) = x := by
  funext i
  fin_cases i <;> simp [pauli,cartesian]

theorem Compose.pauli_cartesian {A : Mat2} (h : A.IsHermitian) : pauli (cartesian A) = A := by
  have diag (i : Fin 2) : ((A i i).re : ℂ) = A i i :=
    Complex.conj_eq_iff_re.mp (h.apply i i)
  have off : conj (A 1 0) = A 0 1 := h.apply 0 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [pauli,cartesian,diag]
    ring
  · simp [pauli,cartesian,← off]
    apply Complex.ext <;> simp
  · simp [pauli,cartesian]
    apply Complex.ext <;> simp
  · simp [pauli,cartesian,diag]
    ring

theorem Compose.pauli_injective : Function.Injective pauli :=
  Function.LeftInverse.injective cartesian_pauli

theorem Compose.pauli_add (x y : D2.V) : pauli (x+y) = pauli x + pauli y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

theorem Compose.pauli_smul (t : ℝ) (x : D2.V) : pauli (t • x) = t • pauli x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauli,Complex.real_smul] <;> ring

theorem Compose.pauli_det (x : D2.V) :
    (pauli x).det = ((x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 : ℝ) : ℂ) := by
  rw [det_fin_two]
  apply Complex.ext <;> simp [pauli,sq] <;> ring

theorem Compose.pauli_pair (x v : D2.V) :
    (pauli x * pauli v).trace = 2 * (nullFreq (Spectral.split x) v : ℂ) := by
  rw [trace_fin_two,coordinates_freq]
  apply Complex.ext <;> simp [pauli,mul_apply,Fin.sum_univ_succ] <;> ring

theorem Compose.continuous_pauli : Continuous pauli := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauli] <;> fun_prop

theorem Compose.continuous_cartesian : Continuous cartesian := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cartesian] <;> fun_prop

#print axioms XuGap.Compose.spinT2
#print axioms XuGap.Compose.spinCompact
#print axioms XuGap.Compose.spinCountable
#print axioms XuGap.Compose.spinMatrix
#print axioms XuGap.Compose.spinContinuous
#print axioms XuGap.Compose.spinBorel
#print axioms XuGap.Compose.spinMeasMul
#print axioms XuGap.Compose.spinHaar
#print axioms XuGap.Compose.pauli_hermitian
#print axioms XuGap.Compose.cartesian_pauli
#print axioms XuGap.Compose.pauli_cartesian
#print axioms XuGap.Compose.pauli_injective
#print axioms XuGap.Compose.pauli_add
#print axioms XuGap.Compose.pauli_smul
#print axioms XuGap.Compose.pauli_det
#print axioms XuGap.Compose.pauli_pair
#print axioms XuGap.Compose.continuous_pauli
#print axioms XuGap.Compose.continuous_cartesian
end XuGap

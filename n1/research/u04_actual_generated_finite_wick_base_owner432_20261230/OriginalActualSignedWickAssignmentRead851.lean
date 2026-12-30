import OriginalActualRecordPathAssignments851
import Mathlib.Tactic

/-! The true coefficient read of one fully resolved path assignment.
Its noncommutative ordered product has exactly one canonical output
word, or zero if collision. Its modulus is bounded by the product of
the actual local coefficient magnitudes, not a separate hpiece. -/
namespace XuGap.ActualSignedWickAssignmentRead851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
 ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualOrderedPathProduct851
 XuGap.MagneticGrid CliffordAlgebra
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}
variable {P:(i:Fin n)→Fin n→Type}
local notation "V" => (Out→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V

def actualAssignedTarget (target:∀i,O i→Out)(i:Fin n):
    SlotChoice (O:=O) (P:=P) i→Option Out
  | .inl p=>some (target i p)
  | _=>none

def actualAssignedCoeff (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(h:ℝ)(i:Fin n):
    SlotChoice (O:=O) (P:=P) i→ℂ:=
  actualPathChoiceCoeff (a i) (c i) h

theorem actualAssignedKernelProduct (w:List (Fin n))(a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(d:∀i,SlotChoice (O:=O) (P:=P) i):
    (w.map (fun i=>assignedTrueKernel a c target h i (d i))).prod=
      ((w.map (fun i=>actualAssignedCoeff a c h i (d i))).prod) •
        openProduct (signedBasis Out) (w.filterMap (fun i=>actualAssignedTarget target i (d i))):=by
  induction w with
  | nil=>simp [openProduct]
  | cons i w ih=>
    simp only [List.map_cons,List.prod_cons]
    rw [ih]
    cases hd:d i with
    | inl p=>
      have ht:(fun j:Fin n=>actualAssignedTarget target j (d j)) i=some (target i p):=by simp [hd,actualAssignedTarget]
      rw [show (List.filterMap (fun j:Fin n=>actualAssignedTarget target j (d j)) (i::w))=target i p::(w.filterMap (fun j=>actualAssignedTarget target j (d j))) from List.filterMap_cons_some ht]
      simp [assignedTrueKernel,actualAssignedCoeff,actualPathChoiceCoeff,openProduct,smul_smul,mul_comm]
    | inr q=>
      cases q with
      | inl p=>
        simp [hd,assignedTrueKernel,actualAssignedTarget,actualAssignedCoeff,
          actualPathChoiceCoeff,Algebra.algebraMap_eq_smul_one,smul_smul,mul_comm]
      | inr u=>simp [hd,assignedTrueKernel,actualAssignedTarget,actualAssignedCoeff,actualPathChoiceCoeff]

theorem actualCanonicalCoefficientBound (word:List Out)(target:Finset Out):
    ‖actualOutputCoefficient target (openProduct (signedBasis Out) word)‖≤1:=by
  rw [actualCanonicalCoefficient]
  classical
  cases h:actualCanonicalOpen word with
  | none=>simp
  | some q=>
    rcases q with ⟨z,w⟩
    by_cases he:w.toFinset=target
    · simp [he,(actualCanonicalOpenData word z w h).1]
    · simp [he]

theorem actualAssignedCoefficientBound (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (z:ℂ)(hz:‖z‖=1)(out:Finset Out):
    ‖actualOutputCoefficient out (z • actualOrderedProduct n (fun i=>assignedTrueKernel a c target h i (d i)))‖≤
      ∏i,‖actualAssignedCoeff a c h i (d i)‖:=by
  rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
  simp only [smul_eq_mul,norm_mul,hz,one_mul]
  rw [←List.prod_toFinset _ (List.nodup_finRange n)]
  have he:(List.finRange n).toFinset=(Finset.univ:Finset (Fin n)):=by ext i; simp
  rw [he,norm_prod]
  exact (mul_le_mul_of_nonneg_left (actualCanonicalCoefficientBound _ out)
    (Finset.prod_nonneg (fun _ _=>norm_nonneg _))).trans_eq (mul_one _)

end
end XuGap.ActualSignedWickAssignmentRead851
#print axioms XuGap.ActualSignedWickAssignmentRead851.actualAssignedKernelProduct
#print axioms XuGap.ActualSignedWickAssignmentRead851.actualCanonicalCoefficientBound
#print axioms XuGap.ActualSignedWickAssignmentRead851.actualAssignedCoefficientBound

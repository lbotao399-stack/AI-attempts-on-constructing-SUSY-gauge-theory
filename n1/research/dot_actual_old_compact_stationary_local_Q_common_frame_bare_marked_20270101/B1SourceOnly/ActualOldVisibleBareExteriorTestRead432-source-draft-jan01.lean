import ActualOldVisibleBareOwnChiralTest432
import ActualOldFullExteriorGaugeMap432

/-! The original bare Fields(3) spinor evaluation is a top exterior
coefficient after applying the actual test vectors to the outgoing
signed physical generator space. This is a concrete finite read of the
complete output bank, not an arbitrary linear functional or a projected
coefficient. The actual profile/curvature jet is evaluated on the same
original chronological coefficient bank before this contraction. -/
noncomputable section
open scoped BigOperators
open ReadingFit
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
namespace ActualOldVisiblePhysical432

variable {O : Type*} [Fintype O] [LinearOrder O]

/-- The target has one true Grassmann test coordinate per numbered
letter, so equal spinor tests still have distinct test positions.
O is the actual signed physical output coordinate type. -/
def actualBareTestVector432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) (o : O) : Fin l.length →₀ ℂ :=
  ∑ j : Fin l.length, Finsupp.single j (f (l.get j) o)

def actualBareTestLinear432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) :
    (O →₀ ℂ) →ₗ[ℂ] (Fin l.length →₀ ℂ) :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).constr ℂ (actualBareTestVector432 l f)

def actualBareTestExterior432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) :
    CoeffExt (Out:=O) →ₐ[ℂ] CoeffExt (Out:=Fin l.length) :=
  ExteriorAlgebra.map (actualBareTestLinear432 l f)

def actualBareTestRead432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) :
    CoeffExt (Out:=O) →ₗ[ℂ] ℂ :=
  (actualOutputCoefficient (Finset.univ : Finset (Fin l.length))).comp
    (actualBareTestExterior432 l f).toLinearMap

theorem actualBareTestLinear_generator432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) (o : O) :
    actualBareTestLinear432 l f (Finsupp.single o 1) = actualBareTestVector432 l f o := by
  unfold actualBareTestLinear432
  simpa only [Finsupp.coe_basisSingleOne] using
    (Module.Basis.constr_basis (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) ℂ
      (actualBareTestVector432 l f) o)

/-- Evaluate the actual complete coefficient bank: exact finite sum
over the true original exterior basis, once, with the genuine
numbered test-vector contraction on each basis word. Empty word
is the scalar augmentation, not a selected empty external mark. -/
theorem actualBareTestRead_expansion432 (l : ReadingFit.Word)
    (f : ReadingFit.Atom → O → ℂ) (F : CoeffExt (Out:=O)) :
    actualBareTestRead432 l f F =
      ∑ o : Finset O, actualBareTestRead432 l f (actualOutputBasis o) *
        actualOutputCoefficient o F := by
  conv_lhs => rw [← (actualOutputBasis (O:=O)).sum_repr F]
  simp only [map_sum,map_smul,smul_eq_mul,actualOutputCoefficient,Module.Basis.coord_apply,mul_comm]

/-- Fixed scalar curvature/profile derivative normalization multiplies
the same complete physical output value, not each guessed physical
label independently. Use actual coefficientwise derivative bank. -/
theorem actualBareOneLabelRead_expansion432
    {E : Type*} [Fintype E] [LinearOrder E]
    (l : ReadingFit.Word) (f : ReadingFit.Atom → O → ℂ)
    (F : Finset E → CoeffExt (Out:=O)) (e : E) (norm : ℂ) :
    norm * actualBareTestRead432 l f (F {e}) =
      ∑ o : Finset O, (norm * actualBareTestRead432 l f (actualOutputBasis o)) *
        actualOldMarkedOneLabelArray432 F e o := by
  rw [actualBareTestRead_expansion432,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [actualOldMarkedOneLabelArray432,mul_assoc]

end ActualOldVisiblePhysical432

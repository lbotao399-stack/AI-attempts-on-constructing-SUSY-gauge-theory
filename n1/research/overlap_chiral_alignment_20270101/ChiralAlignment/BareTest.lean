import ChiralAlignment.Bare
import ChiralAlignment.Symbol

/-! A fixed linear reading into the degree-six free space. The phases include the reversed product on the reflected letter. No scalar representative or matrix is chosen along a subsequence. -/

noncomputable section

open Filter Topology Set Function
open LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Construct
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open scoped ComplexConjugate
namespace ChiralAlignment

variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P} {n : Names}
  {R : Renormalization P.tr} {c d : ℂ}

def undiff : Coeff →ₗ[ℂ] Raw where
  toFun w := w []
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def project : Coeff →ₗ[ℂ] freeM.X 6 := pr 6 ∘ₗ literal.toLinearMap ∘ₗ undiff

theorem slots (V : Raw) : project (here V) = pr 6 (literal V) := by
  have a : undiff (here V) = V := Finsupp.single_eq_same
  rw [project,LinearMap.comp_apply,LinearMap.comp_apply,a]
  rfl

def positive (c : ℂ) := -c
def negative (c d : ℂ) := d⁻¹ * conj c

theorem coefficients (c d : ℂ) :
    project (here (c • plusRaw)) = positive c • x ∧
    project (here (mate (c • plusRaw) d)) = negative c d • y := by
  rw [slots,slots,mate,(Symmetry.refl (0-1)).map_smulₛₗ]
  simp only [map_smul,literal_pair.1,literal_pair.2,map_neg,positive,negative,
    mul_smul,smul_neg,neg_smul,x,y,and_self]

def rawMap (R : Renormalization P.tr) (X : LatticeGap.Xi.Auxiliary P)
    (i N : ℕ) : Label →ₗ[ℂ] freeM.X 6 :=
  (X.Z i N : ℂ)⁻¹ • (project ∘ₗ R.ren i N)

theorem raw_columns (h : Bare R X n c d) (i N : ℕ) :
    rawMap R X i N n.φ = positive c • x ∧ rawMap R X i N n.φb = negative c d • y := by
  obtain ⟨a,b⟩ := normalize h i N
  simp only [rawMap,LinearMap.smul_apply,LinearMap.comp_apply,← map_smul project,a,b]
  exact coefficients c d

theorem scales (a : c ≠ 0) (b : d ≠ 0) :
    positive c ≠ 0 ∧ negative c d ≠ 0 := by
  simp [positive,negative,a,b]

end ChiralAlignment

#print axioms ChiralAlignment.slots
#print axioms ChiralAlignment.coefficients
#print axioms ChiralAlignment.raw_columns
#print axioms ChiralAlignment.scales

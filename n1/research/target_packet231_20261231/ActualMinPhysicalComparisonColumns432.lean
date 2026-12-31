import ActualHardTwoRotatedParent432
import Paper.Symmetry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Literal CurrentComparison(1),(2), for the original full
six ordered spin pairs of weight 3 and twenty-four sorted
curvature-spin fields of weight 7/2. The two target chiral pair
directions are later read in the six-dimensional space, not a
replacement 2×2 inverse. Matrix columns are coefficients of
ordered raw stencils (no conjugation). Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix

abbrev ActualIncreasingSpinPair:={p:Fin 4×Fin 4 // p.1<p.2}
abbrev ActualIncreasingFace:={p:Fin 4×Fin 4 // p.1<p.2}
abbrev ActualLowStrength:=ActualIncreasingFace×Fin 4

/-- Complete original raw alternating pair action, on coefficient
columns. R is the actual target signed spin lift on raw letters;
the wedge determinant is bilinear, not Hermitian. -/
def actualRawPairCoefficientTurn (R:Matrix (Fin 4) (Fin 4) ℂ):
    Matrix ActualIncreasingSpinPair ActualIncreasingSpinPair ℂ:=
  fun out src=>R src.val.1 out.val.1*R src.val.2 out.val.2-
    R src.val.1 out.val.2*R src.val.2 out.val.1

/-- Physical oriented face signed permutation. The sign of ordering
the two transformed axes combines with the physical two axis signs. -/
def actualRawFaceCoefficientTurn (π:Equiv.Perm (Fin 4))(sgn:Fin 4→ℂ):
    Matrix ActualIncreasingFace ActualIncreasingFace ℂ:=
  fun out src=>
    sgn src.val.1*sgn src.val.2*
      ((if out.val.1=π src.val.1 ∧ out.val.2=π src.val.2 then 1 else 0)-
       (if out.val.1=π src.val.2 ∧ out.val.2=π src.val.1 then 1 else 0))

def actualRawStrengthCoefficientTurn (π:Equiv.Perm (Fin 4))(sgn:Fin 4→ℂ)
    (R:Matrix (Fin 4) (Fin 4) ℂ):Matrix ActualLowStrength ActualLowStrength ℂ:=
  fun out src=>actualRawFaceCoefficientTurn π sgn out.1 src.1*R src.2 out.2

/-- Exact #2355 quarterSpin, and quarterSite axes g e_i=e_j,
g e_j=−e_i. These raw actions are for the common centered clover
stencil, not the one-sided physical forward face at finite cutoff. -/
def actualTargetQuarterSpin (i j:Fin 4):Matrix (Fin 4) (Fin 4) ℂ:=
  ((Real.sqrt 2:ℝ):ℂ)⁻¹ • (1+Paper.gamma i*Paper.gamma j)
def actualTargetQuarterAxisSign (j:Fin 4)(μ:Fin 4):ℂ:=if μ=j then -1 else 1

def actualQuarterPairColumn (i j:Fin 4):
    Matrix ActualIncreasingSpinPair ActualIncreasingSpinPair ℂ:=
  actualRawPairCoefficientTurn (actualTargetQuarterSpin i j)

def actualQuarterStrengthColumn (i j:Fin 4):
    Matrix ActualLowStrength ActualLowStrength ℂ:=
  actualRawStrengthCoefficientTurn (Equiv.swap i j) (actualTargetQuarterAxisSign j)
    (actualTargetQuarterSpin i j)

/-- Exact target two chiral pair coordinates inside full six: the
coefficient of ordered XαXβ from original antisymmetric chargeC
projected to P±. Factor two resolves both ordered raw occurrences;
no normalization inferred from this finite algebra. -/
def actualTargetChiralPairCoefficient (upper:Bool)(p:ActualIncreasingSpinPair):ℂ:=
  let T:=Paper.chargeConj * ((1/2:ℂ) •
       (1+(if upper then 1 else -1:ℂ) • Paper.gammaFive))
  T p.val.1 p.val.2-T p.val.2 p.val.1

/-- Ordered inverse product M_{N−1}^{-1} ... M_0^{-1} from actual
singleton return matrices in chronological list order. The first
hard-two clover inverse is a genuine additional factor in this
list, not a new independently fit raw reference. -/
def actualMinOrderedInverse {F:Type}[Fintype F][DecidableEq F]:
    List (Matrix F F ℂ)→Matrix F F ℂ
  | []=>1
  | M::rest=>actualMinOrderedInverse rest*M⁻¹

/-- Literal CurrentComparison(1), without the later common a^4
smearing factor. w=3: n=0,k=2; w=7/2: n=1,k=1. -/
def actualCurrentPairColumns (_t h:ℝ)(M:List (Matrix ActualIncreasingSpinPair ActualIncreasingSpinPair ℂ)):
    Matrix ActualIncreasingSpinPair ActualIncreasingSpinPair ℂ:=
  ((h:ℂ)⁻¹)^2 • actualMinOrderedInverse M

def actualCurrentStrengthColumns (t h:ℝ)(M:List (Matrix ActualLowStrength ActualLowStrength ℂ)):
    Matrix ActualLowStrength ActualLowStrength ℂ:=
  ((t:ℂ)⁻¹*(h:ℂ)⁻¹) • actualMinOrderedInverse M

section ExactInverse
variable {F:Type}[Fintype F][DecidableEq F]
variable (D:Matrix F F ℂ)

theorem actualMinInverseCommutes (M:Matrix F F ℂ)
    (hM:IsUnit M)(h:M*D=D*M):M⁻¹*D=D*M⁻¹:=by
  have hL:M⁻¹*M=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hR:M*M⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  calc
    M⁻¹*D=M⁻¹*D*(M*M⁻¹):=by rw [hR,mul_one]
    _=M⁻¹*(D*M)*M⁻¹:=by simp [Matrix.mul_assoc]
    _=M⁻¹*(M*D)*M⁻¹:=by rw [h]
    _=D*M⁻¹:=by rw [←Matrix.mul_assoc M⁻¹ M D,hL,one_mul]

theorem actualMinOrderedInverseCommutes (M:List (Matrix F F ℂ))
    (hUnit:∀A∈M,IsUnit A)(hTurn:∀A∈M,A*D=D*A):
    actualMinOrderedInverse M*D=D*actualMinOrderedInverse M:=by
  induction M with
  | nil=>simp [actualMinOrderedInverse]
  | cons A M ih=>
    have ha:=actualMinInverseCommutes D A (hUnit A (by simp)) (hTurn A (by simp))
    have hm:=ih (fun T h=>hUnit T (by simp [h])) (fun T h=>hTurn T (by simp [h]))
    unfold actualMinOrderedInverse
    rw [Matrix.mul_assoc,ha,←Matrix.mul_assoc,hm,Matrix.mul_assoc]

/-- Actual finite comparison from the TWO prescribed CurrentComparison
columns. Intertwining is required of their actual raw coefficient
maps (from signed local placement average + normalized uniqueness),
not of an arbitrary renormalization fit. -/
def actualCurrentComparisonU (C1 C2:Matrix F F ℂ):Matrix F F ℂ:=C2⁻¹*C1

theorem actualCurrentComparisonU_intertwines (C1 C2 D1 D2 Draw:Matrix F F ℂ)
    (hC2:IsUnit C2)(h1:C1*D1=Draw*C1)(h2:C2*D2=Draw*C2):
    actualCurrentComparisonU C1 C2*D1=D2*actualCurrentComparisonU C1 C2:=by
  have hL:C2⁻¹*C2=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC2)
  have hR:C2*C2⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC2)
  have hinv:C2⁻¹*Draw=D2*C2⁻¹:=by
    calc
      C2⁻¹*Draw=C2⁻¹*Draw*(C2*C2⁻¹):=by rw [hR,mul_one]
      _=C2⁻¹*(Draw*C2)*C2⁻¹:=by simp [Matrix.mul_assoc]
      _=C2⁻¹*(C2*D2)*C2⁻¹:=by rw [h2]
      _=D2*C2⁻¹:=by rw [←Matrix.mul_assoc C2⁻¹ C2 D2,hL,one_mul]
  unfold actualCurrentComparisonU
  rw [Matrix.mul_assoc,h1,←Matrix.mul_assoc,hinv,Matrix.mul_assoc]

end ExactInverse
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualMinOrderedInverseCommutes
#print axioms Step17Source.Occupied.Marked.actualCurrentComparisonU_intertwines

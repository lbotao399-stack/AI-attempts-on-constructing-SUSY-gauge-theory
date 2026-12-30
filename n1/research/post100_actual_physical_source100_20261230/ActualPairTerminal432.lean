import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Set Filter
namespace ActualPairTerminal432

/-- Gram floor on the actual occupied plus block, not determinant floor. -/
theorem det_floor_of_actual_gram {r : Type*} [Fintype r] [DecidableEq r]
    (B : Matrix r r ℂ) (g : ℝ) (hg : 0 < g)
    (hH : (Bᴴ * B).IsHermitian)
    (hGram : ∀ v : EuclideanSpace ℂ r,
      g^2 * ‖v‖^2 ≤ (dotProduct (star (⇑v : r → ℂ))
          ((Bᴴ*B).mulVec (⇑v : r → ℂ))).re)
    (A : ℝ) (hA : 0 ≤ A) (hDet : B.det = (A : ℂ)) :
    g^(Fintype.card r) ≤ A := by
  have he : ∀ j, g^2 ≤ hH.eigenvalues j := by
    intro j
    have q := hGram (hH.eigenvectorBasis j)
    rw [hH.eigenvalues_eq j]
    simpa [hH.eigenvectorBasis.orthonormal.1 j] using q
  have hp : (∏ _ : r, g^2) ≤ ∏ j, hH.eigenvalues j :=
    Finset.prod_le_prod (fun _ _ => sq_nonneg g) (fun j _ => he j)
  have hd := hH.det_eq_prod_eigenvalues
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hDet] at hd
  have hreal : A^2 = ∏ j, hH.eigenvalues j := by
    have hh : ((A^2 : ℝ) : ℂ) = ((∏ j, hH.eigenvalues j : ℝ) : ℂ) := by
      push_cast
      simpa [pow_two] using hd
    exact_mod_cast hh
  rw [Finset.prod_const, Finset.card_univ, hreal.symm] at hp
  rw [pow_right_comm] at hp
  exact (sq_le_sq₀ (by positivity : 0 ≤ g ^ Fintype.card r) hA).mp hp

/-- The actual lower singular estimate is sufficient; no Gram premise. -/
theorem det_floor_of_actual_singular {r : Type*} [Fintype r] [DecidableEq r]
    (B : Matrix r r ℂ) (g : ℝ) (hg : 0 < g)
    (hSing : ∀ v : EuclideanSpace ℂ r,
      g * ‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (A : ℝ) (hA : 0 ≤ A) (hDet : B.det = (A : ℂ)) :
    g^(Fintype.card r) ≤ A := by
  apply det_floor_of_actual_gram B g hg (Matrix.isHermitian_conjTranspose_mul_self B) _ A hA hDet
  intro v
  have hh : g^2 * ‖v‖^2 ≤ ‖Matrix.toEuclideanLin B v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hg.le (norm_nonneg _)) (hSing v) 2
  have hident : (dotProduct (star (⇑v : r → ℂ))
      ((Bᴴ*B).mulVec (⇑v : r → ℂ))).re =
      ‖Matrix.toEuclideanLin B v‖^2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    change (dotProduct (star (WithLp.ofLp (Matrix.toEuclideanLin B v)))
      (WithLp.ofLp (Matrix.toEuclideanLin B v))).re = _
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [hident]
  exact hh

/-- Lower singular value under an actual perturbation of the plus block
in common coordinates. -/
theorem singular_floor_perturbation {r : Type*} [Fintype r] [DecidableEq r]
    (B B₀ : Matrix r r ℂ) (g δ : ℝ)
    (hOld : ∀ v : EuclideanSpace ℂ r, g * ‖v‖ ≤ ‖Matrix.toEuclideanLin B₀ v‖)
    (hDelta : ∀ v : EuclideanSpace ℂ r,
      ‖Matrix.toEuclideanLin (B₀-B) v‖ ≤ δ * ‖v‖) :
    ∀ v : EuclideanSpace ℂ r, (g-δ)*‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖ := by
  intro v
  have h := norm_add_le (Matrix.toEuclideanLin (B₀-B) v) (Matrix.toEuclideanLin B v)
  have he : Matrix.toEuclideanLin (B₀-B) v + Matrix.toEuclideanLin B v =
      Matrix.toEuclideanLin B₀ v := by
    rw [map_sub, LinearMap.sub_apply, sub_add_cancel]
  rw [he] at h
  have hh := (hOld v).trans (h.trans (add_le_add_left (hDelta v) _))
  rw [sub_mul]
  linarith

/-- Sum the actual complete finite exterior records with their own
coefficient and slot bound; no lower of the read is assumed. -/
theorem complete_record_error {J : Type*} [Fintype J]
    (coeff read : J → ℝ) (slots : J → ℕ) (h A δ : ℝ)
    (_hh : 0 ≤ h) (hA : 0 ≤ A)
    (hRead : ∀ j, |read j| ≤ A*h^(slots j))
    (hCoeff : (∑ j, |coeff j| *h^(slots j)) ≤ δ) :
    |∑ j, coeff j * read j| ≤ A*δ := by
  calc
    _ ≤ ∑ j, |coeff j * read j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, A*(|coeff j| *h^(slots j)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      calc
        _ ≤ |coeff j| *(A*h^(slots j)) := mul_le_mul_of_nonneg_left (hRead j) (abs_nonneg _)
        _ = _ := by ring
    _ = A*(∑ j, |coeff j| *h^(slots j)) := by rw [Finset.mul_sum]
    _ ≤ A*δ := mul_le_mul_of_nonneg_left hCoeff hA

/-- First boxes relative vacuum read from the actual complete expansion
rather than hRel itself. A is the exact common occupied paired amplitude. -/
theorem vacuum_actual_complete_floor {J : Type*} [Fintype J]
    (coeff read : J → ℝ) (slots : J → ℕ) (h A A₀ G G₀ K : ℝ)
    (hh : 0 ≤ h) (hA₀ : 0 < A₀) (hG₀ : 0 < G₀)
    (hA : A₀ ≤ A) (hG : G₀ ≤ G)
    (hRead : ∀ j, |read j| ≤ A*h^(slots j))
    (hCoeff : (∑ j, |coeff j| *h^(slots j)) ≤ 1/2)
    (hK : K=G*(A+∑ j, coeff j*read j)) :
    G₀*A₀/2 ≤ K := by
  have hApos : 0 < A := hA₀.trans_le hA
  have hGpos : 0 < G := hG₀.trans_le hG
  have hErr := complete_record_error coeff read slots h A (1/2) hh hApos.le hRead hCoeff
  have hread : A/2 ≤ A+∑ j, coeff j*read j := by
    have hneg := neg_le_abs (∑ j, coeff j*read j)
    linarith
  rw [hK]
  calc
    _ = G₀*(A₀/2) := by ring
    _ ≤ G*(A/2) := mul_le_mul hG (div_le_div_of_nonneg_right hA (by norm_num)) (by positivity) hGpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hread hGpos.le

/-- Pair(9): full regular/joint/discarded terms have four missing slot
gain. The actual lead is retained separately, with its genuine finite
sample reading approximation. No hPair on K is assumed. -/
theorem charged_pair_actual_complete_floor {J : Type*} [Fintype J]
    (coeff read : J → ℝ) (slots : J → ℕ)
    (h A A₀ G G₀ n Z pol eLead L err K : ℝ)
    (hh : 0 ≤ h) (hA₀ : 0 < A₀) (hG₀ : 0 < G₀)
    (hn : 0 < n) (hZ : 0 < Z) (hL : 0 < L)
    (hA : A₀ ≤ A) (hG : G₀ ≤ G)
    (hRead : ∀ j, |read j| ≤ (A*n⁻¹^8)*h^(slots j))
    (hCoeff : (∑ j, |coeff j| *h^(slots j)) ≤ err)
    (hLead : |eLead| ≤ L)
    (hBudget : n⁻¹^8 * err ≤ Z*L)
    (hPol : 3*L ≤ pol)
    (hK : K=G*(A*Z*(pol+eLead)+∑ j, coeff j*read j)) :
    G₀*A₀*Z*L ≤ K := by
  have hApos : 0 < A := hA₀.trans_le hA
  have hGpos : 0 < G := hG₀.trans_le hG
  have hErr := complete_record_error coeff read slots h (A*n⁻¹^8) err hh (by positivity) hRead hCoeff
  have hErr' : |∑ j, coeff j*read j| ≤ A*Z*L := by
    calc
      _ ≤ (A*n⁻¹^8)*err := hErr
      _ = A*(n⁻¹^8*err) := by ring
      _ ≤ A*(Z*L) := mul_le_mul_of_nonneg_left hBudget hApos.le
      _ = A*Z*L := by ring
  have hLead' : 2*L ≤ pol+eLead := by
    have hneg := neg_le_abs eLead
    linarith
  have hLeading : A*Z*(2*L) ≤ A*Z*(pol+eLead) :=
    mul_le_mul_of_nonneg_left hLead' (mul_nonneg hApos.le hZ.le)
  have hread : A*Z*L ≤ A*Z*(pol+eLead)+∑ j, coeff j*read j := by
    have hneg := neg_le_abs (∑ j, coeff j*read j)
    linarith
  rw [hK]
  calc
    _ = G₀*(A₀*Z*L) := by ring
    _ ≤ G*(A*Z*L) := mul_le_mul hG
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hZ.le) hL.le) (by positivity) hGpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hread hGpos.le

/-- Supply the literal hRel field of NativePairActualVacuumSource947
from the actual finite exterior expansion, with no final scalar floor. -/
theorem vacuum_relative_read {J : Type*} [Fintype J]
    (coeff read : J → ℝ) (slots : J → ℕ) (h A G K : ℝ)
    (hh : 0 ≤ h) (hA : 0 < A)
    (hRead : ∀ j, |read j| ≤ A*h^(slots j))
    (hCoeff : (∑ j, |coeff j| * h^(slots j)) ≤ 1/2)
    (hK : K=G*(A+∑ j, coeff j*read j)) :
    ∃ R : ℝ, |R-1| ≤ 1/2 ∧ K=G*A*R := by
  have hErr := complete_record_error coeff read slots h A (1/2) hh hA.le hRead hCoeff
  let E : ℝ := ∑ j, coeff j*read j
  refine ⟨1+E/A, ?_, ?_⟩
  · have hh' : |E/A| ≤ 1/2 := by
      rw [abs_div, abs_of_pos hA]
      apply (div_le_iff₀ hA).2
      dsimp [E]
      simpa [mul_comm] using hErr
    rw [show 1+E/A-1 = E/A by ring]
    exact hh'
  · rw [hK]
    dsimp [E]
    field_simp

/-- Supply the literal hPair field of the original Pair9CutoffSource
from the actual weighted complete read and relative four-slot cap. -/
theorem charged_pair9_relative_read {J : Type*} [Fintype J]
    (coeff read : J → ℝ) (slots : J → ℕ)
    (h A G n Z pol eLead L err K : ℝ)
    (hh : 0 ≤ h) (hA : 0 < A)
    (hn : 0 < n) (hZ : 0 < Z)
    (hRead : ∀ j, |read j| ≤ (A*n⁻¹^8)*h^(slots j))
    (hCoeff : (∑ j, |coeff j| * h^(slots j)) ≤ err)
    (hLead : |eLead| ≤ L)
    (hBudget : n⁻¹^8 * err ≤ Z*L)
    (hK : K=G*(A*Z*(pol+eLead)+∑ j, coeff j*read j)) :
    ∃ e : ℝ, |e| ≤ 2*L ∧ K=(G*A*Z)*(pol+e) := by
  have hErr := complete_record_error coeff read slots h (A*n⁻¹^8) err hh (by positivity) hRead hCoeff
  let E : ℝ := ∑ j, coeff j*read j
  have hh' : |E/(A*Z)| ≤ L := by
    rw [abs_div, abs_of_pos (mul_pos hA hZ)]
    apply (div_le_iff₀ (mul_pos hA hZ)).2
    calc
      _ ≤ (A*n⁻¹^8)*err := hErr
      _ = A*(n⁻¹^8*err) := by ring
      _ ≤ A*(Z*L) := mul_le_mul_of_nonneg_left hBudget hA.le
      _ = _ := by ring
  refine ⟨eLead+E/(A*Z),(abs_add_le _ _).trans (by linarith),?_⟩
  rw [hK]
  dsimp [E]
  field_simp
  ring

/-- Direct native full-rank hA and hRel suppliers, with literal First
boxes exponent and physical positive paired orientation. -/
theorem vacuum_flat_source_fields {J : Type*} [Fintype J]
    (n : ℕ) [NeZero n] (c h A G K : ℝ) (hc : 0 < c)
    (B : Matrix (Fin (6*n^4)) (Fin (6*n^4)) ℂ)
    (hA : 0 ≤ A) (hDet : B.det = (A : ℂ))
    (hSing : ∀ v : EuclideanSpace ℂ (Fin (6*n^4)),
      (c/(2*(n:ℝ)))*‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (coeff read : J → ℝ) (slots : J → ℕ) (hh : 0 ≤ h)
    (hRead : ∀ j, |read j| ≤ A*h^(slots j))
    (hCoeff : (∑ j, |coeff j| * h^(slots j)) ≤ 1/2)
    (hK : K=G*(A+∑ j, coeff j*read j)) :
    (c/(2*(n:ℝ)))^(6*n^4) ≤ A ∧
      ∃ R : ℝ, |R-1|≤1/2 ∧ K=G*A*R := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : 0 < c/(2*(n:ℝ)) := by positivity
  have hfloor : (c/(2*(n:ℝ)))^(6*n^4) ≤ A := by
    simpa only [Fintype.card_fin] using det_floor_of_actual_singular B _ hg hSing A hA hDet
  have hApos : 0 < A := (pow_pos hg _).trans_le hfloor
  exact ⟨hfloor, vacuum_relative_read coeff read slots h A G K hh hApos hRead hCoeff hK⟩

/-- Direct native reduced hAfloor/hPair inputs, literal Band(9) and
Pair(9) including the original a₀ and h reciprocal normalization.
The two h parameters are kept distinct (coefficient weight and
normalization) only to permit any equivalent letter convention. -/
theorem charged_pair9_source_fields {J : Type*} [Fintype J]
    (n : ℕ) [NeZero n] (c h a₀ hnorm A G K pol eLead L err : ℝ)
    (hc : 0 < c) (ha₀ : 0 < a₀) (hhnorm : 0 < hnorm)
    (B : Matrix (Fin (6*n^4-4)) (Fin (6*n^4-4)) ℂ)
    (hA : 0 ≤ A) (hDet : B.det = (A : ℂ))
    (hSing : ∀ v : EuclideanSpace ℂ (Fin (6*n^4-4)),
      (c/(n:ℝ))*‖v‖ ≤ ‖Matrix.toEuclideanLin B v‖)
    (coeff read : J → ℝ) (slots : J → ℕ) (hh : 0 ≤ h)
    (hRead : ∀ j, |read j| ≤ (A*((n:ℝ)⁻¹)^8)*h^(slots j))
    (hCoeff : (∑ j, |coeff j| * h^(slots j)) ≤ err)
    (hLead : |eLead|≤L)
    (hBudget : ((n:ℝ)⁻¹)^8*err ≤ (a₀^8*(hnorm⁻¹)^4)*L)
    (hK : K=G*(A*(a₀^8*(hnorm⁻¹)^4)*(pol+eLead)+∑ j, coeff j*read j)) :
    (c/(n:ℝ))^(6*n^4-4) ≤ A ∧
      ∃ e : ℝ, |e|≤2*L ∧ K=(G*A*a₀^8*(hnorm⁻¹)^4)*(pol+e) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : 0 < c/(n:ℝ) := by positivity
  have hfloor : (c/(n:ℝ))^(6*n^4-4) ≤ A := by
    simpa only [Fintype.card_fin] using det_floor_of_actual_singular B _ hg hSing A hA hDet
  have hApos : 0 < A := (pow_pos hg _).trans_le hfloor
  have hZ : 0 < a₀^8*(hnorm⁻¹)^4 := by positivity
  obtain ⟨e,he,hread⟩ := charged_pair9_relative_read coeff read slots h A G (n:ℝ)
    (a₀^8*(hnorm⁻¹)^4) pol eLead L err K hh hApos hn hZ
    hRead hCoeff hLead hBudget hK
  refine ⟨hfloor,e,he,?_⟩
  rw [hread]
  ring

end ActualPairTerminal432
#print axioms ActualPairTerminal432.det_floor_of_actual_gram
#print axioms ActualPairTerminal432.det_floor_of_actual_singular
#print axioms ActualPairTerminal432.singular_floor_perturbation

#print axioms ActualPairTerminal432.complete_record_error
#print axioms ActualPairTerminal432.vacuum_actual_complete_floor
#print axioms ActualPairTerminal432.charged_pair_actual_complete_floor

#print axioms ActualPairTerminal432.vacuum_relative_read
#print axioms ActualPairTerminal432.charged_pair9_relative_read

#print axioms ActualPairTerminal432.vacuum_flat_source_fields
#print axioms ActualPairTerminal432.charged_pair9_source_fields


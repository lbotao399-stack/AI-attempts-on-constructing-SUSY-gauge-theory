import XuGap.MultipletTransport
import XuGap.ShellCharges

/-!
# The sharp energy cost for both polarized supercharges
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : WeylPair) (hu : spinRay u 0 = 1) (he : 0 < E)

omit [CompleteSpace H] in
include hu in
theorem spinEval_sq (v : Fin 2 → H) :
    ‖spinEval u v‖^2 ≤ ‖v 0‖^2 + ‖v 1‖^2 := by
  rw [spinRay_time,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hu
  have h := norm_add_le (u 0 • v 0) (u 1 • v 1)
  rw [norm_smul,norm_smul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have hw := sq_nonneg (‖u 0‖*‖v 1‖-‖u 1‖*‖v 0‖)
  nlinarith only [hw,congrArg (fun t : ℝ => t * (‖v 0‖^2 + ‖v 1‖^2)) hu]

include hu in
theorem spinRay_conj_one : spinRay (conj u) 0 = 1 := by
  simpa [spinRay_time] using hu

variable (X : ContinuumSector S L ι)
def ContinuumSector.rayQ (E : ℝ) :=
  spinEval u (fun i => X.fields.susy.bandQ X.energy i E)

def ContinuumSector.rayBar (E : ℝ) :=
  spinEval (conj u) (fun i => X.fields.susy.bandBar X.energy i E)

include he in
theorem ContinuumSector.band_cost (x : H) :
    (∑ i, (‖X.fields.susy.bandQ X.energy i E x‖^2 +
      ‖X.fields.susy.bandBar X.energy i E x‖^2)) ≤ (2 * Real.sqrt E * ‖x‖)^2 := by
  let v := X.energy.core he.le x
  let T := X.fields.susy
  simp only [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he.le]
  change (∑ i, (‖T.Q i v‖^2 + ‖T.bar i v‖^2)) ≤ _
  rw [T.charge_cost]
  have h := X.energy.low E he.le v (X.energy.core_fixed he.le x)
  have k := (Complex.re_le_norm ⟪v,T.P 0 v⟫_ℂ).trans (norm_inner_le_norm v (T.P 0 v))
  refine (mul_le_mul_of_nonneg_left (k.trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have hv : ‖v‖ ≤ ‖x‖ := X.energy.core_contract he.le x
  rw [mul_pow,mul_pow,Real.sq_sqrt he.le]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) he.le]

include hu he in
theorem ContinuumSector.polar_cost :
    ‖X.rayQ u E‖ ≤ 2 * Real.sqrt E ∧ ‖X.rayBar u E‖ ≤ 2 * Real.sqrt E := by
  have h (x : H) := X.band_cost he x
  simp only [Fin.sum_univ_two] at h
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have k := spinEval_sq u hu (fun i => X.fields.susy.bandQ X.energy i E x)
    have t : ‖X.rayQ u E x‖^2 ≤ (2 * Real.sqrt E * ‖x‖)^2 := by
      refine k.trans ?_
      nlinarith [h x,sq_nonneg ‖X.fields.susy.bandBar X.energy 0 E x‖,
        sq_nonneg ‖X.fields.susy.bandBar X.energy 1 E x‖]
    exact le_of_sq_le_sq t (by positivity)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have k := spinEval_sq (conj u) (spinRay_conj_one u hu)
    (fun i => X.fields.susy.bandBar X.energy i E x)
  have t : ‖X.rayBar u E x‖^2 ≤ (2 * Real.sqrt E * ‖x‖)^2 := by
    refine k.trans ?_
    nlinarith [h x,sq_nonneg ‖X.fields.susy.bandQ X.energy 0 E x‖,
      sq_nonneg ‖X.fields.susy.bandQ X.energy 1 E x‖]
  exact le_of_sq_le_sq t (by positivity)

#print axioms XuGap.spinEval_sq
#print axioms XuGap.spinRay_conj_one
#print axioms XuGap.ContinuumSector.band_cost
#print axioms XuGap.ContinuumSector.polar_cost

end XuGap

import XuGap.Sprint07ActualWindow
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Topology.Compactness.SigmaCompact

/-!
The exact failure event is Borel in the original pair of matrices. This
does not require any choice of measurable eigenvectors, rank stratum,
minimum-cost dual, or threshold avoidance. All witnesses live in one
finite-dimensional space for each fixed regulator.
-/

noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 LinearMap Set
open scoped InnerProductSpace

variable {n m : ℕ}

/-- Eigenvalues and unnormalized summands. Zero summands are allowed. -/
abbrev Pieces (n : ℕ) := Slot n → ℝ × Fine n

def assemble (v : Pieces n) : Fine n := ∑ i, (v i).2

abbrev DataPair (n m : ℕ) := (Fine n →L[ℂ] Fine n) × (Fine n →L[ℂ] Fine m)

/-- A strict failure is encoded by the closed equation a times the
shortfall equals one, with a nonnegative. -/
def Incident (q τ : ℝ) (p : DataPair n m) (v : Pieces n) (a : ℝ) : Prop :=
  (∀ i, q ≤ (v i).1 ∧ ∀ x, ⟪p.1 x, p.1 (v i).2⟫_ℂ =
    ((v i).1 : ℂ) * ⟪x, (v i).2⟫_ℂ) ∧
  p.2 (assemble v) = 0 ∧ 0 ≤ a ∧
  a * (τ * ‖assemble v‖^2 - ‖p.1 (assemble v)‖^2) = 1

theorem closed_incident (q τ : ℝ) :
    IsClosed {z : DataPair n m × Pieces n × ℝ | Incident q τ z.1 z.2.1 z.2.2} := by
  have hs : Continuous (assemble (n := n)) := by unfold assemble; fun_prop
  unfold Incident
  simp only [setOf_and, setOf_forall]
  refine (isClosed_iInter fun i => (isClosed_le continuous_const ?_).inter
    (isClosed_iInter fun x => isClosed_eq ?_ ?_)).inter
      ((isClosed_eq ?_ continuous_const).inter
        ((isClosed_le continuous_const ?_).inter (isClosed_eq ?_ continuous_const)))
  all_goals fun_prop

/-- The bad set is a countable union of compact sets in matrix data. -/
theorem measurable_incident (q τ : ℝ) :
    MeasurableSet {p : DataPair n m | ∃ v a, Incident q τ p v a} := by
  let S := {z : DataPair n m × Pieces n × ℝ | Incident q τ z.1 z.2.1 z.2.2}
  have hP (k : ℕ) : ProperSpace (Fine n →L[ℂ] Fine k) := by
    haveI : FiniteDimensional ℂ (Fine n →L[ℂ] Fine k) :=
      FiniteDimensional.of_injective
        (ContinuousLinearMap.coeLM ℂ : (Fine n →L[ℂ] Fine k) →ₗ[ℂ] (Fine n →ₗ[ℂ] Fine k))
        ContinuousLinearMap.coe_injective
    exact FiniteDimensional.proper ℂ _
  haveI := hP n
  haveI := hP m
  haveI : ProperSpace (Pieces n) := FiniteDimensional.proper ℝ _
  have hu : IsSigmaCompact (univ : Set (DataPair n m × Pieces n × ℝ)) := by
    rw [← Metric.iUnion_closedBall_nat (0 : DataPair n m × Pieces n × ℝ)]
    exact isSigmaCompact_iUnion_of_isCompact _ (fun _ => isCompact_closedBall _ _)
  have hs : IsSigmaCompact S := hu.of_isClosed_subset (closed_incident q τ) (subset_univ _)
  have he : {p : DataPair n m | ∃ v a, Incident q τ p v a} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨v, a, ha⟩
      exact ⟨(p, v, a), ha, rfl⟩
    · rintro ⟨⟨p, v, a⟩, ha, rfl⟩
      exact ⟨v, a, ha⟩
  obtain ⟨K, hK, heq⟩ := hs.image continuous_fst
  rw [he, ← heq]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

variable [NeZero n] (U : Config n) (B : Fine n →ₗ[ℂ] Fine m) (q τ : ℝ)

/-- Even for a repeated eigenvalue, a regular eigenvector is fixed by
the mask, independently of the chosen native basis. -/
theorem mask_eigen (r : ℝ) (hr : q ≤ r) (v : Fine n)
    (hv : ∀ x, ⟪dirac U x, dirac U v⟫_ℂ = (r : ℂ) * ⟪x, v⟫_ℂ) :
    mask U q v = v := by
  apply (basis U).repr.injective
  apply PiLp.ext
  intro i
  rw [mask, regular_coord]
  split
  · rfl
  next hi =>
    have he := hv (basis U i)
    rw [← adjoint_inner_left (dirac U), native_eigen, inner_smul_left,
      Complex.conj_ofReal] at he
    have hne : (energy U i : ℂ) ≠ (r : ℂ) := by
      exact_mod_cast ((lt_of_not_ge hi).trans_le hr).ne
    rw [OrthonormalBasis.repr_apply_apply]
    exact ((mul_eq_mul_right_iff.mp he).resolve_left hne).symm

theorem incident_iff :
    (∃ v a, Incident q τ ((dirac U).toContinuousLinearMap, B.toContinuousLinearMap) v a) ↔
      ¬ HiddenGap U B q τ := by
  constructor
  · rintro ⟨v, a, hv, hb, ha, he⟩ hgap
    have hm : mask U q (assemble v) = assemble v := by
      rw [assemble, map_sum]
      exact Finset.sum_congr rfl fun i _ => mask_eigen U q _ (hv i).1 _ (hv i).2
    have hh := hgap _ hm ((normalized_zero_iff B _).mpr hb)
    have hx := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hh)
    change a * (τ * ‖assemble v‖^2 - ‖dirac U (assemble v)‖^2) = 1 at he
    rw [he] at hx
    exact (not_le.mpr zero_lt_one) hx
  · intro h
    unfold HiddenGap at h
    push_neg at h
    obtain ⟨u, hu, hb, he⟩ := h
    let v : Pieces n := fun i => (max q (energy U i), (basis U).repr u i • basis U i)
    have hs : assemble v = u := (basis U).sum_repr u
    let d := τ * ‖u‖^2 - ‖dirac U u‖^2
    have hd : 0 < d := sub_pos.mpr he
    refine ⟨v, d⁻¹, ?_, ?_, (inv_pos.mpr hd).le, ?_⟩
    · intro i
      refine ⟨le_max_left _ _, fun x => ?_⟩
      change ⟪dirac U x, dirac U ((basis U).repr u i • basis U i)⟫_ℂ =
        ((max q (energy U i) : ℝ) : ℂ) * ⟪x, (basis U).repr u i • basis U i⟫_ℂ
      by_cases hi : q ≤ energy U i
      · rw [max_eq_right hi, ← adjoint_inner_right, map_smul, map_smul, native_eigen,
          smul_comm, inner_smul_right]
      · have hz : (basis U).repr u i = 0 := by
          have eqn := regular_coord (basis U) (energy U) q u i
          rw [← show regular (basis U) (energy U) q u = u from hu]
          exact eqn.trans (if_neg hi)
        simp [hz]
    · change B (assemble v) = 0
      rw [hs, ← normalized_zero_iff]
      exact hb
    · change d⁻¹ * (τ * ‖assemble v‖^2 - ‖dirac U (assemble v)‖^2) = 1
      rw [hs]
      exact inv_mul_cancel₀ hd.ne'

/-- Pullback under the original history data, without a measurable
optimizer hypothesis. -/
theorem measurable_failure {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → Config n) (obs : Ω → Fine n →ₗ[ℂ] Fine m)
    (hD : Measurable fun ω => (dirac (g ω)).toContinuousLinearMap)
    (hB : Measurable fun ω => (obs ω).toContinuousLinearMap) :
    MeasurableSet {ω | ¬ HiddenGap (g ω) (obs ω) q τ} := by
  simp_rw [← incident_iff]
  exact (hD.prodMk hB) (measurable_incident q τ)

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.Pieces
#print axioms XuGap.Sprint07.Actual.assemble
#print axioms XuGap.Sprint07.Actual.DataPair
#print axioms XuGap.Sprint07.Actual.Incident
#print axioms XuGap.Sprint07.Actual.closed_incident
#print axioms XuGap.Sprint07.Actual.measurable_incident
#print axioms XuGap.Sprint07.Actual.mask_eigen
#print axioms XuGap.Sprint07.Actual.incident_iff
#print axioms XuGap.Sprint07.Actual.measurable_failure

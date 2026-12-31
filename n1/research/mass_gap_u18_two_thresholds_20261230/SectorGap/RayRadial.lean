import SectorGap.RayUniform
import LatticeDag.XiSymmetry
import Recon.Proof.TurnCut

/-!
# Rotation of an arbitrary separation to the positive time axis

The named scalars transform trivially in the reconstructed label
space. The lattice representatives may change by null fields.
Covariance is applied only to distinct points.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Function Matrix Point LatticeDag.FieldNodes LatticeDag.Xi

def Turn : Prop :=
  ∀ {n : E4}, ‖n‖ = 1 → ∃ (A : SL2) (T : E4 ≃ₗᵢ[ℝ] E4), A.1 ∈ unitary M2 ∧
    (∀ x, euc (T x) = A.1 * euc x * (1 : SL2).1ᵀ) ∧ T n = e0

theorem distinct {x : Pair} (h : 0 < length x) : Injective x := by
  have n : x 1 ≠ x 0 := sub_ne_zero.mp (norm_pos_iff.mp h)
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact (n e.symm).elim
  · exact (n e).elim
  · rfl

theorem vector (turn : Turn) {z : E4} (p : 0 < ‖z‖) :
    ∃ (A : SL2) (T : E4 ≃ₗᵢ[ℝ] E4), A.1 ∈ unitary M2 ∧
      (∀ x, euc (T x) = A.1 * euc x * (1 : SL2).1ᵀ) ∧ T z = timePoint ‖z‖ := by
  have e : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
  obtain ⟨A,T,hA,a,t⟩ := turn e
  refine ⟨A,T,hA,a,?_⟩
  have r := congrArg (fun u : E4 => ‖z‖ • u) t
  simp only [map_smul,smul_inv_smul₀ p.ne'] at r
  rw [r]
  ext i
  by_cases h : i = 0 <;> simp [h,timePoint,e0,EuclideanSpace.single_apply]

theorem length_smul {r : ℝ} (p : 0 < r) (x : Pair) :
    length (r • x) = r * length x := by
  simp only [length,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg p.le]

theorem radial (turn : Turn) {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
    (B : Built S G o M) (tr : TranslationClause G) (rot : RotationClauses G o)
    (V : Fin 2 → Label) (scalar : ∀ g j, M.T.rot g (M.read (V j)) = M.read (V j))
    {x : Pair} (p : 0 < length x) :
    G 2 x V = G 2 (axis 0 (length x)) V := by
  obtain ⟨A,T,hA,a,t⟩ := vector turn (z := x 1 - x 0) p
  let y := fun j => x j + -x 0
  have inj : Injective y := fun i j h => distinct p (add_right_cancel h)
  have m : T ∘ y = axis 0 (length x) := by
    funext i
    fin_cases i
    · change T (x 0 + -x 0) = timePoint 0
      rw [add_neg_cancel,map_zero]
      ext j
      simp [timePoint,EuclideanSpace.single_apply]
    · exact t
  rw [← m,← tr 2 (-x 0) x V (distinct p)]
  have h1 : (1 : SL2).1 ∈ unitary M2 := OneMemClass.one_mem _
  have q := rot.covariant 2 A 1 hA h1 y (T ∘ y) inj (fun j => a _) V
  refine q.symm.trans (congr_null (T.injective.comp inj) _ _ ?_)
  intro j
  exact (null_iff B _ _).mpr ((B.rot _ _).symm.trans (scalar _ _))

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.distinct
#print axioms SectorGap.AxisTest.vector
#print axioms SectorGap.AxisTest.length_smul
#print axioms SectorGap.AxisTest.radial

import XuGap.BoostFactorization

/-!
# Position matrix for the product of an adapted boost and a rotation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {u : WeylPair} (r : RestAxes B u)

theorem wickMatrix_trans (S T : Momentum ≃ₗᵢ[ℝ] Momentum) (j k : Fin 4) :
    wickMatrix (T.trans S) j k = ∑ i, wickMatrix S j i * wickMatrix T i k := by
  apply mul_right_cancel₀ (wickHalf_zero k)
  rw [wickMatrix_column,Finset.sum_mul]
  simp only [mul_assoc,wickMatrix_column,wickMatrix_apply,LinearIsometryEquiv.trans_apply]

theorem wickMatrix_fixed (S : Momentum ≃ₗᵢ[ℝ] Momentum)
    (h : ∀ v, S v 0 = v 0) (j k : Fin 4) :
    wickMatrix S j k = (S (euclidAxis k) j:ℂ) := by
  have a : S (euclidAxis 0) = euclidAxis 0 := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨x,rfl⟩ := S.surjective w
    rw [S.inner_map_map,euclidAxis_inner,euclidAxis_inner,h]
  apply mul_right_cancel₀ (wickHalf_zero k)
  rw [wickMatrix_column,wickCoord,mul_comm]
  by_cases e : k = 0
  · subst k
    rw [a,euclidAxis_read]
    by_cases b : j = 0
    · rw [b]
    simp [Ne.symm b]
  by_cases b : j = 0
  · subst j
    rw [h,euclidAxis_read]
    simp [e]
  simp [wickHalf,b,e]

variable (a : Λ) (h : ∀ v, Z.action.onMomenta a v 0 = v 0)

def RestAxes.after (z : ℂ) (j k : Fin 4) : ℂ :=
  ∑ i, r.orbit z j i * Z.action.positionEntry a i k

theorem RestAxes.after_entire (j k : Fin 4) : Differentiable ℂ (fun z => r.after a z j k) := by
  unfold after
  exact Differentiable.sum fun i _ => (r.orbit_entire j i).mul_const _

theorem RestAxes.after_real (s : ℝ) :
    r.after a s = wickMatrix ((Z.action.axesOfTime a h).trans (r.turn s)) := by
  funext j k
  rw [wickMatrix_trans,after,r.orbit_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wickMatrix_fixed (Z.action.axesOfTime a h) h,LorentzAction.positionEntry,Z.action.fixed_position a h]

theorem RestAxes.after_boost (t : ℝ) :
    r.after a (t * Complex.I) = Z.action.positionEntry (r.returnBoost t * a) := by
  funext j k
  rw [after,r.orbit_boost,LorentzAction.positionEntry,Z.action.position_product]
  exact Z.action.position_read _ _ _

#print axioms XuGap.wickMatrix_trans
#print axioms XuGap.wickMatrix_fixed
#print axioms XuGap.RestAxes.after_entire
#print axioms XuGap.RestAxes.after_real
#print axioms XuGap.RestAxes.after_boost

end XuGap

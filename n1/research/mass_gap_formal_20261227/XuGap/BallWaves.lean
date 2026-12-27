import XuGap.BallColumn

/-!
# Inserting an unboosted spatial box under a bounded transfer orbit
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def ballSpace (y : Spatial) : Momentum :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0,y 0,y 1,y 2]

theorem ballSpace_cont : Continuous ballSpace := by
  unfold ballSpace
  apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · change Continuous (fun p : Spatial => p 0)
    fun_prop
  · change Continuous (fun p : Spatial => p 1)
    fun_prop
  · change Continuous (fun p : Spatial => p 2)
    fun_prop

theorem ballSpace_phase (k x : Momentum) (y : Spatial) :
    offsetPhase k x * spatialPhase (boostSpace 1 k) y = offsetPhase k (x+ballSpace y) := by
  have h : ⟪ballSpace y,k⟫_ℝ = ⟪y,boostSpace 1 k⟫_ℝ := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_three]
    simp only [RCLike.inner_apply,conj_trivial]
    change k 0*0 + k 1*y 0 + k 2*y 1 + k 3*y 2 =
      k 1*y 0 + k 2*y 1 + (((k 0+k 3)/1 - 1*(k 0-k 3))/2)*y 2
    ring
  rw [offsetPhase,offsetPhase,spatialPhase,inner_add_left,h,Complex.ofReal_add,
    add_mul,Complex.exp_add]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : Momentum → Y} {e τ R : ℝ} (T : TransferBand e A)

include T in
def TransferBand.spatial : BoostOrbit 1 (fun x y => A (x+ballSpace y)) where
  axes := LinearIsometryEquiv.refl ℝ Momentum
  time _ := rfl
  waves := T.waves
  bound := T.M
  bounded n x y := by
    simp only [show ∀ k, LinearIsometryEquiv.refl ℝ Momentum k = k from fun _ => rfl,ballSpace_phase]
    exact T.bounded n _
  limit x y := by
    simp only [show ∀ k, LinearIsometryEquiv.refl ℝ Momentum k = k from fun _ => rfl,ballSpace_phase]
    exact T.limit _

def spatialRead (b : Fin 3 → ℝ) (A : Momentum → Y) :=
  ∫ y, boxKernel spatialKernel b 0 y • A (ballSpace y)

theorem RegularBand.spatial_int (a : RegularBand A) {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) :
    Integrable (fun y => boxKernel spatialKernel b 0 y • A (ballSpace y)) := by
  obtain ⟨M,h⟩ := a.bdd
  exact spatial_smear_integrable (boxKernel_integrable _ hb 0).1
    (a.cont.comp ballSpace_cont) (M := M) (fun y => h _)

variable [CompleteSpace Y]

include T in
theorem TransferBand.spatial_bound (a : RegularBand A) {g : 𝓢(Momentum, ℂ)}
    (ht : 0 < τ) (hr : 0 < R) (hs : ∀ k, g k ≠ 0 → ‖k‖ ≤ R) :
    ‖shellRead g τ A‖ ≤ shellCost g * ‖spatialRead (boostWidths 1 (R*τ)) A‖ := by
  have base : (fun x => A (x+ballSpace 0)) = A := by
    have e : ballSpace 0 = 0 := by ext i; fin_cases i <;> rfl
    simp [e]
  have h := T.spatial.insert zero_lt_one le_rfl ht hr hs
  rw [base] at h
  rw [h]
  apply shellRead_norm
  intro x
  have hi := a.spatial_int (boost_widths_pos zero_lt_one (mul_pos hr ht))
  simp_rw [← T.cov,← map_smul]
  rw [(T.shift x).integral_comp_comm hi]
  simpa only [one_mul] using (T.shift x).le_of_opNorm_le (T.norm x)
    (spatialRead (boostWidths 1 (R*τ)) A)

#print axioms XuGap.ballSpace_cont
#print axioms XuGap.ballSpace_phase
#print axioms XuGap.RegularBand.spatial_int
#print axioms XuGap.TransferBand.spatial_bound

end XuGap

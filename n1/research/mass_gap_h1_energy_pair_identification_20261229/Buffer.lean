import XuGap.BufferedState
import XuGap.KernelLimit
import XuGap.PairUnit

/-!
The energy-compressed products are controlled with two extra polynomial
weights. The same summable difference bound applies to the two-sided
Euclidean time buffer. All operators below use the original joint spectrum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointSpectrum H}


def heatSymbol (m : ℕ) (p : FourMomentum) : ℂ :=
  ↑((1 + max p.1 0)^m * Real.exp (-max p.1 0))

theorem heat_bounded (m : ℕ) : BoundedSymbol (heatSymbol m) := by
  refine ⟨by unfold heatSymbol; fun_prop, Real.exp 1 * m.factorial, fun p => ?_⟩
  let a := max p.1 0
  have h0 : 0 ≤ a := le_max_right _ _
  have h := Real.pow_div_factorial_le_exp (1+a) (by positivity) m
  rw [div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))] at h
  change ‖(((1+a)^m * Real.exp (-a) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm, ← Real.exp_add, add_neg_cancel_right]

def heat (J : JointSpectrum H) (m : ℕ) := J.read (heatSymbol m)

theorem cancel_damping (J : JointSpectrum H) (m : ℕ) :
    heat J m * J.damp m = J.buffer := by
  rw [heat, JointSpectrum.damp, JointSpectrum.buffer, ← J.mul (heat_bounded m) (dampSymbol_bounded m)]
  congr 1
  funext p
  have h : 0 < 1 + max p.1 0 := by positivity
  rw [heatSymbol,dampSymbol,← Complex.ofReal_mul,mul_comm _ (Real.exp _),mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero m h.ne'),mul_one]
  rfl

theorem reverse_damping (J : JointSpectrum H) (m : ℕ) :
    J.damp m * heat J m = J.buffer :=
  (J.borel_commute (dampSymbol_bounded m) (heat_bounded m)).eq.trans (cancel_damping J m)

/-- The inverse exponential never acts on an uncut vector. -/
theorem undo_damped (J : JointSpectrum H) (m : ℕ) (c : ℝ) (v : H) :
    heat J m (J.read (undoBuffer c) (J.damp m v)) = J.cut c v := by
  change (heat J m * (J.read (undoBuffer c) * J.damp m)) v = _
  have e : J.read (undoBuffer c) * J.damp m = J.damp m * J.read (undoBuffer c) :=
    (J.borel_commute (undoBuffer_bounded c) (dampSymbol_bounded m)).eq
  rw [e,← mul_assoc,cancel_damping,J.buffer_undo]

theorem damp_hermitian (J : JointSpectrum H) (m : ℕ) (x y : H) :
    ⟪J.damp m x,y⟫_ℂ = ⟪x,J.damp m y⟫_ℂ := by
  have e : (fun p => star (dampSymbol m p)) = dampSymbol m := by
    funext p
    simp [dampSymbol]
  exact (J.starLaw (dampSymbol_bounded m) x y).trans (by rw [e]; rfl)

theorem buffer_hermitian (J : JointSpectrum H) (x y : H) :
    ⟪J.buffer x,y⟫_ℂ = ⟪x,J.buffer y⟫_ℂ := by
  have e : (fun p => star (bufferSymbol p)) = bufferSymbol := by
    funext p
    exact Complex.conj_ofReal _
  exact (J.starLaw bufferSymbol_bounded x y).trans (by rw [e]; rfl)

def finiteHeat (J : JointSpectrum H) (D : ℝ → H →L[ℂ] H) (n : ℕ) :=
  J.buffer * D (1+(n:ℝ)) * J.buffer

theorem finite_heat_eq (J : JointSpectrum H) (D : ℝ → H →L[ℂ] H) (m n : ℕ) :
    finiteHeat J D n = heat J m * J.dampedCut m D n * heat J m := by
  rw [JointSpectrum.dampedCut,J.lower_eq,← mul_assoc,← mul_assoc,
    cancel_damping,mul_assoc _ (J.damp m),reverse_damping]
  rfl

def heatDifference (J : JointSpectrum H) (D : ℝ → H →L[ℂ] H) (n : ℕ) :=
  finiteHeat J D (n+1) - finiteHeat J D n

def majorant (J : JointSpectrum H) (m : ℕ) (K : ℝ) (n : ℕ) :=
  ‖heat J (m+2)‖ * dampBill K m n * ‖heat J (m+2)‖

theorem majorant_sum (J : JointSpectrum H) (m : ℕ) (K : ℝ) :
    Summable (majorant J m K) :=
  ((dampBill_sum K m).mul_left _).mul_right _

theorem heat_step {D : ℝ → H →L[ℂ] H} {m : ℕ} {K : ℝ}
    (a : CoherentSlice J physicalUnit D) (g : SliceGrowth D m K) (n : ℕ) :
    ‖heatDifference J D n‖ ≤ majorant J m K n := by
  have t := g.step_cost a n
  rw [dist_comm, dist_eq_norm] at t
  rw [heatDifference,finite_heat_eq J D (m+2),finite_heat_eq J D (m+2) n,
    ← sub_mul,← mul_sub]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left t (norm_nonneg _))

def heatLimit (J : JointSpectrum H) (D : ℝ → H →L[ℂ] H) :=
  finiteHeat J D 0 + ∑' n : ℕ, heatDifference J D n

variable [CompleteSpace H]

theorem heat_limit {D : ℝ → H →L[ℂ] H} {m : ℕ} {K : ℝ}
    (a : CoherentSlice J physicalUnit D) (g : SliceGrowth D m K) :
    Tendsto (finiteHeat J D) atTop (𝓝 (heatLimit J D)) := by
  have t := Summable.of_norm_bounded _ (majorant_sum J m K) (heat_step a g)
  refine (t.hasSum.tendsto_sum_nat.const_add (finiteHeat J D 0)).congr' ?_
  filter_upwards with n
  simp only [heatDifference,Finset.sum_range_sub]
  abel

/-- Convergence in operator norm at every fixed corner is enough. -/
theorem uniform_heat {A : ℕ → ℝ → H →L[ℂ] H} {D : ℝ → H →L[ℂ] H} {m : ℕ} {K : ℝ}
    (a : ∀ j, CoherentSlice J physicalUnit (A j)) (g : ∀ j, SliceGrowth (A j) m K)
    (t : ∀ c, Tendsto (fun j => A j c) atTop (𝓝 (D c))) :
    Tendsto (fun j => heatLimit J (A j)) atTop (𝓝 (heatLimit J D)) := by
  have h (n : ℕ) : Tendsto (fun j => finiteHeat J (A j) n) atTop (𝓝 (finiteHeat J D n)) :=
    ((t _).const_mul J.buffer).mul_const J.buffer
  exact (h 0).add (tendsto_tsum_of_dominated_convergence
    (f := fun j n => heatDifference J (A j) n) (g := heatDifference J D)
    (majorant_sum J m K) (fun n => (h (n+1)).sub (h n))
    (Eventually.of_forall fun j => heat_step (a j) (g j)))

#print axioms XuGap.EnergyPair.heatSymbol
#print axioms XuGap.EnergyPair.heat_bounded
#print axioms XuGap.EnergyPair.heat
#print axioms XuGap.EnergyPair.cancel_damping
#print axioms XuGap.EnergyPair.reverse_damping
#print axioms XuGap.EnergyPair.undo_damped
#print axioms XuGap.EnergyPair.damp_hermitian
#print axioms XuGap.EnergyPair.buffer_hermitian
#print axioms XuGap.EnergyPair.finiteHeat
#print axioms XuGap.EnergyPair.finite_heat_eq
#print axioms XuGap.EnergyPair.heatDifference
#print axioms XuGap.EnergyPair.majorant
#print axioms XuGap.EnergyPair.majorant_sum
#print axioms XuGap.EnergyPair.heat_step
#print axioms XuGap.EnergyPair.heatLimit
#print axioms XuGap.EnergyPair.heat_limit
#print axioms XuGap.EnergyPair.uniform_heat

end XuGap.EnergyPair

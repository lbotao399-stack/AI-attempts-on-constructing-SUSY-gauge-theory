import XuGap.ChargeBounds
import XuGap.RegularCuts

/-!
# The regularizing cuts from the superalgebra

The spectral tail at 4(1+j) absorbs the triangle inequalities. The
constant four has no dependence on the measurement or on the fields.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {P : ℝ → H →L[ℂ] H}
  (S : Superalgebra D)

def Superalgebra.shiftEnergy : Module.End ℂ D := 1 + S.P 0

theorem Superalgebra.up (x : D) : ‖x‖ ≤ ‖S.shiftEnergy x‖ := by
  have h : (⟪x,S.shiftEnergy x⟫_ℂ).re ≤ ‖x‖ * ‖S.shiftEnergy x‖ :=
    re_inner_le_norm (𝕜 := ℂ) _ _
  have he : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  refine le_trans ?_ h
  rw [Superalgebra.shiftEnergy,LinearMap.add_apply,Module.End.one_apply,
    inner_add_right,Complex.add_re,he,← sq]
  exact le_add_of_nonneg_right (S.positive _)

theorem Superalgebra.shift_energy_norm (x : D) : ‖S.P 0 x‖ ≤ 2 * ‖S.shiftEnergy x‖ := by
  have he : S.P 0 x = S.shiftEnergy x - x := (add_sub_cancel_left _ _).symm
  conv_lhs => rw [he]
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (S.up x))

theorem Superalgebra.charge_order (i : Fin 2) (x : D) :
    ‖S.Q i x‖ ≤ 4 * ‖S.shiftEnergy x‖ ∧ ‖S.bar i x‖ ≤ 4 * ‖S.shiftEnergy x‖ := by
  have he := (Complex.re_le_norm ⟪x,S.P 0 x⟫_ℂ).trans (norm_inner_le_norm x _)
  have hi := he.trans (mul_le_mul (S.up x) (S.shift_energy_norm x) (norm_nonneg _) (norm_nonneg _))
  have hs := S.component x i
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    nlinarith [sq_nonneg ‖S.Q i x‖,sq_nonneg ‖S.bar i x‖]

def regularLevel (j : ℕ) : ℝ := 4 * (1+(j:ℝ))

theorem regularLevel_nonneg (j : ℕ) : 0 ≤ regularLevel j := by unfold regularLevel; positivity

variable (r : EnergyCut (S.P 0) P)

theorem Superalgebra.cut_tail (j : ℕ) (x : D) :
    (1+(j:ℝ)) * ‖x - r.core (regularLevel_nonneg j) x‖ ≤ ‖S.shiftEnergy x‖ := by
  have h := (r.high _ (regularLevel_nonneg j) x).trans (norm_sub_le _ _)
  have e := (P _).le_of_opNorm_le (r.contract _ (regularLevel_nonneg j)) (S.P 0 x : H)
  rw [one_mul,Submodule.norm_coe] at e
  rw [Submodule.norm_coe,regularLevel] at h
  change (1+(j:ℝ)) * ‖(x : H) - P (regularLevel j) x‖ ≤ _
  unfold regularLevel at *
  linarith [S.shift_energy_norm x]

def Superalgebra.cuts : RegularCuts S.shiftEnergy where
  increasing := S.up
  takeBand j := r.core (regularLevel_nonneg j)
  contract j := r.core_contract (regularLevel_nonneg j)
  hermitian j := r.hermitian _ (regularLevel_nonneg j)
  commute j x := by
    rw [Superalgebra.shiftEnergy,LinearMap.add_apply,LinearMap.add_apply,
      Module.End.one_apply,Module.End.one_apply,Submodule.coe_add,map_add]
    exact congrArg (_ + ·) (Subtype.ext (r.reduce _ (regularLevel_nonneg j) x).symm)
  low j := by
    have hj := regularLevel_nonneg j
    refine ⟨1+regularLevel j,by positivity,fun x => ?_⟩
    have he := r.low _ hj _ (r.core_fixed hj x)
    have hb := r.core_contract hj x
    rw [Superalgebra.shiftEnergy,LinearMap.add_apply,Module.End.one_apply,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add hb (he.trans (mul_le_mul_of_nonneg_left hb hj)))
  tail := S.cut_tail r

#print axioms XuGap.Superalgebra.up
#print axioms XuGap.Superalgebra.shift_energy_norm
#print axioms XuGap.Superalgebra.charge_order
#print axioms XuGap.regularLevel_nonneg
#print axioms XuGap.Superalgebra.cut_tail

end XuGap

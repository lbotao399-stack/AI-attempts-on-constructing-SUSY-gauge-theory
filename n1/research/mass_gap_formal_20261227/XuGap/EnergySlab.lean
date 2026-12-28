import XuGap.RealCutoff
import XuGap.AxisMotion

/-!
# Intermediate energies in an arbitrary half-open interval

Extend the Hamiltonian from the left interval to the whole Hilbert
space with a lower bound at its left endpoint. The extended operator
is used only in the estimate across a positive energy difference.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

variable {a b : ℝ}

def JointSpectrum.slab (a b : ℝ) := S.cut b - S.cut a

theorem JointSpectrum.slab_norm (a b : ℝ) : ‖S.slab a b‖ ≤ 1 := by
  unfold slab cut
  rw [← S.sub (energySymbol_bounded b) (energySymbol_bounded a)]
  apply S.cost ((energySymbol_bounded b).diff (energySymbol_bounded a))
  intro p
  unfold energySymbol
  split <;> split <;> simp

theorem JointSpectrum.slab_self (a b : ℝ) (u v : H) :
    ⟪S.slab a b u,v⟫_ℂ = ⟪u,S.slab a b v⟫_ℂ := by
  simp only [slab,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
    (S.cut_band _).hermitian]

theorem JointSpectrum.slab_cut (hab : a ≤ b) :
    S.slab a b * S.cut b = S.slab a b := by
  rw [slab,sub_mul,S.nested le_rfl,S.nested hab]

theorem JointSpectrum.slab_idem (hab : a ≤ b) :
    S.slab a b * S.slab a b = S.slab a b := by
  unfold slab
  rw [sub_mul,mul_sub,mul_sub,S.nested le_rfl,S.larger _ _ hab,S.nested hab,
    S.nested le_rfl,sub_self,sub_zero]

def slabMoment (a b : ℝ) (p : FourMomentum) : ℂ := ↑(max a (firstMoment b p))

theorem slabMoment_bounded (a b : ℝ) : BoundedSymbol (slabMoment a b) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (measurable_const.max (firstMoment_measurable b)),max a (max b 0),?_⟩
  intro p
  rw [slabMoment,Complex.norm_real,Real.norm_of_nonneg
    ((firstMoment_nonneg b p).trans (le_max_right _ _))]
  exact max_le_max le_rfl (firstMoment_le _ _)

theorem JointSpectrum.slab_lower (ha : 0 < a) (b : ℝ) (v : H) :
    a * ‖v‖ ≤ ‖S.read (slabMoment a b) v‖ := by
  let f : FourMomentum → ℂ := fun p => (a : ℂ) / slabMoment a b p
  have hc (p : FourMomentum) : a ≤ ‖slabMoment a b p‖ := by
    rw [slabMoment,Complex.norm_real,Real.norm_of_nonneg (ha.le.trans (le_max_left _ _))]
    exact le_max_left _ _
  have hb (p : FourMomentum) : ‖f p‖ ≤ 1 := by
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact div_le_one_of_le₀ (hc p) (ha.le.trans (hc p))
  have hf : BoundedSymbol f :=
    ⟨measurable_const.div (slabMoment_bounded a b).1,1,hb⟩
  have he : S.read f * S.read (slabMoment a b) = (a : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← S.mul hf (slabMoment_bounded a b),← S.constant]
    congr 1
    funext p
    exact div_mul_cancel₀ _ (norm_pos_iff.mp (ha.trans_le (hc p)))
  have ht := (S.read f).le_of_opNorm_le (S.cost hf _ hb) (S.read (slabMoment a b) v)
  rwa [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,
    one_mul] at ht

theorem JointSpectrum.slab_generator (hab : a ≤ b) :
    S.read (slabMoment a b) * S.slab a b = S.slab a b * S.HP b := by
  have h := (energySymbol_bounded b).diff (energySymbol_bounded a)
  unfold slab cut HP
  rw [← S.sub (energySymbol_bounded b) (energySymbol_bounded a),
    ← S.mul (slabMoment_bounded a b) h,← S.mul h (firstMoment_bounded b)]
  congr 1
  funext p
  by_cases hx : p.1 ≤ a
  · simp [energySymbol,hx,hx.trans hab]
  by_cases hy : p.1 ≤ b
  · have ht : a ≤ firstMoment b p := by
      rw [firstMoment,if_pos hy]
      exact (le_of_not_ge hx).trans (le_max_left _ _)
    simp [slabMoment,max_eq_right ht,energySymbol,hx,hy]
  · simp [energySymbol,hx,hy]

#print axioms XuGap.JointSpectrum.slab_norm
#print axioms XuGap.JointSpectrum.slab_self
#print axioms XuGap.JointSpectrum.slab_cut
#print axioms XuGap.JointSpectrum.slab_idem
#print axioms XuGap.slabMoment_bounded
#print axioms XuGap.JointSpectrum.slab_lower
#print axioms XuGap.JointSpectrum.slab_generator

end XuGap

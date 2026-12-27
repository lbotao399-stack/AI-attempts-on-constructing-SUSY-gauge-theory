import XuGap.GraphScale

/-!
# Coercivity in the energy norm and the precise derivative loss
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D}

def corePencil (S : Module.End ℂ D) (t : ℝ) : Module.End ℂ D :=
  (t : ℂ) • (1 : Module.End ℂ D) + S

theorem EnergyRegular.commutator (a : PowerCore N) (b : EnergyRegular N S) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D,
      ‖(N^m) (S x) - S ((N^m) x)‖ ≤ C * ‖(N^m) x‖ := by
  induction m with
  | zero => exact ⟨0,le_rfl,fun x => by simp⟩
  | succ m ih =>
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨K,hk,k⟩ := b.later.control a m
    refine ⟨C+K,add_nonneg hc hk,fun x => ?_⟩
    have e : (N^(m+1)) (S x) - S ((N^(m+1)) x) =
        ((N^m) (S (N x)) - S ((N^m) (N x))) + (N^m) (gradedAction N false S x) := by
      simp only [pow_succ,gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,map_sub]
      abel
    rw [e,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (k x))
    rw [pow_succ]
    exact h (N x)

theorem CoreSkew.pencil (s : CoreSkew S) (x : D) (t : ℝ) :
    (⟪corePencil S t x,x⟫_ℂ).re = t * ‖x‖^2 := by
  have h := congrArg Complex.re (s x x)
  rw [← inner_conj_symm (𝕜 := ℂ) x (S x),Complex.neg_re,Complex.conj_re] at h
  have e : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [corePencil,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,e]
  linarith

theorem CoreSkew.lower (s : CoreSkew S) (t : ℝ) (x : D) :
    t * ‖x‖ ≤ ‖corePencil S t x‖ := by
  by_cases h : x = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [mul_assoc,← sq,← s.pencil]
  exact re_inner_le_norm (𝕜 := ℂ) (corePencil S t x) x

theorem EnergyRegular.coercive (a : PowerCore N) (b : EnergyRegular N S)
    (s : CoreSkew S) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ x : D,
      ‖(N^m) x‖^2 ≤ (⟪(N^m) (corePencil S t x),(N^m) x⟫_ℂ).re := by
  obtain ⟨C,_,hc⟩ := b.commutator a m
  filter_upwards [eventually_ge_atTop (C+1)] with t ht
  intro x
  have e : (N^m) (corePencil S t x) =
      corePencil S t ((N^m) x) - (S ((N^m) x) - (N^m) (S x)) := by
    simp only [corePencil,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,
      map_smul]
    abel
  have g : (⟪S ((N^m) x) - (N^m) (S x),(N^m) x⟫_ℂ).re ≤ C * ‖(N^m) x‖^2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_sub_rev,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)
  rw [e,inner_sub_left,Complex.sub_re,s.pencil]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖(N^m) x‖)]

theorem EnergyRegular.pencil (a : PowerCore N) (b : EnergyRegular N S)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖(N^m) (corePencil S t x)‖ ≤ C * ‖(N^(m+1)) x‖ := by
  obtain ⟨K,hk,h⟩ := b.control a m
  refine ⟨t+K,by positivity,fun x => ?_⟩
  rw [corePencil,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_add,map_smul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h x))
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (a.step m x) ht.le

#print axioms XuGap.EnergyRegular.commutator
#print axioms XuGap.CoreSkew.pencil
#print axioms XuGap.CoreSkew.lower
#print axioms XuGap.EnergyRegular.coercive
#print axioms XuGap.EnergyRegular.pencil

end XuGap

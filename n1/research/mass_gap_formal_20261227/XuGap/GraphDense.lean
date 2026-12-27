import XuGap.GraphPower

/-!
# Dense range of the twisted resolvent pencil in each graph norm
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D}

theorem PowerCore.weak_zero (a : PowerCore N) {m : ℕ} {C : ℝ} {y : H}
    (h : ∀ x : D, ‖(N^(m+1)) x‖ ≤ C * ‖((N^(m+2)) x : H) - y‖) : y = 0 := by
  have hzero (z : D) : ⟪y,(z : H)⟫_ℂ = 0 := by
    have e : ‖⟪y,(z : H)⟫_ℂ‖ ≤ C * ‖y-y‖ * ‖N z‖ := by
      refine (a.range (m+2)).induction_on (p := fun v =>
        ‖⟪v,(z : H)⟫_ℂ‖ ≤ C * ‖v-y‖ * ‖N z‖) y (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro x
      change ‖⟪(N^(m+2)) x,z⟫_ℂ‖ ≤ _
      conv_lhs => rw [pow_succ' N (m+1),Module.End.mul_apply,a.symmetric]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))
    simpa using e
  have e : ⟪y,y⟫_ℂ = 0 :=
    (a.range 0).induction_on (p := fun v => ⟪y,v⟫_ℂ = 0) y
      (isClosed_eq (by fun_prop) continuous_const) hzero
  exact inner_self_eq_zero.mp e

theorem PowerCore.loss (a : PowerCore N) {m : ℕ} {t C : ℝ}
    (hc : 0 ≤ C)
    (k : ∀ x : D, ‖(N^m) (corePencil S t x)‖ ≤ C * ‖(N^(m+1)) x‖)
    (g : ∀ x : D, ‖(N^(m+1)) x‖^2 ≤
      (⟪(N^(m+1)) (corePencil S t x),(N^(m+1)) x⟫_ℂ).re)
    {y : H} (hy : ∀ x : D, ⟪((N^m) (corePencil S t x) : H),y⟫_ℂ = 0)
    (x : D) : ‖(N^(m+1)) x‖ ≤ C * ‖((N^(m+2)) x : H) - y‖ := by
  by_cases z : (N^(m+1)) x = 0
  · rw [z,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr z)
  rw [← sq]
  have e : ⟪(N^(m+1)) (corePencil S t x),(N^(m+1)) x⟫_ℂ =
      ⟪((N^m) (corePencil S t x) : H),((N^(m+2)) x : H) - y⟫_ℂ := by
    rw [inner_sub_right,hy,sub_zero]
    change _ = ⟪(N^m) (corePencil S t x),(N^(m+2)) x⟫_ℂ
    rw [pow_succ' N (m+1),Module.End.mul_apply,← a.symmetric,pow_succ' N m]
    rfl
  refine (g x).trans ?_
  rw [e]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [← mul_assoc,mul_comm ‖(N^(m+1)) x‖ C,Submodule.norm_coe]
  exact mul_le_mul_of_nonneg_right (k x) (norm_nonneg _)

variable [CompleteSpace H]

theorem EnergyRegular.dense (a : PowerCore N) (b : EnergyRegular N S)
    (s : CoreSkew S) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, DenseRange fun x : D => ((N^m) (corePencil S t x) : H) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),b.coercive a s (m+1)] with t ht hg
  obtain ⟨C,hc,k⟩ := b.pencil a m ht
  let V := LinearMap.range (D.subtype.comp ((N^m) * corePencil S t))
  change Dense (V : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro y hy
  exact a.weak_zero (m := m) (C := C) <| a.loss hc k hg fun x =>
    (Submodule.mem_orthogonal _ _).mp hy _ (V.le_topologicalClosure ⟨x,rfl⟩)

#print axioms XuGap.PowerCore.weak_zero
#print axioms XuGap.PowerCore.loss
#print axioms XuGap.EnergyRegular.dense

end XuGap

import CommonRing.RayBound
import CommonRing.PeriodicRows
import CommonRing.VacuumLower

/-! For each orientation, compare only the sum of the marked ratios, and only from above along cofinal periods and cutoffs. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}

theorem weighted_ray_bound (P : SeparatedVariation S ξ) (m : E →ₗ[ℂ] ℂ)
    (ward : ∀ y, m (S.variation y) = 0) {b W : ℝ} (hb : 0 < b) (hw : 0 ≤ W)
    (low : ∀ g, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in atTop, b ≤ W * (ξ + m (S.act g (P.D t))).re + ε) :
    0 < W ∧ b / W ≤ ξ.re ∧ 0 < ξ.re := by
  have hp : 0 < W := by
    by_contra! h
    obtain ⟨t,ht⟩ := (low 1 (b/2) (half_pos hb)).exists
    rw [le_antisymm h hw,zero_mul,zero_add] at ht
    exact not_le.mpr (half_lt_self hb) ht
  have h : b / W ≤ ξ.re := by
    apply ray_bound P m ward
    intro g ε he
    filter_upwards [low g (W*ε) (mul_pos hp he)] with t ht
    rw [div_le_iff₀ hp,mul_comm _ W,mul_add]
    exact ht
  exact ⟨hp,h,(div_pos hb hp).trans_le h⟩

variable {D N I : Type*} [Fintype I] {l : Filter D} [NeBot l] {k : D → Filter N}
    (hk : ∀ p, NeBot (k p))
    (Z u : D → N → ℝ) (num : I → D → N → ℝ)
    {C b W : ℝ} (hC : 0 < C) (hb : 0 < b) (hw : 0 ≤ W)
    (P : SeparatedVariation S ξ) (F : E →ₗ[ℂ] ℂ)
    (rows : PeriodicRows l k (fun p n => Real.exp (-(u p n))*Z p n) F
      (LinearMap.range S.variation))
    (c : D → ℝ)
    (bounds : ∀ᶠ p in l, 0 < c p ∧ ∀ᶠ n in k p,
      c p ≤ Real.exp (-(u p n))*Z p n ∧ Real.exp (-(u p n))*Z p n ≤ C ∧
      b ≤ ∑ i, Real.exp (-(u p n))*num i p n)
    (compare : ∀ g, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ᶠ p in l, ∃ᶠ n in k p,
      (∑ i, num i p n / Z p n) ≤ W * (ξ + F (S.act g (P.D t))).re + ε)

include hk rows bounds compare hC hb hw in
theorem periodic_floor : 0 < W ∧ b / (C*W) ≤ ξ.re ∧ 0 < ξ.re := by
  have floor : ∀ᶠ p in l, 0 < c p ∧ ∀ᶠ n in k p, c p ≤ Real.exp (-(u p n))*Z p n := by
    filter_upwards [bounds] with p hp
    exact ⟨hp.1,hp.2.mono fun _ hn => hn.1⟩
  obtain ⟨m,hm⟩ := PeriodicRows.descend hk c floor rows
  have ward (y) : F (S.variation y) = 0 := by
    rw [← hm,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr
      (show S.variation y ∈ LinearMap.range S.variation from ⟨y,rfl⟩),map_zero]
  rw [show b / (C*W) = b / C / W by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  refine weighted_ray_bound P F ward (div_pos hb hC) hw ?_
  intro g ε he
  filter_upwards [compare g ε he] with t ht
  obtain ⟨p,hp,hp'⟩ := (ht.and_eventually bounds).exists
  obtain ⟨n,hn,hn'⟩ := (hp.and_eventually hp'.2).exists
  exact (compensated_sum_bound (Z p n) (u p n) (fun i => num i p n) C b hb
    (hp'.1.trans_le hn'.1) hn'.2.1 hn'.2.2).trans hn

#print axioms XuGap.NativeSchwartz.weighted_ray_bound
#print axioms XuGap.NativeSchwartz.periodic_floor
end XuGap.NativeSchwartz

import CommonRing.ProjectedWard
import CommonRing.OrdinaryLimit
/-! A finite set of orientations can be fixed before choosing the scalar
test, radius or word. Exclude any prescribed Haar-null set. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2100000
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable (S : NeutralShell E Y)

structure FixedTurns where
  n : ℕ
  g : Fin n → S.G
  identify : ∀ (m : E →ₗ[ℂ] ℂ) (x : E) (z : ℂ), (∀ k, m (S.act (g k) x) = z) →
    m (S.project x) = z

theorem fixed_turns (good : Set S.G) (full : ∀ᵐ g ∂S.μ, g ∈ good) :
    ∃ T : FixedTurns S, (∀ k, T.g k ∈ good) ∧
      T.n ≤ Module.finrank ℂ (ℂ × Module.End ℂ E) := by
  let L (g : good) : ℂ × Module.End ℂ E := (1,S.act g.val)
  obtain ⟨B,hB,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range L)
  choose G hG using hB
  refine ⟨⟨_,fun k => (G k).val,?_⟩,fun k => (G k).property,Submodule.finrank_le _⟩
  intro m x z h
  let ev : (ℂ × Module.End ℂ E) →ₗ[ℂ] ℂ := {
    toFun y := m (y.2 x) - y.1 * z
    map_add' a b := by simp only [Prod.snd_add,Prod.fst_add,LinearMap.add_apply,map_add,add_mul]; ring
    map_smul' c a := by
      change m (c • a.2 x) - (c * a.1) * z = c * (m (a.2 x) - a.1 * z)
      rw [map_smul,smul_eq_mul,mul_assoc,mul_sub] }
  have hsub : Submodule.span ℂ (range L) ≤ LinearMap.ker ev := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← hG i]
    apply LinearMap.mem_ker.mpr
    change m (S.act (G i).val x) - 1 * z = 0
    rw [h,one_mul,sub_self]
  have hall : ∀ᵐ g ∂S.μ, m (S.act g x) = z := by
    filter_upwards [full] with g hg
    have e : ev (L ⟨g,hg⟩) = 0 := LinearMap.mem_ker.mp
      (hsub (Submodule.subset_span ⟨_,rfl⟩))
    change m (S.act g x) - 1 * z = 0 at e
    rwa [one_mul,sub_eq_zero] at e
  letI := FiniteDimensional.complete ℂ E
  change m.toContinuousLinearMap (∫ g, S.act g x ∂S.μ) = z
  rw [← m.toContinuousLinearMap.integral_comp_comm (S.hint x)]
  exact (integral_congr_ae hall).trans (by simp)

variable {S} {ξ : ℂ}

theorem FixedTurns.force (T : FixedTurns S) (P : SeparatedVariation S ξ)
    (m : E →ₗ[ℂ] ℂ) (ward : ∀ y, m (S.variation y) = 0)
    (z : ℂ) (h : ∀ k, Tendsto (fun t => z - m (S.act (T.g k) (P.D t))) atTop (𝓝 0)) :
    z = 0 := by
  obtain ⟨c⟩ := FinitePart.exists_extension
  obtain ⟨x,hx⟩ := common_finite_part c P.D
  have hv : m (S.project x) = 0 :=
    (hx (m.comp S.project)).symm.trans (c.limit (projected_ward P m ward))
  refine Eq.trans (T.identify m x z (fun k => ?_)).symm hv
  apply (hx (m.comp (S.act (T.g k)))).symm.trans
  apply c.limit
  simpa only [LinearMap.comp_apply,sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds (x := z)).sub (h k)

#print axioms XuGap.NativeSchwartz.FixedTurns
#print axioms XuGap.NativeSchwartz.fixed_turns
#print axioms XuGap.NativeSchwartz.FixedTurns.force
end XuGap.NativeSchwartz

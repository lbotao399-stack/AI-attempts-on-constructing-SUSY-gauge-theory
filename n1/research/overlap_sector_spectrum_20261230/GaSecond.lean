import GaLaws
import GaValues

/-!
# The odd value supplies a second invariant vector orthogonal to the vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

theorem detect (s : Seed T) {z : T.H →L[ℂ] T.H} (k : Corner T z) :
    z ≠ 0 ↔ z (T.Ω : T.H) ≠ 0 := by
  constructor
  · intro h m
    obtain ⟨B,⟨l,n,_⟩,_⟩ := isometry s z k
    have u : Single T 0 := by intro V f g a e v p w q; simp
    have e : B = 0 := separating s B 0 l.1 u ((l.2 _ s.vacuum_trans).trans m)
    exact h (norm_eq_zero.mp (n.symm.trans (e ▸ norm_zero)))
  · intro h e
    exact h (by rw [e,ContinuousLinearMap.zero_apply])

theorem second : SecondClaim := by
  intro T M γ s g h a l G m E p z q
  have k := SectorValue.corner_value s g p q T.φ
  have u := detect s k
  refine ⟨u,fun t => ?_⟩
  have d : G (z T.φ T.Ω) = -z T.φ T.Ω := by
    rw [← conjugate T G,vacuum_fixed m,covariance s h _ m _ p _ q _ a,l,map_neg,
      ContinuousLinearMap.neg_apply]
  have y : ⟪(T.Ω : T.H),z T.φ T.Ω⟫_ℂ = 0 := by
    have r := G.inner_map_map (T.Ω : T.H) (z T.φ T.Ω)
    rw [vacuum_fixed m,d,inner_neg_right] at r
    exact (mul_eq_zero.mp ((two_mul _).trans (neg_eq_iff_add_eq_zero.mp r))).resolve_left (by norm_num)
  have i : z T.φ T.Ω ∉ Submodule.span ℂ {(T.Ω : T.H)} := by
    intro e
    obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp e
    apply u.mp t
    have e0 : ⟪c • (T.Ω : T.H),z T.φ T.Ω⟫_ℂ = 0 := by
      rw [inner_smul_left,y,mul_zero]
    rw [r] at e0
    exact inner_self_eq_zero.mp e0
  exact ⟨k.1 _,d,y,i,fun r => i (r _ (k.1 _))⟩

#print axioms SectorSymmetry.detect
#print axioms SectorSymmetry.second
end SectorSymmetry

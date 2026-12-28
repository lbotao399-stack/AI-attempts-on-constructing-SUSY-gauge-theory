import XuGap.FiniteProbes

/-!
# Pass from shrinking probes to the common local coefficient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {I E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {l : Filter α} (P : Separated I E)

structure MovingProbes (P : Separated I E) (l : Filter α) where
  read : α → I → E →ₗ[ℂ] ℂ
  regular : ∀ i x, Tendsto (fun r => read r i x) l (𝓝 (P.eval i x))

variable {P} (M : MovingProbes P l)

def MovingProbes.rows (s : Finset I) (r : α) : E →L[ℂ] s → ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i : s => M.read r i)

theorem MovingProbes.stable :
    ∃ (s : Finset I) (C : ℝ), 0 < C ∧
      ∀ᶠ r in l, ∀ x, ‖x‖ ≤ C * ‖M.rows s r x‖ := by
  obtain ⟨s,inj⟩ := P.finite_probes
  let A : E →L[ℂ] s → ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun i : s => P.eval i)
  refine ⟨s,moving_reading_bound (A := A) inj (tendsto_finite_reading ?_)⟩
  intro x
  exact tendsto_pi_nhds.mpr fun i => M.regular i x

theorem MovingProbes.zero {x : α → E}
    (h : ∀ i, Tendsto (fun r => M.read r i (x r)) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  obtain ⟨s,C,_,hs⟩ := M.stable
  have hr : Tendsto (fun r => M.rows s r (x r)) l (𝓝 0) :=
    tendsto_pi_nhds.mpr (fun i => h i)
  refine squeeze_zero_norm' (hs.mono fun r a => a (x r)) ?_
  simpa only [norm_zero,mul_zero] using hr.norm.const_mul C

theorem MovingProbes.recover {x : α → E} {v : E}
    (h : ∀ i, Tendsto (fun r => M.read r i (x r)) l (𝓝 (P.eval i v))) :
    Tendsto x l (𝓝 v) := by
  have z : Tendsto (fun r => x r - v) l (𝓝 0) := by
    apply M.zero
    intro i
    simpa only [map_sub,sub_self] using (h i).sub (M.regular i v)
  simpa only [sub_add_cancel,zero_add] using z.add_const v

theorem MovingProbes.expansion {x : α → E} {v : E} {a : I → α → ℂ}
    (h : ∀ i, Tendsto (a i) l (𝓝 (P.eval i v)))
    (rem : ∀ i, Tendsto (fun r => a i r - M.read r i (x r)) l (𝓝 0)) :
    Tendsto x l (𝓝 v) := by
  apply M.recover
  intro i
  simpa only [sub_sub_cancel,sub_zero] using (h i).sub (rem i)

theorem MovingProbes.unique {x y : α → E} {a : I → α → ℂ}
    (hx : ∀ i, Tendsto (fun r => a i r - M.read r i (x r)) l (𝓝 0))
    (hy : ∀ i, Tendsto (fun r => a i r - M.read r i (y r)) l (𝓝 0)) :
    Tendsto (fun r => x r - y r) l (𝓝 0) := by
  apply M.zero
  intro i
  simpa only [map_sub,sub_sub_sub_cancel_left,sub_zero] using (hy i).sub (hx i)

#print axioms XuGap.MovingProbes.stable
#print axioms XuGap.MovingProbes.zero
#print axioms XuGap.MovingProbes.recover
#print axioms XuGap.MovingProbes.expansion
#print axioms XuGap.MovingProbes.unique

end XuGap

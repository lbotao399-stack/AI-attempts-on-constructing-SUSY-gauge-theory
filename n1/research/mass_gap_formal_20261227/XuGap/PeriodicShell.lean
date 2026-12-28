import XuGap.MovingProbes

/-!
# The same shrinking shell transfers the variation to periodic boundary conditions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {I E α Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {l : Filter α} {P : Separated I E}
    {M : MovingProbes P l} {v : E} {m : E →ₗ[ℂ] ℂ}

theorem moving_functional {B : α → E →ₗ[ℂ] ℂ} {x : α → E}
    (hb : ∀ w, Tendsto (fun r => B r w) l (𝓝 (m w)))
    (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun r => B r (x r)) l (𝓝 (m v)) := by
  let A := fun r => LinearMap.toContinuousLinearMap (B r)
  let N := LinearMap.toContinuousLinearMap m
  have ha : Tendsto A l (𝓝 N) := tendsto_finite_reading hb
  have hc : Continuous (fun p : (E →L[ℂ] ℂ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (N,v)).comp (ha.prodMk_nhds hx)

/-- g and the separated spectator are fixed on the periodic torus.
The two remainders must use identical d. All fields are centered
at the four-space functional. No invariance of the periodic
functional under rotations or supersymmetry enters this input. -/
structure SharedShell (M : MovingProbes P l) (v : E)
    (m : E →ₗ[ℂ] ℂ) where
  d : α → E
  a : I → α → ℂ
  p : α → ℂ
  test : α → E →ₗ[ℂ] ℂ
  regular : ∀ w, Tendsto (fun r => test r w) l (𝓝 (m w))
  ward : ∀ i, Tendsto (a i) l (𝓝 (P.eval i v))
  four : ∀ i, Tendsto (fun r => a i r - M.read r i (d r)) l (𝓝 0)
  periodic : Tendsto (fun r => p r - test r (d r)) l (𝓝 0)

variable (S : SharedShell M v m)

theorem SharedShell.coefficient : Tendsto S.d l (𝓝 v) :=
  M.expansion S.ward S.four

theorem SharedShell.transfer : Tendsto S.p l (𝓝 (m v)) := by
  have h := S.periodic.add (moving_functional S.regular S.coefficient)
  simpa only [sub_add_cancel,zero_add] using h

/-- On the periodic torus the complementary cutoff is a legitimate
test of the conserved current. Its derivative cancels the first. -/
structure ClosedShell (M : MovingProbes P l) (v : E)
    (m : E →ₗ[ℂ] ℂ) extends SharedShell M v m where
  outside : α → ℂ
  complement : ∀ᶠ r in l, p r + outside r = 0
  conserved : ∀ᶠ r in l, outside r = 0

theorem ClosedShell.vanish [l.NeBot] (D : ClosedShell M v m) : m v = 0 := by
  apply tendsto_nhds_unique D.toSharedShell.transfer
  apply tendsto_const_nhds.congr'
  filter_upwards [D.complement,D.conserved] with r e h
  rw [h,add_zero] at e
  exact e.symm

theorem periodic_variation [l.NeBot] [AddCommGroup Y] [Module ℂ Y]
    {q : Y →ₗ[ℂ] E} (S : ∀ y, Nonempty (ClosedShell M (q y) m)) :
    m.comp q = 0 := by
  ext y
  exact (S y).some.vanish

#print axioms XuGap.moving_functional
#print axioms XuGap.SharedShell.coefficient
#print axioms XuGap.SharedShell.transfer
#print axioms XuGap.ClosedShell.vanish
#print axioms XuGap.periodic_variation

end XuGap

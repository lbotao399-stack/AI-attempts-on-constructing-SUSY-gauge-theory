import XuGap.SpinPosition

/-!
# The inverse Pauli map on real null displacements
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

theorem directionRead_add (w x : Momentum) (D : SpinSlot → V) :
    directionRead (w+x) D = directionRead w D + directionRead x D := by
  simp only [directionRead,PiLp.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem directionRead_real (c : ℝ) (w : Momentum) (D : SpinSlot → V) :
    directionRead (c • w) D = (c:ℂ) • directionRead w D := by
  simp only [directionRead,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    mul_smul,Finset.smul_sum]

set_option maxHeartbeats 600000 in
theorem directionRead_ray (u : WeylPair) (D : SpinSlot → V) :
    directionRead (spinRay u) D =
      spinEval u (fun i => spinEval (conj u) (fun j => D (i,j))) := by
  have e := Complex.re_add_im (u 1*conj (u 0))
  have k := Complex.re_add_im (conj (u 1*conj (u 0)))
  rw [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg,map_mul,starRingEnd_self_apply] at k
  rw [directionRead,Fin.sum_univ_four]
  change ((↑(Complex.normSq (u 0)+Complex.normSq (u 1)) : ℂ) • pauliRead 0 D +
    (↑(2*(u 1*conj (u 0)).re) : ℂ) • pauliRead 1 D +
    (↑(-2*(u 1*conj (u 0)).im) : ℂ) • pauliRead 2 D +
    (↑(Complex.normSq (u 0)-Complex.normSq (u 1)) : ℂ) • pauliRead 3 D) = _
  simp [spinEval,pauliRead,← Complex.mul_conj] at e k ⊢
  linear_combination (norm := module) e • D (1,0) + k • D (0,1)

/-- Extend a matrix element from nulls to the whole real spacetime.
No topology on the point-field space is required. -/
theorem spinRay_extend {P : Momentum → Prop}
    (hz : P 0) (ha : ∀ w x, P w → P x → P (w+x))
    (hr : ∀ (r : ℝ) w, P w → P (r • w)) (hh : ∀ u, P (spinRay u)) (w : Momentum) :
    P w := by
  have h : w ∈ Submodule.span ℝ (Set.range spinRay) := by rw [spinRay_span]; trivial
  refine Submodule.span_induction (p := fun x _ => P x) ?_ hz
    (fun x y _ _ => ha x y) (fun r x _ => hr r x) h
  rintro _ ⟨u,rfl⟩
  exact hh u

#print axioms XuGap.directionRead_add
#print axioms XuGap.directionRead_real
#print axioms XuGap.directionRead_ray
#print axioms XuGap.spinRay_extend

end XuGap

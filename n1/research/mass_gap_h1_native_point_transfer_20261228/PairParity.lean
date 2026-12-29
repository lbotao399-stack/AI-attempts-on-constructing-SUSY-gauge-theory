import D4Bridge.GradedPairs

/-! Split a copy by the measured involution. Vanishing projections can be discarded, and the two remaining maps still intertwine. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
def pairPart (p : Bool) (S : Module.End ℂ V) (E : BiSpin m n →ₗ[ℂ] V) :
    BiSpin m n →ₗ[ℂ] V :=
  if p then (1/2 : ℂ) • (E - S.comp E) else (1/2 : ℂ) • (E + S.comp E)

theorem pair_part_law {S : Module.End ℂ V} (hs : ∀ g v, A g (S v) = S (A g v))
    {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E) (p : Bool) :
    pairLaw B A (pairPart p S E) := by
  intro g u d
  cases p <;> simp [pairPart,hs,h g u d]

omit [MeasurableSpace Λ] in
theorem pair_part_grade {S : Module.End ℂ V}
    (hs : ∀ t p v, F.smear t p (S v) = if p then -F.smear t p v else F.smear t p v)
    (E : BiSpin m n →ₗ[ℂ] V) (p : Bool) (x : BiSpin m n) : SingleParity F p (pairPart p S E x) := by
  intro t
  cases p <;> simp [pairPart,hs]

theorem pair_part_sum (S : Module.End ℂ V) (E : BiSpin m n →ₗ[ℂ] V) (x : BiSpin m n) :
    pairPart false S E x + pairPart true S E x = E x := by
  simp only [pairPart,Bool.false_eq_true,↓reduceIte,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.comp_apply]
  module

theorem graded_span {s : Set (pairIndex F B A)}
    (hc : ∀ k : pairIndex F B A, LinearMap.range (pairMap k) ≤ blockSpan pairVectors s)
    {S : Module.End ℂ V} (hr : ∀ g v, A g (S v) = S (A g v))
    (ht : ∀ t p v, F.smear t p (S v) = if p then -F.smear t p v else F.smear t p v) :
    pairHull B A ≤ blockSpan pairVectors s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,n,E,h,⟨x,rfl⟩⟩
  change E x ∈ blockSpan pairVectors s
  have hb (p : Bool) : pairPart p S E x ∈ blockSpan pairVectors s := by
    by_cases he : pairPart p S E = 0
    · simp [he]
    let k : pairIndex F B A := ⟨⟨m,n,p,pairPart p S E⟩,pair_part_law hr h p,
      he,pair_part_grade ht E p⟩
    exact hc k (LinearMap.mem_range_self (pairMap k) x)
  rw [← pair_part_sum S E x]
  exact Submodule.add_mem _ (hb false) (hb true)

#print axioms XuGap.NativeSchwartz.pairPart
#print axioms XuGap.NativeSchwartz.pair_part_law
#print axioms XuGap.NativeSchwartz.pair_part_grade
#print axioms XuGap.NativeSchwartz.pair_part_sum
#print axioms XuGap.NativeSchwartz.graded_span
end XuGap.NativeSchwartz

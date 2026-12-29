import CommonRing.Undivided

/-! These are the two integrated bounds on the same fixed roster, before application of the selected continuum tests. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}
    {D N I : Type*} [Fintype I] {l : Filter D} [NeBot l] {k : D → Filter N}
    (hk : ∀ p, NeBot (k p))
    (Z u : D → N → ℝ) (num : I → D → N → ℝ)
    {C b W c : ℝ} (hC : 0 < C) (hb : 0 < b) (hw : 0 ≤ W) (hc : 0 < c)
    (P : SeparatedVariation S ξ) (F : E →ₗ[ℂ] ℂ)
    (R : PeriodicRows l k (fun p n => Real.exp (-(u p n))*Z p n) F
      (LinearMap.range S.variation))

def RosterComparison (W : ℝ) : Prop :=
  ∀ g, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ᶠ p in l, ∃ᶠ n in k p,
    (∑ i, Real.exp (-(u p n))*num i p n) ≤ W*((Real.exp (-(u p n))*Z p n)*ξ.re +
      (R.raw p n (S.act g (P.D t)) -
        R.spectator p n * R.mean p n (S.act g (P.D t))).re) + ε

include hk hC hb hw hc in
theorem fixed_roster_lower
    (bounds : ∀ᶠ p in l, ∀ᶠ n in k p,
      c ≤ Real.exp (-(u p n))*Z p n ∧ Real.exp (-(u p n))*Z p n ≤ C ∧
      b ≤ ∑ i, Real.exp (-(u p n))*num i p n)
    (upper : RosterComparison Z u num P F R W) :
    0 < W ∧ b / (C*W) ≤ ξ.re ∧ 0 < ξ.re := by
  have floor : ∀ᶠ p in l, ∀ᶠ n in k p, c ≤ Real.exp (-(u p n))*Z p n := by
    filter_upwards [bounds] with p hp
    exact hp.mono fun _ hn => hn.1
  refine periodic_floor hk Z u num hC hb hw P F R (fun _ => c)
    (bounds.mono fun _ hp => ⟨hc,hp⟩) ?_
  exact fun g => undivided_upper Z u num F R hc floor ξ W (fun t => S.act g (P.D t)) (upper g)

#print axioms XuGap.NativeSchwartz.RosterComparison
#print axioms XuGap.NativeSchwartz.fixed_roster_lower
end XuGap.NativeSchwartz

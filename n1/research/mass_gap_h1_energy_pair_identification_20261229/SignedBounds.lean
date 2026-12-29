import EnergyPair.OrderedSamples

/-!
An exact scalar criterion for the signed surface remainders.
The quantifiers are located outside each finite compression
and inside each fixed choice of log radius.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 1000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
    {x : Spatial} {D : Probes J} {M : ℝ → ℝ → H →L[ℂ] H}

/-- One fixed positive spacing at one signed log radius. -/
def signedPanel (C : MultipletChart Z F) (x : Spatial) (D : Probes J)
    (l : ℝ) (a : V) (m : ℕ) (b : ℝ) : Prop :=
  ∃ (σ : ℝ) (h : 0 < σ) (φ : ContDiffBump (0:ℝ)),
    6*(σ+φ.rOut) < ‖Real.exp l • (-x) - Real.exp l • x‖ ∧
    experimentBound (gram Z) (capture Z (D l σ h)) (C.label false a) (C.label true a) m b

theorem signed_panel_iff (hx : x ≠ 0) (w : Reads x D M) (l : ℝ) (a : V) (m : ℕ) (b : ℝ) :
    signedPanel C x D l a m b ↔
      ∀ n, ‖J.dampedCut m ((fun c => M c l) - C.full a) n‖ ≤ b := by
  constructor
  · rintro ⟨σ,h,φ,hs,p⟩
    have r := w l σ h φ hs
    exact (sampled_kernel C r a m b).mpr ((sampled_iff C r a m b).mp p)
  · intro p
    obtain ⟨σ,h,φ,hs⟩ := spaced_family (two_sites (Real.exp_pos l) hx)
    have r := w l σ h φ hs
    exact ⟨σ,h,φ,hs,(sampled_iff C r a m b).mpr ((sampled_kernel C r a m b).mp p)⟩

theorem common_operator (hx : x ≠ 0) (w : Reads x D M) (l : ℝ) (a : V) (m : ℕ) (b : ℝ) :
    signedPanel C x D l a m b ↔
      ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c →
        M c l - C.full a c = J.restore m R c := by
  obtain ⟨σ,h,φ,hs⟩ := spaced_family (two_sites (Real.exp_pos l) hx)
  exact (signed_panel_iff C hx w l a m b).trans (sampled_kernel C (w l σ h φ hs) a m b)

/-- One exponent, order and amplitude for the whole tail.
The spacelike radius of the probes may decrease with separation. -/
def signedTail (C : MultipletChart Z F) (x : Spatial) (D : Probes J) (K : ℝ → V) : Prop :=
  ∃ (m : ℕ) (b δ : ℝ), 0 < δ ∧ ∀ᶠ t in atTop,
    signedPanel C x D (-t) (K t) m (b * Real.exp (-δ*t))

theorem signed_tail_iff (hx : x ≠ 0) (w : Reads x D M) (K : ℝ → V) :
    signedTail C x D K ↔ CutRemainder C M K := by
  constructor
  · rintro ⟨m,b,δ,hd,t⟩
    exact ⟨m,b,δ,hd,t.mono fun _ ht => (signed_panel_iff C hx w _ _ _ _).mp ht⟩
  · rintro ⟨m,b,δ,hd,t⟩
    exact ⟨m,b,δ,hd,t.mono fun _ ht => (signed_panel_iff C hx w _ _ _ _).mpr ht⟩

#print axioms XuGap.EnergyPair.signedPanel
#print axioms XuGap.EnergyPair.signed_panel_iff
#print axioms XuGap.EnergyPair.common_operator
#print axioms XuGap.EnergyPair.signedTail
#print axioms XuGap.EnergyPair.signed_tail_iff

end XuGap.EnergyPair

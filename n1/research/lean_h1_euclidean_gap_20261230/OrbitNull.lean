import NoEnergyAtom

/-!
# From simultaneous nullity on a countable orbit to a vanishing event

The measurable conditions used for selecting a parameter will concern
only scalar energy functions. The lift may be chosen afterwards.
-/
noncomputable section
open Filter Topology Set MeasureTheory TopologicalSpace
namespace XuGap

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]
    (A : LorentzAction S L)

theorem JointSpectrum.event_zero {u : Set FourMomentum} (hu : MeasurableSet u) (x : H) :
    S.μ x u = 0 ↔ S.read (spectralEvent u) x = 0 := by
  rw [S.event hu x, ENNReal.ofReal_eq_zero, sq_nonpos_iff]
  simp

include A in
theorem LorentzAction.event_orbit [SeparableSpace L] {s : Set FourMomentum}
    (hs : MeasurableSet s) (x : H) (g : L)
    (h : ∀ i, S.μ ((A.motion (denseSeq L i)).W x) (A.momentum g ⁻¹' s) = 0) :
    S.read (spectralEvent s) x = 0 := by
  let P := S.read (spectralEvent (A.momentum g ⁻¹' s))
  have hc : Continuous (fun b : L => P ((A.motion b).W x)) :=
    P.continuous.comp (A.continuous x)
  have pre := hs.preimage (A.motion g).continuous.measurable
  have all : ∀ b : L, P ((A.motion b).W x) = 0 := by
    have eq : (fun b : L => P ((A.motion b).W x)) = fun _ => 0 := by
      apply (denseRange_denseSeq L).equalizer hc continuous_const
      exact funext fun i => (JointSpectrum.event_zero pre _).mp (h i)
    exact congrFun eq
  have e : spectralEvent (A.momentum g ⁻¹' s) = spectralEvent s ∘ A.momentum g := by
    funext p
    by_cases hp : A.momentum g p ∈ s <;> simp [spectralEvent,hp]
  have r := all g⁻¹
  unfold P at r
  rw [e] at r
  have t := congrArg (A.motion g).W r
  rw [← (A.motion g).implement _ (spectralEvent_bounded hs),
    ← A.product, mul_inv_cancel, A.one, map_zero] at t
  exact t

#print axioms XuGap.JointSpectrum.event_zero
#print axioms XuGap.LorentzAction.event_orbit
end XuGap

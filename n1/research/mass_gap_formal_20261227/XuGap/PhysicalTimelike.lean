import XuGap.InteriorVacuumShift
import XuGap.PhysicalInterior

/-!
# Strict timelike decay for an odd field of fixed boost weight
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : ShortSeed 1) (hi : X.fields.parity i = true)
variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)
    (a : ∀ E : ℝ, 0 < E → E ≤ 1 →
      ∃ (g : L) (R : Spatial ≃ₗᵢ[ℝ] Spatial), X.action.Adapted g E R ∧ X.BoostWeight g E j i k)
    (hk : X.fields.parity k = true)

omit [CompleteSpace H] [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem JointSpectrum.interior_shift_zero (S : JointSpectrum H) {Ω : H}
    (hΩ : S.cut 0 Ω = Ω) (he : 0 ≤ E) (Y : H →L[ℂ] H) :
    S.interiorCut E (S.fullShift E 0 Y Ω) = S.interiorCut E (Y Ω) := by
  rw [S.interior_shift hΩ he]
  change S.move 0 _ = _
  rw [S.move_zero,ContinuousLinearMap.one_apply]

include hc hk a in
theorem ContinuumSector.timelike_odd :
    Nonempty (TimelikeOdd S.interiorCut (X.fields.vacuum : H) j
      (fun E x => S.fullShift E x (originOp (X.fields.form i) E))) := by
  obtain ⟨f,hf⟩ := exists_short_time 1 zero_le_one
  have h (e : ℝ) : ∃ g : L, 0 < e → e ≤ 1 → ∃ R,
      X.action.Adapted g e R ∧ X.BoostWeight g e j i k := by
    by_cases he : 0 < e ∧ e ≤ 1
    · obtain ⟨l,U,hl⟩ := a e he.1 he.2
      exact ⟨l,fun _ _ => ⟨U,hl⟩⟩
    exact ⟨1,fun h1 h2 => (he ⟨h1,h2⟩).elim⟩
  choose G hG using h
  refine ⟨{
    frame := ContinuumSector.oddInterior hk hc f hf
    boost := fun e => (X.action.motion (G e)).W
    cov := ?_
    U := S.isometricMove
    move := ?_
  }⟩
  · intro e he hu
    obtain ⟨_,ha,hw⟩ := hG e he hu
    rw [S.interior_shift_zero X.ground he.le]
    exact hw.strict_band ha he hu
  intro e he _ x
  rw [S.interior_shift_zero X.ground he.le,S.interior_shift X.ground he.le]

include hc hk a in
theorem ContinuumSector.odd_strict (χ : 𝓢(Momentum, ℂ)) (τ : ℝ → ℝ) :
    Tendsto (fun E => ‖S.interiorCut E
      (shellRead χ (τ E) (fun x => S.fullShift E x (originOp (X.fields.form i) E))
        X.fields.vacuum)‖ / E^(j+1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨p⟩ := ContinuumSector.timelike_odd hc a hk
  exact p.shell (fun _ he _ => S.full_regular he.le _) χ τ

#print axioms XuGap.JointSpectrum.interior_shift_zero
#print axioms XuGap.ContinuumSector.timelike_odd
#print axioms XuGap.ContinuumSector.odd_strict

end XuGap

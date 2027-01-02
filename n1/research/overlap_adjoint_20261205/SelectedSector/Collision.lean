import SelectedSector.Multiply
import SelectedSector.PointPair
import SelectedSector.Direction

/-! One common energy test. Neither the selected square nor even
a mixed pairing of a selected two-field word is assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W}
variable {Λ : Type} [MeasurableSpace Λ] {s : W} {a : OriginalRealCompactTest} {ξ : ℂ}
    {D : Direction A} {L : Labels b q bar}

def discrepancy (F : ContinuumFields S.resolution (Bool × W)) (s : W)
    (a : OriginalRealCompactTest) (ξ : ℂ) : S.resolution.smooth :=
  (S.input 0).includeBand (ordered F (false,s) a a) - ξ • F.vacuum

omit [AddCommGroup W] [Module ℂ W] in
theorem discrepancy_read :
    (discrepancy F s a ξ : H) = S.cut 0 (ordered F (false,s) a a) - ξ • (F.vacuum:H) := rfl

omit [AddCommGroup W] [Module ℂ W] in
theorem discrepancy_ground (h : S.cut 0 F.vacuum = F.vacuum) :
    S.cut 0 (discrepancy F s a ξ) = discrepancy F s a ξ := by
  rw [discrepancy_read,map_sub,map_smul,(S.cut_band 0).idem,h]

/-- Actual point-pair source restricted to the displayed test. It uses
the same ordered compact matrix elements and the unprojected label D.
The coefficient can diverge. No sector disintegration of the pair. -/
structure Collision (F : ContinuumFields S.resolution (Bool × W)) (s : W)
    (a : OriginalRealCompactTest) (ξ : ℂ) (D : Direction A) (L : Labels b q bar) where
  mass : (∫ x, a.val x) = 1
  closed : ∀ j, bar j s = 0
  X : Sites
  pair : PointPair F (false,s) (discrepancy F s a ξ) X
  estimate : ∃ M ε : ℝ, 0 ≤ M ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ n in atTop,
    ‖pair.K n 0 - ξ * ⟪(discrepancy F s a ξ:H),(F.vacuum:H)⟫_ℂ -
      (F.form (false,L.now (D.D n))).read 0 (discrepancy F s a ξ) F.vacuum‖ ≤
      M * (X.r n) ^ (1-ε)

variable (P : Collision F s a ξ D L) (C : Common S F Λ) (B : Tags F Q bar)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Collision.remainder :
    Tendsto (fun n => P.pair.K n 0 - ξ * ⟪(discrepancy F s a ξ:H),(F.vacuum:H)⟫_ℂ -
      (F.form (false,L.now (D.D n))).read 0 (discrepancy F s a ξ) F.vacuum)
      atTop (𝓝 0) := by
  obtain ⟨M,ε,_,_,he,h⟩ := P.estimate
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h ?_
  have hp := sub_pos.mpr he
  simpa only [Real.zero_rpow hp.ne',mul_zero] using
    (P.X.small.rpow_const (Or.inr hp.le)).const_mul M

include C B P in
theorem Collision.charge :
    Tendsto (fun n => (F.form (false,L.now (D.D n))).read 0
      (discrepancy F s a ξ) F.vacuum) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=(discrepancy F s a ξ:H))).inner (𝕜:=ℂ)
    (D.vanish C B L a)
  rw [inner_zero_right] at h
  exact h.congr' (Eventually.of_forall fun n =>
    B.point_read C _ a P.mass _ (discrepancy_ground C.ground))

include C B P in
theorem Collision.cut :
    S.cut 0 (ordered F (false,s) a a) = ξ • (F.vacuum:H) := by
  let w := discrepancy F s a ξ
  have h : Tendsto (fun _ : ℕ => ⟪(w:H),(w:H)⟫_ℂ) atTop (𝓝 0) := by
    have ht := P.remainder.add (P.charge C B)
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards with n
    rw [sub_add_cancel,P.pair.center C (B.chiral s P.closed) a P.mass
      (discrepancy_ground C.ground)]
    exact (show ⟪(w:H),(w:H)⟫_ℂ =
      ⟪(w:H),S.cut 0 (ordered F (false,s) a a)⟫_ℂ -
        ξ * ⟪(w:H),(F.vacuum:H)⟫_ℂ by
          conv_lhs => rhs; rw [show (w:H) = _ from discrepancy_read]
          rw [inner_sub_right,inner_smul_right]).symm
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℂ)).mp
    (tendsto_nhds_unique tendsto_const_nhds h))

include B P in
theorem Collision.square :
    ∀ᵐ l ∂C.ν, (C.rn (single F (false,s) a) l)^2 = ξ :=
  C.same_square _ (B.chiral s P.closed) a P.mass ξ (P.cut C B)

#print axioms XuGap.SelectedSector.discrepancy
#print axioms XuGap.SelectedSector.discrepancy_read
#print axioms XuGap.SelectedSector.discrepancy_ground
#print axioms XuGap.SelectedSector.Collision
#print axioms XuGap.SelectedSector.Collision.remainder
#print axioms XuGap.SelectedSector.Collision.charge
#print axioms XuGap.SelectedSector.Collision.cut
#print axioms XuGap.SelectedSector.Collision.square
end XuGap.SelectedSector

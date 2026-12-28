import XuGap.BoostEntry

/-!
# Constructing both odd frames from the physical translations

The terminal estimate uses the rest frame. Its weight can be fixed
without any eigenvector assertion. At smaller energies the only
boost identity requested is on the original form at the origin.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}
variable [CompleteSpace H]
variable {e : GapScale} {D Y : ℝ → H →L[ℂ] H}
    {P R : S.resolution.smooth → S.resolution.smooth → ℂ}
    {j : ℝ} (B : AdaptedBoost A E)
variable {ι : Type} {F : ContinuumFields S.resolution ι} {Ω : H} {r C : ℝ} {m : ℕ}
    (hg : S.cut 0 Ω = Ω) (g : SliceGrowth D m C)
    (hl : SliceLocalized S e hg g F r true (timeBump columnBump))

include hl in
theorem AdaptedBoost.odd (he : 0 < E) (hh : E ≤ 1)
    (h : SliceEntry S e Y P) (a' : SliceEntry S e D R) (k : BoostEntry B j P R) :
    Nonempty (OddBoost E j (columnOdd C m r) (sliceTranslate S e Y E)) := by
  obtain ⟨a⟩ := S.transfers (Y E) (mul_pos he e.property.1).le
    (inv_pos.mpr e.property.1).le
  refine ⟨{
    frame := S.oddFrame e hg g hl
    push := fun x => (S.transport ((e:ℝ)⁻¹ • x)).comp (B.down e)
    contract := fun x => ((S.transport ((e:ℝ)⁻¹ • x)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (B.down_norm e)).trans (S.transport_norm _))
    mixed := fun x y => sliceTranslate S e Y E (x+B.pull y)
    base := fun x => by simp [AdaptedBoost.pull]
    orbit := B.orbit a
    cov := B.full he hh h a' k
  }⟩

include hl in
theorem JointSpectrum.terminal_odd (j : ℝ) :
    Nonempty (OddBoost 1 j (columnOdd C m r) (sliceTranslate S e D 1)) := by
  obtain ⟨a⟩ := S.transfers (D 1) (mul_pos one_pos e.property.1).le
    (inv_pos.mpr e.property.1).le
  refine ⟨{
    frame := S.oddFrame e hg g hl
    push := fun x => S.transport ((e:ℝ)⁻¹ • x)
    contract := fun x => S.transport_norm _
    mixed := fun x y => sliceTranslate S e D 1 (x+spaceVector y)
    base := fun x => by simp
    orbit := restTransfer a.waves a.M a.bounded a.limit
    cov := ?_
  }⟩
  intro x y
  change S.transport _ (compressed (S.cut (1*e)) (D 1)) =
    _ • S.transport _ (S.spatialSlice e D y 0)
  rw [S.spatial_origin,smul_add,S.transport_add,one_mul]
  simp

#print axioms XuGap.AdaptedBoost.odd
#print axioms XuGap.JointSpectrum.terminal_odd

end XuGap

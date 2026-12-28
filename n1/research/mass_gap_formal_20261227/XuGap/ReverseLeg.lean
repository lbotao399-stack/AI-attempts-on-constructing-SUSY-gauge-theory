import XuGap.LorentzCoreMap

/-!
# Compressing the boosted polynomial using an enlarged source band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}

def LorentzAction.reverseLeg (A : LorentzAction S L) (g : L) (e : GapScale) (c : ℝ) :=
  (A.motion g⁻¹).W.toContinuousLinearEquiv.toContinuousLinearMap * S.cut (c*e)

theorem LorentzAction.reverse_value (A : LorentzAction S L) (g : L) (e : GapScale)
    (c : ℝ) (u : H) :
    A.reverseLeg g e c u = (A.motion g⁻¹).W (S.cut (c*e) u) := rfl

theorem LorentzAction.reverse_bound (A : LorentzAction S L) (g : L) (e : GapScale) (c : ℝ) :
    ‖A.reverseLeg g e c‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [A.reverse_value,(A.motion g⁻¹).W.norm_map,one_mul]
  exact (S.cut_band _).apply u

theorem LorentzAction.reverse_fixed (A : LorentzAction S L) (g : L) (e : GapScale)
    {K : ℝ} (hk : 0 ≤ K) (h : EnergyLipschitz (A.momentum g⁻¹) K)
    (hb : K*c ≤ b) (u : H) : FiniteLeg S e b (A.reverseLeg g e c u) :=
  ((FiniteLeg.cut S e c u).image A g⁻¹ hk h).enlarge hb

variable [CompleteSpace H]

def LorentzAction.forwardBlock (A : LorentzAction S L) (g : L) (e : GapScale) (c : ℝ) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (ContinuousLinearMap.adjoint (A.reverseLeg g e c))
    (A.reverseLeg g e c)

theorem LorentzAction.block_inner (A : LorentzAction S L) (g : L) (e : GapScale)
    (c : ℝ) (B : H →L[ℂ] H) (u v : H) :
    ⟪u,A.forwardBlock g e c B v⟫_ℂ = ⟪A.reverseLeg g e c u,B (A.reverseLeg g e c v)⟫_ℂ := by
  change ⟪u,ContinuousLinearMap.adjoint (A.reverseLeg g e c) (B (A.reverseLeg g e c v))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]

theorem LorentzAction.block_cost (A : LorentzAction S L) (g : L) (e : GapScale)
    (c : ℝ) (B : H →L[ℂ] H) : ‖A.forwardBlock g e c B‖ ≤ ‖B‖ := by
  change ‖ContinuousLinearMap.adjoint (A.reverseLeg g e c) * B * A.reverseLeg g e c‖ ≤ _
  apply block_norm _ B _ _ (A.reverse_bound g e c)
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact A.reverse_bound g e c

#print axioms XuGap.LorentzAction.reverse_value
#print axioms XuGap.LorentzAction.reverse_bound
#print axioms XuGap.LorentzAction.reverse_fixed
#print axioms XuGap.LorentzAction.block_inner
#print axioms XuGap.LorentzAction.block_cost

end XuGap

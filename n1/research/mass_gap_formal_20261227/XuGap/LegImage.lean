import XuGap.FiniteLeg

/-!
# Preservation of the union of finite energy bands by physical motion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}

theorem FiniteLeg.image (h : FiniteLeg S e b u) (A : LorentzAction S L) (g : L)
    {K : ℝ} (hk : 0 ≤ K) (hp : EnergyLipschitz (A.momentum g) K) :
    FiniteLeg S e (K*b) ((A.motion g).W u) := by
  have ha := A.energy_image g (e := b*e) hp hk u
  unfold FiniteLeg at *
  rwa [← mul_assoc,h] at ha

theorem LorentzAction.legs (A : LorentzAction S L) (g : L)
    (h : S.legs e u v) : S.legs e ((A.motion g).W u) ((A.motion g).W v) := by
  obtain ⟨K,hk,hp⟩ := A.bounded g
  obtain ⟨b,hb,hu,hv⟩ := h
  exact ⟨K*b+1,by positivity,(hu.image A g hk hp).enlarge (by linarith),
    (hv.image A g hk hp).enlarge (by linarith)⟩

theorem LorentzAction.legs_iff (A : LorentzAction S L) (g : L) :
    S.legs e ((A.motion g).W u) ((A.motion g).W v) ↔ S.legs e u v := by
  refine ⟨fun h => ?_,A.legs g⟩
  have k := A.legs g⁻¹ h
  rwa [← A.product,← A.product,inv_mul_cancel,A.one,A.one] at k

theorem CoherentSlice.entry (h : CoherentSlice S e D) :
    SliceEntry S e D (S.finiteRead e D) := by
  intro b hb u v
  have hu := FiniteLeg.cut S e b u
  have hv := FiniteLeg.cut S e b v
  have t : S.legs e (S.cut (b*e) u) (S.cut (b*e) v) := ⟨b,hb,hu,hv⟩
  change _ = if k : S.legs e (S.cut (b*e) u) (S.cut (b*e) v) then
    ⟪S.cut (b*e) u,D k.choose (S.cut (b*e) v)⟫_ℂ else 0
  rw [dif_pos t,← h.agrees hb t.choose_spec.1 hu hv t.choose_spec.2.1 t.choose_spec.2.2,
    (S.cut_band _).hermitian,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
  exact congrArg (fun X : H →L[ℂ] H => ⟪u,X v⟫_ℂ) (h hb le_rfl).symm

#print axioms XuGap.FiniteLeg.image
#print axioms XuGap.LorentzAction.legs
#print axioms XuGap.LorentzAction.legs_iff
#print axioms XuGap.CoherentSlice.entry

end XuGap

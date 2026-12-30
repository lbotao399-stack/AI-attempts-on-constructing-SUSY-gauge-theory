import SelectedSector.Raw
import SelectedSector.Tags
import XuGap.ActualOriginalOddSector

/-! Derive a genuine odd band from detection of the common nonzero
curl. No independent per-sector odd vector or band index is chosen. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W}
    {F : ContinuumFields S.resolution (Bool × W)}

/-- The original parity splitting and detection sources of the tagged
chart, on the same reads. -/
structure Detect (T : Tags F Q bar) (π : Bool → Module.End ℂ W) : Prop where
  total : ∀ w, π false w + π true w = w
  proj : ∀ f p t w, T.R f t (π p w) = if p = t then T.R f t w else 0
  detect : ∀ w, (∀ f t, T.R f t w = 0) → w = 0

variable {T : Tags F Q bar} {π : Bool → Module.End ℂ W}

include T in
theorem Detect.curl (h : Detect T π) (B : W) (hp : π false B = B) (hn : bar 1 B ≠ 0) :
    ∃ f : OriginalRealCompactTest, T.R f true (bar 1 B) ≠ 0 := by
  by_contra! hz
  apply hn
  apply h.detect
  intro f p
  cases p
  · have he := h.proj f false true B
    rw [hp,if_neg (by decide : false ≠ true)] at he
    rw [T.primitive,he,mul_zero,zero_mul,add_zero]
  · exact hz f

omit [AddCommGroup W] [Module ℂ W] in
theorem band_witness (i : Bool × W) (x : Momentum) (u v : S.resolution.smooth)
    (hn : (F.form i).read x u v ≠ 0) : ∃ j k, actualCanonicalPointBlock F i x j k ≠ 0 := by
  by_contra! hz
  have he (j k : ℕ) : ⟪S.resolution.pieces.piece j u,
      (F.form i).block x j k (S.resolution.pieces.piece k v)⟫_ℂ = 0 := by
    have ha (y z : H) : ⟪S.resolution.band j y,z⟫_ℂ = ⟪y,S.resolution.band j z⟫_ℂ := by
      have hs : (fun p => star (sliceSymbol j p)) = sliceSymbol j := by
        funext p
        unfold sliceSymbol
        split <;> simp
      exact (S.starLaw (slice_bounded j) y z).trans (by rw [hs]; rfl)
    change ⟪S.resolution.band j u,(F.form i).block x j k (S.resolution.band k v)⟫_ℂ = _
    rw [ha]
    change ⟪(u:H),actualCanonicalPointBlock F i x j k v⟫_ℂ = _
    rw [hz,ContinuousLinearMap.zero_apply,inner_zero_right]
  apply hn
  apply tendsto_nhds_unique ((F.form i).resolve x u v)
  simp_rw [he,Finset.sum_const_zero]
  exact tendsto_const_nhds

variable {U : Raw S W L} {J : Tags U.fields Q bar}

theorem Detect.odd (h : Detect J π) (B : W) (hp : π false B = B) (hn : bar 1 B ≠ 0) :
    U.odd := by
  obtain ⟨f,hf⟩ := h.curl B hp hn
  rw [J.read] at hf
  have hv : ∃ v, (U.fields.smear (true,bar 1 B) f.val).act v ≠ 0 := by
    by_contra! h0
    exact hf (LinearMap.ext h0)
  obtain ⟨v,hv⟩ := hv
  obtain ⟨x,u,hu⟩ := actualOriginalNonzeroPoint_ofSmear U.fields _ f.val f.property.1 v hv
  obtain ⟨j,k,hk⟩ := band_witness _ x u v hu
  exact ⟨(true,bar 1 B),x,j,k,J.parity _,hk⟩

#print axioms XuGap.SelectedSector.Detect
#print axioms XuGap.SelectedSector.Detect.curl
#print axioms XuGap.SelectedSector.band_witness
#print axioms XuGap.SelectedSector.Detect.odd
end XuGap.SelectedSector

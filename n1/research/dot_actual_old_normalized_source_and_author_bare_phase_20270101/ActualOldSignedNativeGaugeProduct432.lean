import ActualOldSignedRegisteredGaugeWeight432

/-! Exact full native original gauge density reindex to
registered positive physical face product, then original
signed-channel invariance. This is ONLY gaugeDensity;
actual fermion vacuum and product-Haar law need their
own physical transformation receipts. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldPositiveNativeFaceRoster432:Finset (OldPlaquetteIndex N.val):=
  Finset.univ.filter (fun p=>p.2.1<p.2.2)

theorem actualOldPositiveNativeFaceRosterEq432:
    (Finset.univ:Finset (RegisteredFace N.val)).map actualOldSharpRegisteredFaceEmbed432=
      (actualOldPositiveNativeFaceRoster432 (N:=N)):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨f,_,rfl⟩:=Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSharpRegisteredAxesIncreasing432 f.2⟩
  · intro hp
    have hi:p.2.1<p.2.2:=(Finset.mem_filter.mp hp).2
    obtain ⟨I,hi0,hi1⟩:=actualOldSharpRegisteredAxesSurj432 p.2.1 p.2.2 hi
    refine Finset.mem_map.mpr ⟨(p.1,I),Finset.mem_univ _,?_⟩
    rcases p with ⟨x,i,j⟩
    simp [actualOldSharpRegisteredFaceEmbed432,actualOldSharpRegisteredFaceKey432,hi0,hi1]

theorem actualOldNativeGaugeRegisteredProduct432
    (β:ℝ)(U:Config N.val):
    gaugeDensity β U=∏f:RegisteredFace N.val,actualOldRegisteredGaugeFaceWeight432 β U f:=by
  classical
  calc
    _=∏p:OldPlaquetteIndex N.val,
      if p.2.1<p.2.2 then plaquetteWeight β (plaquette U p.1 p.2.1 p.2.2) else 1:=by
        simp [gaugeDensity,Fintype.prod_prod_type]
    _=∏p∈actualOldPositiveNativeFaceRoster432,plaquetteWeight β (plaquette U p.1 p.2.1 p.2.2):=by
      unfold actualOldPositiveNativeFaceRoster432
      rw [Finset.prod_filter]
    _=_:=by
      rw [←actualOldPositiveNativeFaceRosterEq432,Finset.prod_map]
      rfl

theorem actualOldNativeGaugeDensitySigned432(β:ℝ)
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(U:Config N.val):
    gaugeDensity β (actualOldOrdinarySignedNativeField432 N cut U h)=gaugeDensity β U:=by
  rw [actualOldNativeGaugeRegisteredProduct432,actualOldNativeGaugeRegisteredProduct432]
  exact actualOldRegisteredGaugeProductSigned432 β cut h U

/-- Exact original physical gauge density times the external
marker count polynomial, with both unchanged at every
numerical field in the true signed map. No new law. -/
theorem actualOldNativeGaugeSharpSigned432(β η:ℝ)(z:ℂ)
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(U:Config N.val):
    (gaugeDensity β (actualOldOrdinarySignedNativeField432 N cut U h):ℂ)*
      z^(actualOldStartupFailed432 η (actualOldOrdinarySignedNativeField432 N cut U h)).card=
    (gaugeDensity β U:ℂ)*z^(actualOldStartupFailed432 η U).card:=by
  rw [actualOldNativeGaugeDensitySigned432,actualOldSharpNativeFailedCountSigned432]

end
end Step17Source.Occupied.Marked

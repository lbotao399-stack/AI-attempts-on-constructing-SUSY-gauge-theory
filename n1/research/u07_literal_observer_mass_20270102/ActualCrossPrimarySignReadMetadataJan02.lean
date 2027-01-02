import ActualOldHistorySymmetricPhysicalBandLiftIso432
import ActualOldHistorySymmetricBandReadAgreement432
import ActualExplicitRegionalShapeSquareJan02

/-! The original numerical full-sign path coefficients are
independent of their physical read metadata. Use the exact
historical LiftIso shape at every numbered path operation;
no rfl through variable powers. This permits cross-primary
hybrid comparison with different original ordinal/read maps,
without replacing the actual registered path list. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section

namespace ActualOldColorPathLiftIso432
variable {I J K Read:Type}
def SameNumerical {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B):Prop:=
  ∀i j p,A.coeff i j p=B.coeff i j (u.shape i j p)

theorem numerical_refl (A:ActualCountableColorPath I J Read):
    (refl A).SameNumerical :=by intro i j p;rfl

theorem numerical_add {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    (hu:u.SameNumerical)(hv:v.SameNumerical):(u.add v).SameNumerical:=by
  intro i j p
  cases p with
  | inl q=>exact hu i j q
  | inr q=>exact hv i j q

theorem numerical_scale {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical)(c:ℂ):
    (u.scale c c).SameNumerical:=by
  intro i j p
  exact congrArg (c • ·) (hu i j p)

theorem numerical_adj {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical):
    u.adj.SameNumerical:=by
  intro i j p
  exact congrArg Matrix.conjTranspose (hu j i p)

theorem numerical_mul {A A':ActualCountableColorPath I J Read}
    {B B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    (hu:u.SameNumerical)(hv:v.SameNumerical):(u.mul v).SameNumerical:=by
  rintro i k ⟨j,p,q⟩
  change A.coeff i j p * B.coeff j k q =
    A'.coeff i j (u.shape i j p) * B'.coeff j k (v.shape j k q)
  rw [hu i j p,hv j k q]

theorem numerical_pow [DecidableEq I] {A B:ActualCountableColorPath I I Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical):
    ∀k,(u.pow k).SameNumerical
  |0=>numerical_refl _
  |k+1=>numerical_mul u (u.pow k) hu (numerical_pow u hu k)

theorem numerical_series {A B:ℕ→ActualCountableColorPath I J Read}
    (u:∀n,ActualOldColorPathLiftIso432 (A n) (B n))
    (hu:∀n,(u n).SameNumerical)(c:ℕ→ℂ):
    (series u c c).SameNumerical:=by
  rintro i j ⟨n,p⟩
  exact congrArg (c n • ·) (hu n i j p)

variable {N:ℕ+}
theorem numerical_spatial {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    (u.spinSpatial h t).SameNumerical:=by
  rintro i j ⟨s,v,p⟩
  apply congrArg (_ • ·)
  exact hu _ _ p

theorem numerical_realityImage {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical):
    u.spinRealityImage.SameNumerical:=by
  rintro i j ⟨s,t,p⟩
  apply congrArg (_ • ·)
  exact congrArg (fun D=>D.map (starRingEnd ℂ)) (hu _ _ p)

theorem numerical_realityAverage {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical):
    u.spinRealityAverage.SameNumerical:=
  numerical_scale _ (numerical_add _ _ hu (numerical_realityImage u hu)) _
end ActualOldColorPathLiftIso432

open ActualOldColorPathLiftIso432
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
  (cut:Paper.Lattice N)(η K a:ℝ)
  (r r':(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

theorem actualHistoryUnsymSignReadMetadataJan02:
    (actualOldHistoryUnsymSignIso432 hs U U cut η K a r r' stride).SameNumerical:=by
  unfold actualOldHistoryUnsymSignIso432
  apply numerical_mul
  · intro i j p;rfl
  · apply numerical_series
    intro n
    apply numerical_pow
    intro i j p;rfl

theorem actualHistorySignedSummandReadMetadataJan02(h:ActualStationaryHChannel):
    (actualOldHistorySignedFullSignSummandIso432 hs U U cut η K a r r' stride h).SameNumerical:=by
  unfold actualOldHistorySignedFullSignSummandIso432
  apply numerical_scale
  apply numerical_spatial
  exact actualHistoryUnsymSignReadMetadataJan02 hs _ _ η K a _ _ stride

theorem actualHistoryAxisSignReadMetadataJan02:
    (actualOldHistoryAxisFullSignAverageIso432 hs U U cut η K a r r' stride).SameNumerical:=by
  rintro i j ⟨h,p⟩
  apply congrArg (_ • ·)
  exact actualHistorySignedSummandReadMetadataJan02 hs U cut η K a r r' stride h i j p

theorem actualHistorySymmetricFullSignReadMetadataJan02:
    (actualOldHistorySymmetricFullSignIso432 hs U U cut η K a r r' stride).SameNumerical:=by
  unfold actualOldHistorySymmetricFullSignIso432
  let u:=actualOldHistoryAxisFullSignAverageIso432 hs U U cut η K a r r' stride
  have hu:=actualHistoryAxisSignReadMetadataJan02 hs U cut η K a r r' stride
  exact numerical_realityAverage _ (numerical_scale _ (numerical_add _ _ hu (numerical_adj u hu)) _)

theorem actualHistoryProjectionReadMetadataJan02:
    (actualOldHistorySymmetricProjectionIso432 hs U U cut η K a r r' stride).SameNumerical:=by
  unfold actualOldHistorySymmetricProjectionIso432
  let u:=actualOldHistoryAxisFullSignAverageIso432 hs U U cut η K a r r' stride
  have hu:=actualHistoryAxisSignReadMetadataJan02 hs U cut η K a r r' stride
  exact numerical_scale _ (numerical_add _ _ (numerical_refl _)
    (numerical_realityAverage _ (numerical_scale _
      (numerical_add _ _ hu (numerical_adj u hu)) _))) _

theorem actualHistoryHalfSignReadMetadataJan02:
    (actualOldHistorySymLiteralCumulativeSignIso432 hs U U cut η K a r r' stride).SameNumerical:=by
  unfold actualOldHistorySymLiteralCumulativeSignIso432
  exact numerical_scale _ (actualHistorySymmetricFullSignReadMetadataJan02 hs U cut η K a r r' stride) _

/-- Compare original numerical half-sign paths using a common
proof-only read map. The actual intrinsic trace must establish
that every physical dependency in these two metadata copies
is already retained. No new factor or Used coordinate is
introduced, and the original path lists remain unchanged. -/
theorem actualCrossHalfSignCommonReadJan02(V:Paper.GaugeField N)
    (R:(Paper.Lattice N×Fin 4)→List Read){agree:Read→Prop}
    (h:∀e,(∀b∈R e,agree b)→U e=V e)
    (i j:SpinSite N)
    (p:(actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K r stride a).Path i j)
    (hp:∀b∈(actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K R stride a).reads i j
      ((actualOldHistorySymLiteralCumulativeSignIso432 hs U U cut η K a r R stride).shape i j p),agree b):
    (actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K r stride a).coeff i j p=
      (actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r' stride a).coeff i j
        ((actualOldHistorySymLiteralCumulativeSignIso432 hs U V cut η K a r r' stride).shape i j p):=by
  let pU:=(actualOldHistorySymLiteralCumulativeSignIso432 hs U U cut η K a r R stride).shape i j p
  let pV:=(actualOldHistorySymLiteralCumulativeSignIso432 hs U V cut η K a r r' stride).shape i j p
  let E:=actualExplicitRegionalSignReadJan02 hs cut η K a stride U V R h
  have h0:=actualHistoryHalfSignReadMetadataJan02 hs U cut η K a r R stride i j p
  have h1:=E.coefficient i j pU hp
  change _=(actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K R stride a).coeff i j
    (E.liftIso.shape i j pU) at h1
  rw [actualExplicitRegionalSignReadShapeJan02] at h1
  have h2:=actualHistoryHalfSignReadMetadataJan02 hs V cut η K a r' R stride i j pV
  have hsquare:=actualExplicitCumulativeSignRegionalSquareJan02 hs U U V V cut η K a
    r R r' R stride i j p
  rw [←hsquare] at h1
  exact h0.trans (h1.trans h2.symm)

open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02

variable (prior:ExplicitGraphState N)(step:ActualSmoothOccupiedStep)

/-- Actual incoming graph candidate coefficients contain the
previous measured physical rows and transported field, not
read metadata. The none/some prior option is the same common
fitted previous state. -/
theorem actualIncomingGraphReadMetadataJan02:
    (explicitIncomingLiftIso prior step U U cut r r' a).SameNumerical:=by
  cases prior with
  | none=>rintro i j p;exact Empty.elim p
  | some g=>intro i j p; rfl

theorem actualStationaryGraphReadMetadataJan02:
    ((explicitIncomingLiftIso prior step U U cut r r' a).stationaryC
      (actualOldHistorySymmetricProjectionIso432 hs U U cut η K a r r' stride)).SameNumerical:=by
  unfold ActualOldColorPathLiftIso432.stationaryC
  apply numerical_mul
  · apply numerical_mul
    · apply numerical_add
      · exact numerical_refl _
      · exact numerical_scale _ (actualHistoryProjectionReadMetadataJan02 hs U cut η K a r r' stride) _
    · exact actualIncomingGraphReadMetadataJan02 U cut a r r' prior step
  · exact actualHistoryProjectionReadMetadataJan02 hs U cut η K a r r' stride

/-- Actual stationary C=(1−P) G P on two physical hybrid
completions. The prior measured state and actual complete
retained physical query agreement are fixed, but the two
ordinal/read maps need not coincide. -/
theorem actualCrossGraphCommonReadJan02(V:Paper.GaugeField N)
    (R:(Paper.Lattice N×Fin 4)→List Read){agree:Read→Prop}
    (h:∀e,(∀b∈R e,agree b)→U e=V e)
    (i j:SpinSite N)
    (p:(actualColorStationaryC (explicitIncomingBank prior step U cut r a)
      (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a)).Path i j)
    (hp:∀b∈(actualColorStationaryC (explicitIncomingBank prior step U cut R a)
      (actualOldHistorySymmetricProjectionBank432 hs U cut η K R stride a)).reads i j
      (((explicitIncomingLiftIso prior step U U cut r R a).stationaryC
        (actualOldHistorySymmetricProjectionIso432 hs U U cut η K a r R stride)).shape i j p),agree b):
    (actualColorStationaryC (explicitIncomingBank prior step U cut r a)
      (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a)).coeff i j p=
    (actualColorStationaryC (explicitIncomingBank prior step V cut r' a)
      (actualOldHistorySymmetricProjectionBank432 hs V cut η K r' stride a)).coeff i j
      (((explicitIncomingLiftIso prior step U V cut r r' a).stationaryC
        (actualOldHistorySymmetricProjectionIso432 hs U V cut η K a r r' stride)).shape i j p):=by
  let P:=fun (W W':Paper.GaugeField N) s t=>
    (explicitIncomingLiftIso prior step W W' cut s t a).stationaryC
      (actualOldHistorySymmetricProjectionIso432 hs W W' cut η K a s t stride)
  let pU:=(P U U r R).shape i j p
  let pV:=(P U V r r').shape i j p
  let E:=actualExplicitRegionalGraphReadJan02 hs cut η K a stride prior step U V R h
  have h0:=actualStationaryGraphReadMetadataJan02 hs U cut η K a r R stride prior step i j p
  have h1:=E.coefficient i j pU hp
  change _=(actualColorStationaryC (explicitIncomingBank prior step V cut R a)
      (actualOldHistorySymmetricProjectionBank432 hs V cut η K R stride a)).coeff i j
      (E.liftIso.shape i j pU) at h1
  rw [actualExplicitRegionalGraphReadIsoJan02] at h1
  have h2:=actualStationaryGraphReadMetadataJan02 hs V cut η K a r' R stride prior step i j pV
  have hsquare:=actualExplicitGraphRegionalSquareJan02 hs U U V V cut η K a r R r' R stride prior step i j p
  rw [←hsquare] at h1
  exact h0.trans (h1.trans h2.symm)

end
end Step17Source.Occupied.Marked

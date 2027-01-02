import ActualOldStationaryPhysicalCurvatureValuePrice432
import ActualOldSignedNativeGroupFaceRead432
import ActualStationaryWardBasedFaceGauge432
import ActualOldC234RawGuardCallbacksJan02

/-! Source-only exact normalized based curvature bridge. The inspected
old normalization theorem unfolds the imported alias to the real
i-Pauli trace. This source uses that same declaration and does not
recreate an untracked numerical alias or assert a fresh strict pass. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

variable {N : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩

/-- The actual normalized author's color coordinate and the original
same native real i-Pauli coordinate are literally the same trace.
No arbitrary normalization from covariance. -/
theorem actualCGuardPaperCurvatureNative (u : Paper.SU2) (a : Fin 3) :
    actualStationaryPaperCurvature u a =
      XuGap.ActualNativeCurvatureChord851.curvature (sourceLink u) a := by
  unfold actualStationaryPaperCurvature XuGap.ActualNativeCurvatureChord851.curvature
    colorCoeff traceReal fundamental
  rw [sourceLink_mat,original_color_basis]

theorem actualCGuardPaperCurvatureChord (u : Paper.SU2) (a : Fin 3) :
    |actualStationaryPaperCurvature u a| ≤ chord (sourceLink u) := by
  rw [actualCGuardPaperCurvatureNative]
  have h1 : (XuGap.ActualNativeCurvatureChord851.curvature (sourceLink u) a)^2 ≤
      ∑ j : Fin 3,(XuGap.ActualNativeCurvatureChord851.curvature (sourceLink u) j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ a)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs]
  exact h1.trans (curvature_chord_le (sourceLink u))

/-- Actual signed read-list append, not a reselected shortest path. -/
theorem actualCGuardPaperReadsAppend (x : Paper.Lattice N) (p q : List Step) :
    actualOccupiedPaperReadList x (p++q) =
      actualOccupiedPaperReadList x p ++
        actualOccupiedPaperReadList (actualOccupiedPaperRouteEnd x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [List.cons_append,actualOccupiedPaperReadList,
      actualOccupiedPaperRouteEnd,ih]

theorem actualCGuardPaperTransportAppend (U : Paper.GaugeField N)
    (x : Paper.Lattice N) (p q : List Step) :
    actualOccupiedPaperTransport U x (p++q) =
      actualOccupiedPaperTransport U x p *
        actualOccupiedPaperTransport U (actualOccupiedPaperRouteEnd x p) q := by
  induction p generalizing x with
  | nil => simp [actualOccupiedPaperTransport,actualOccupiedPaperRouteEnd]
  | cons s p ih =>
    simp only [List.cons_append,actualOccupiedPaperTransport,
      actualOccupiedPaperRouteEnd,ih,mul_assoc]

/-- True four positive physical reads (last two are inverse traversals
but retain their positive stored predecessor keys). -/
theorem actualCGuardPaperPositiveFaceReads (x : Paper.Lattice N)
    (i j : Fin 4) :
    actualOccupiedPaperReadList x [.inl i,.inl j,.inr i,.inr j] =
      [(x,i),(x+Paper.unitStep i,j),(x+Paper.unitStep j,i),(x,j)] := by
  simp only [actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,
    actualOccupiedPaperEnd]
  rw [show x+Paper.unitStep i+Paper.unitStep j-Paper.unitStep i =
    x+Paper.unitStep j by abel]
  simp only [add_sub_cancel_right]

/-- The actual based record's own positive face reads appear in its
complete prefix/face/reverse read list, before any cancellation.
This depends on the original imported actualStationaryBasedReads
definition, not just a closed-route endpoint. -/
theorem actualCGuardBasedFaceReadIncluded (x : Paper.Lattice N)
    (route : List Step) (i j : Fin 4) (s : ℤ) (e : ActualStationaryLink N)
    (he : e ∈ actualOccupiedPaperReadList (actualOccupiedPaperRouteEnd x route)
      [.inl i,.inl j,.inr i,.inr j]) :
    e ∈ actualStationaryBasedReads x ⟨route,.face i j,s⟩ := by
  unfold actualStationaryBasedReads actualStationaryBasedRoute actualStationaryLoopRoute
  rw [actualCGuardPaperReadsAppend,actualCGuardPaperReadsAppend]
  simp only [List.mem_append]
  aesop

theorem actualCGuardSiteAdvanceSymm (cut x : Paper.Lattice N) (i : Fin 4) :
    (siteEquiv N cut).symm (x+Paper.unitStep i) =
      advance ((siteEquiv N cut).symm x) i := by
  apply (siteEquiv N cut).injective
  rw [Equiv.apply_symm_apply,advance_equal,Equiv.apply_symm_apply]

/-- The registered sorted plane agrees exactly with its original
positive plane; no reflection sign is used as a coordinate. -/
theorem actualCGuardRegisteredFaceAxes (cut root : Paper.Lattice N)
    (route : List Step) (p : ActualStationaryPlane) :
    orderedFaceAxis (actualCGuardRegisteredFace cut root route p).2 0 = p.val.1 ∧
    orderedFaceAxis (actualCGuardRegisteredFace cut root route p).2 1 = p.val.2 := by
  constructor
  · simp [actualCGuardRegisteredFace,orderedFaceAxis,Finset.min'_pair,
      min_eq_left p.property.le]
  · simp [actualCGuardRegisteredFace,orderedFaceAxis,Finset.max'_pair,
      max_eq_right p.property.le,show (1:Fin 2)≠0 by decide]

/-- Every four-face positive stored read belongs to the complete
genuine based route list after actual native cut reindexing. -/
theorem actualCGuardBasedFaceNativeReads (cut root : Paper.Lattice N)
    (route : List Step) (plane : ActualStationaryPlane) (s : ℤ) :
    actualOldIncomingFaceLinks432 (actualCGuardRegisteredFace cut root route plane) ⊆
      actualCGuardReadLinks cut (actualStationaryBasedReads root
        ⟨route,.face plane.val.1 plane.val.2,s⟩) := by
  classical
  let x:=actualOccupiedPaperRouteEnd root route
  let y:=(siteEquiv N cut).symm x
  let i:=plane.val.1
  let j:=plane.val.2
  have ha:=actualCGuardRegisteredFaceAxes cut root route plane
  have hread (e : ActualStationaryLink N)
      (he:e ∈ ([(x,i),(x+Paper.unitStep i,j),(x+Paper.unitStep j,i),(x,j)] :
        List (ActualStationaryLink N))) :
      ((siteEquiv N cut).symm e.1,e.2) ∈ actualCGuardReadLinks cut
        (actualStationaryBasedReads root ⟨route,.face i j,s⟩) := by
    unfold actualCGuardReadLinks
    apply Finset.mem_image.mpr
    refine ⟨e,List.mem_toFinset.mpr ?_,rfl⟩
    apply actualCGuardBasedFaceReadIncluded
    rw [actualCGuardPaperPositiveFaceReads]
    exact he
  intro e he
  unfold actualOldIncomingFaceLinks432 at he
  rw [ha.1,ha.2] at he
  change e ∈ ({(y,i),(advance y i,j),(advance y j,i),(y,j)} :
    Finset (Link N.val)) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact hread (x,i) (by simp)
  · simpa [actualCGuardSiteAdvanceSymm,y] using hread (x+Paper.unitStep i,j) (by simp)
  · simpa [actualCGuardSiteAdvanceSymm,y] using hread (x+Paper.unitStep j,i) (by simp)
  · exact hread (x,j) (by simp)

/-- C2's complete actual read list is directly tracked as the flatten
of its two genuine based records. -/
theorem actualC2GuardFaceLinksIncluded (cut : Paper.Lattice N)
    (r : ActualOldLoopC2Record432 N) (j : Fin 2) :
    actualOldIncomingFaceLinks432 (actualC2GuardFace cut r j) ⊆
      actualC2GuardNumericalLinks cut r := by
  classical
  intro e he
  have h:=actualCGuardBasedFaceNativeReads cut r.root (r.route j) (r.plane j) 1 he
  unfold actualCGuardReadLinks at h
  rcases Finset.mem_image.mp h with ⟨p,hp,hpe⟩
  unfold actualC2GuardNumericalLinks actualCGuardReadLinks
  refine Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr ?_,hpe⟩
  unfold actualOldLoopC2Reads432
  apply List.mem_flatten.mpr
  refine ⟨actualStationaryBasedReads r.root (actualOldLoopC2Based432 r j),?_,?_⟩
  · exact List.mem_ofFn.mpr ⟨j,rfl⟩
  · exact List.mem_toFinset.mp hp

/-- The original C3/C4 complete read-list receipt is stated explicitly
in the old output scalar read-agreement source. This consumer retains
that same real registry antecedent and proves its actual native
registered face membership consequence. -/
theorem actualC3GuardFaceLinksIncluded (cut : Paper.Lattice N)
    (r : ActualOrdinaryClassicalC3Record N) (j : Fin 3)
    (hread : ∀ e∈actualStationaryBasedReads r.root
      ⟨r.route j,.face (r.plane j).val.1 (r.plane j).val.2,1⟩,
      e∈actualClassicalC3ReadList r) :
    actualOldIncomingFaceLinks432 (actualC3GuardFace cut r j) ⊆
      actualC3GuardNumericalLinks cut r := by
  classical
  intro e he
  have h:=actualCGuardBasedFaceNativeReads cut r.root (r.route j) (r.plane j) 1 he
  unfold actualCGuardReadLinks at h
  rcases Finset.mem_image.mp h with ⟨p,hp,hpe⟩
  unfold actualC3GuardNumericalLinks actualCGuardReadLinks
  exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr
    (hread p (List.mem_toFinset.mp hp)),hpe⟩

theorem actualC4GuardFaceLinksIncluded (cut : Paper.Lattice N)
    (r : ActualOrdinaryClassicalC4Record N) (j : Fin 4)
    (hread : ∀ e∈actualStationaryBasedReads r.root
      ⟨r.route j,.face (r.plane j).val.1 (r.plane j).val.2,1⟩,
      e∈actualClassicalC4ReadList r) :
    actualOldIncomingFaceLinks432 (actualC4GuardFace cut r j) ⊆
      actualC4GuardNumericalLinks cut r := by
  classical
  intro e he
  have h:=actualCGuardBasedFaceNativeReads cut r.root (r.route j) (r.plane j) 1 he
  unfold actualCGuardReadLinks at h
  rcases Finset.mem_image.mp h with ⟨p,hp,hpe⟩
  unfold actualC4GuardNumericalLinks actualCGuardReadLinks
  exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr
    (hread p (List.mem_toFinset.mp hp)),hpe⟩

/-- The inverse route reads the same actual predecessor bonds in reverse
order and returns the inverse transport. No new physical draw. -/
theorem actualCGuardPaperTransportReverse (U : Paper.GaugeField N)
    (x : Paper.Lattice N) (p : List Step) :
    actualOccupiedPaperTransport U (actualOccupiedPaperRouteEnd x p)
      (actualStationaryReverseRoute p) = (actualOccupiedPaperTransport U x p)⁻¹ := by
  induction p generalizing x with
  | nil => simp [actualOccupiedPaperRouteEnd,actualStationaryReverseRoute,
      actualOccupiedPaperTransport]
  | cons s p ih =>
    simp only [actualStationaryReverseRoute,List.reverse_cons,List.map_append,
      List.map_singleton,actualOccupiedPaperRouteEnd,actualCGuardPaperTransportAppend]
    rw [show p.reverse.map actualStationaryInvertStep =
      actualStationaryReverseRoute p from rfl,ih,actualWardReversePathEnd432]
    rcases s with i|i <;>
      simp [actualStationaryInvertStep,actualOccupiedPaperTransport,
        actualOccupiedPaperEnd] <;> group

theorem actualCGuardPaperPositiveFace (U : Paper.GaugeField N)
    (x : Paper.Lattice N) (i j : Fin 4) :
    actualOccupiedPaperTransport U x [.inl i,.inl j,.inr i,.inr j] =
      Paper.plaquette U x i j := by
  simp only [actualOccupiedPaperTransport,actualOccupiedPaperEnd,Paper.plaquette,mul_one]
  rw [show x+Paper.unitStep i+Paper.unitStep j-Paper.unitStep i =
    x+Paper.unitStep j by abel]
  simp only [add_sub_cancel_right]
  group

/-- The actual based-face holonomy is conjugation of the original
positive native unit face by the actual stored prefix; not merely a
gauge-covariance property. The integer sign is kept in the scalar
read, not a new face location. -/
theorem actualCGuardPaperBasedFace (U : Paper.GaugeField N)
    (x : Paper.Lattice N) (prefix : List Step) (i j : Fin 4) (s : ℤ) :
    actualOccupiedPaperTransport U x (actualStationaryBasedRoute N.val
      ⟨prefix,.face i j,s⟩) =
      actualOccupiedPaperTransport U x prefix *
      Paper.plaquette U (actualOccupiedPaperRouteEnd x prefix) i j *
      (actualOccupiedPaperTransport U x prefix)⁻¹ := by
  unfold actualStationaryBasedRoute actualStationaryLoopRoute
  rw [actualCGuardPaperTransportAppend,actualCGuardPaperTransportAppend,
    actualWardPathEndAppend432,actualWardPositiveFaceClosed432,
    actualCGuardPaperPositiveFace,actualCGuardPaperTransportReverse]
  group

theorem actualCGuardPaperBasedChord (U : Paper.GaugeField N)
    (x : Paper.Lattice N) (prefix : List Step) (i j : Fin 4) (s : ℤ) :
    chord (sourceLink (actualOccupiedPaperTransport U x
      (actualStationaryBasedRoute N.val ⟨prefix,.face i j,s⟩))) =
    chord (sourceLink (Paper.plaquette U
      (actualOccupiedPaperRouteEnd x prefix) i j)) := by
  rw [actualCGuardPaperBasedFace]
  let e := HeldHaar.ownerSourceMulEquiv
  change chord (e (_ * _ * _⁻¹)) = chord (e _)
  rw [e.map_mul,e.map_mul,e.map_inv,nativeChordConjugate]

/-- Original native color read, with its exact actual based-sign and
same literal physical face. This is the fixed factor-one bound. -/
theorem actualCGuardBasedValueChord (U : Paper.GaugeField N)
    (x : Paper.Lattice N) (prefix : List Step) (i j : Fin 4)
    (s : ℤ) (hs : |s|≤1) (c : Fin 3) :
    ‖actualStationaryBasedValue U x ⟨prefix,.face i j,s⟩ c‖ ≤
      chord (sourceLink (Paper.plaquette U
        (actualOccupiedPaperRouteEnd x prefix) i j)) := by
  unfold actualStationaryBasedValue
  rw [norm_mul,Complex.norm_real,Complex.norm_real]
  have hsign : |(s:ℝ)|≤1 := by exact_mod_cast hs
  have hcurv := actualCGuardPaperCurvatureChord
    (actualOccupiedPaperTransport U x
      (actualStationaryBasedRoute N.val ⟨prefix,.face i j,s⟩)) c
  rw [actualCGuardPaperBasedChord] at hcurv
  exact (mul_le_mul hsign hcurv (abs_nonneg _) (by norm_num)).trans
    (by simp)

theorem actualCGuardNativeFaceRead (cut : Paper.Lattice N)
    (U : Config N.val) (root : Paper.Lattice N) (route : List Step)
    (i j : Fin 4) :
    sourceLink (Paper.plaquette (actualNativeFieldToPaper N cut U)
      (actualOccupiedPaperRouteEnd root route) i j) =
    plaquetteGroup U ((siteEquiv N cut).symm
      (actualOccupiedPaperRouteEnd root route)) i j := by
  have h := actualOldNativeGroupSourceFace432 cut
    (actualNativeFieldToPaper N cut U)
    ((siteEquiv N cut).symm (actualOccupiedPaperRouteEnd root route)) i j
  rw [actualNativeFieldToPaper_reindex,Equiv.apply_symm_apply] at h
  exact h.symm

/-- Exact physical native G_X chord receipt is enough when the original
based face is included in its genuine declared complete support. The
proof preserves the original cut, field, route and sign. -/
theorem actualCGuardBasedValueFromNativeGood (cut : Paper.Lattice N)
    (U : Config N.val) (root : Paper.Lattice N) (route : List Step)
    (i j : Fin 4) (s : ℤ) (hs : |s|≤1) (c : Fin 3) (tIn : ℝ)
    (hface : chord (plaquetteGroup U ((siteEquiv N cut).symm
      (actualOccupiedPaperRouteEnd root route)) i j)≤tIn) :
    ‖actualStationaryBasedValue (actualNativeFieldToPaper N cut U)
      root ⟨route,.face i j,s⟩ c‖ ≤ tIn := by
  have h := actualCGuardBasedValueChord
    (actualNativeFieldToPaper N cut U) root route i j s hs c
  rw [actualCGuardNativeFaceRead] at h
  exact h.trans hface

/-- Complete actual C2 based-coordinate bound on the true old good
support. No new face predicate or arbitrary curvature normalization.
Only the actual original declared support receipt remains. -/
theorem actualC2BasedRawGoodBound (cut : Paper.Lattice N)
    (U : Config N.val) (r : ActualOldLoopC2Record432 N) (j : Fin 2)
    (X : Finset (Site N.val)) (tIn : ℝ) (c : Fin 3)
    (hs : actualCGuardEndpoints (actualC2GuardNumericalLinks cut r) ⊆ X)
    (hg : actualOldOccupiedIncomingGood432 U tIn X = true) :
    ‖actualStationaryBasedValue (actualNativeFieldToPaper N cut U)
      r.root (actualOldLoopC2Based432 r j) c‖ ≤ tIn := by
  have hv := actualCGuardGoodFromReadSupport U tIn X
    (actualC2GuardFace cut r j) (actualC2GuardNumericalLinks cut r)
    (actualC2GuardFaceLinksIncluded cut r j) hs hg
  have ha := actualCGuardRegisteredFaceAxes cut r.root (r.route j) (r.plane j)
  change chord (plaquetteGroup U ((siteEquiv N cut).symm
    (actualOccupiedPaperRouteEnd r.root (r.route j)))
    (orderedFaceAxis (actualCGuardRegisteredFace cut r.root (r.route j) (r.plane j)).2 0)
    (orderedFaceAxis (actualCGuardRegisteredFace cut r.root (r.route j) (r.plane j)).2 1))≤tIn at hv
  rw [ha.1,ha.2] at hv
  exact actualCGuardBasedValueFromNativeGood cut U r.root (r.route j)
    (r.plane j).val.1 (r.plane j).val.2 1 (by norm_num) c tIn hv

end Step17Source.Occupied.ExplicitRawC234Jan02

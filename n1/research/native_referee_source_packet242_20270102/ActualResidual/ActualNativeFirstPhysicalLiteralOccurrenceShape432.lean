import ActualNativeLiteralOccurrenceShape432
import ActualFirstNativePrimitiveReadFixedShapeBridge432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000
variable {I J Read:Type}
namespace ActualNativeLiteralOccurrenceShape432
theorem conditional(p:Prop)[dec:Decidable p]
    {A B C D:ActualCountableColorPath I J Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hCD:ActualOldNativeFixedCountableShape432 C D}
    (ha:ActualNativeLiteralOccurrenceShape432 hAB)(hb:ActualNativeLiteralOccurrenceShape432 hCD):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeConditionalShape432 p hAB hCD):=by
  by_cases hp:p
  · have he:p=True:=propext (iff_true_intro hp)
    subst p
    have hd:dec=isTrue True.intro:=Subsingleton.elim _ _
    subst dec
    exact ha
  · have he:p=False:=propext (iff_false_intro hp)
    subst p
    have hd:dec=isFalse (fun h=>h):=Subsingleton.elim _ _
    subst dec
    exact hb
end ActualNativeLiteralOccurrenceShape432

variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualNativeBareBlockLiteralShape432(A B:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeBareBlockShape432 A B rad rm stride a):=
  ⟨rfl,fun _ _ _=>HEq.rfl⟩
theorem actualNativeBareProjectionLiteralShape432(cut:NativeSite n)(U V:Config n)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeBareProjectionShape432 cut U V rm stride a):=by
  unfold actualOldNativeBareProjectionShape432
  dsimp only
  apply ActualNativeLiteralOccurrenceShape432.scale
  apply ActualNativeLiteralOccurrenceShape432.add (ActualNativeLiteralOccurrenceShape432.refl _)
  apply ActualNativeLiteralOccurrenceShape432.scale
  apply ActualNativeLiteralOccurrenceShape432.mul (actualNativeBareBlockLiteralShape432 _ _ _ _ _ _)
  apply ActualNativeLiteralOccurrenceShape432.series
  intro j
  apply ActualNativeLiteralOccurrenceShape432.series
  intro r
  apply ActualNativeLiteralOccurrenceShape432.conditional
  · apply ActualNativeLiteralOccurrenceShape432.mul
    · exact (actualNativeBareBlockLiteralShape432 _ _ _ _ _ _).pow j
    · exact (actualNativeBareBlockLiteralShape432 _ _ _ _ _ _).pow r
  · exact ActualNativeLiteralOccurrenceShape432.refl _

theorem actualNativeSmoothColumnLiteralShape432(L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeSmoothColumnShape432 L hL hn U V cut rm a):=⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem actualNativeBandProjectionLiteralShape432(F G:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeBandProjectionShape432 F G U V cut η K rm stride a):=by
  unfold actualOldNativeBandProjectionShape432
  apply ActualNativeLiteralOccurrenceShape432.scale
  apply ActualNativeLiteralOccurrenceShape432.add (ActualNativeLiteralOccurrenceShape432.refl _)
  apply ActualNativeLiteralOccurrenceShape432.mul
  · exact ⟨rfl,fun _ _ _=>HEq.rfl⟩
  · apply ActualNativeLiteralOccurrenceShape432.series
    intro k
    exact (show ActualNativeLiteralOccurrenceShape432 (actualOldNativeBandErrorShape432 F G U V cut η K rm stride a) from
      ⟨rfl,fun _ _ _=>HEq.rfl⟩).pow k

theorem actualNativeCorrectorLiteralShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ ξ:ℂ)
    (U V:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeCorrectorShape432 W L hW hL hn ζ ξ U V cut rm a):=⟨rfl,fun _ _ _=>HEq.rfl⟩

variable {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
theorem actualNativeAFLiteralShape432{h:ActualOldNativeFixedCountableShape432 S S'}(ha:ActualNativeLiteralOccurrenceShape432 h)(z w:ℂ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeAFShape432 h z w):=by
  constructor
  · funext i j;cases i with
    | inl i=>rfl
    | inr i=>exact ha.path_apply j i.val
  · intro i j p
    cases i with
    | inl i=>rfl
    | inr i=>exact ha.occurrence j i.val p

theorem actualNativeAGLiteralShape432{h:ActualOldNativeFixedCountableShape432 S S'}(ha:ActualNativeLiteralOccurrenceShape432 h)(z w:ℂ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeAGShape432 h z w):=by
  constructor
  · funext i j;cases i with
    | inl i=>exact ha.path_apply i.val j
    | inr i=>rfl
  · intro i j p
    cases i with
    | inl i=>exact ha.occurrence i.val j p
    | inr i=>rfl

variable {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {A A':ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
theorem actualNativeGramLiteralShape432
    {hS:ActualOldNativeFixedCountableShape432 S S'}{hP:ActualOldNativeFixedCountableShape432 P P'}
    {hB:ActualOldNativeFixedCountableShape432 B B'}{hH:ActualOldNativeFixedCountableShape432 H H'}
    (hs:ActualNativeLiteralOccurrenceShape432 hS)(hp:ActualNativeLiteralOccurrenceShape432 hP)
    (hb:ActualNativeLiteralOccurrenceShape432 hB)(hh:ActualNativeLiteralOccurrenceShape432 hH)(z w:ℂ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeGramShape432 hS hP hB hH z w):=by
  exact (((actualNativeAFLiteralShape432 hs z w).mul hb).mul hp).mul
      (((actualNativeAFLiteralShape432 hs (star z) (star w)).mul hb).adj) |>.add
    (((actualNativeAGLiteralShape432 hs z w).mul ((ActualNativeLiteralOccurrenceShape432.refl _).add (hh.scale (-1) (-1)))).mul
      ((actualNativeAGLiteralShape432 hs (star z) (star w)).adj))

theorem actualNativeCompressionProductLiteralShape432
    {hS:ActualOldNativeFixedCountableShape432 S S'}{hP:ActualOldNativeFixedCountableShape432 P P'}
    {hB:ActualOldNativeFixedCountableShape432 B B'}{hH:ActualOldNativeFixedCountableShape432 H H'}
    {hA:ActualOldNativeFixedCountableShape432 A A'}
    (hs:ActualNativeLiteralOccurrenceShape432 hS)(hp:ActualNativeLiteralOccurrenceShape432 hP)
    (hb:ActualNativeLiteralOccurrenceShape432 hB)(hh:ActualNativeLiteralOccurrenceShape432 hH)
    (ha:ActualNativeLiteralOccurrenceShape432 hA)(z w ζ ξ:ℂ):
    ActualNativeLiteralOccurrenceShape432 (actualOldNativeCompressionProductShape432 hS hP hB hH hA z w ζ ξ):=
  ((actualNativeGramLiteralShape432 hs hp hb hh z w).add ((ActualNativeLiteralOccurrenceShape432.refl _).scale (-ζ) (-ξ))).mul ha

theorem actualNativeFirstPhysicalProductLiteralShape432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(rX rF:Link n→List Read)(rC:Link m→List Read)
    (U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)(z w ζ ξ:ℂ):
    ActualNativeLiteralOccurrenceShape432
      (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC U V W U' V' W' z w ζ ξ):=
  actualNativeCompressionProductLiteralShape432
    (actualNativeSmoothColumnLiteralShape432 L hL hn U U' cutF rX a)
    (actualNativeBareProjectionLiteralShape432 cutF V V' rF 1 a)
    (ActualNativeLiteralOccurrenceShape432.refl _)
    (actualNativeBandProjectionLiteralShape432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W W' cutC η K rC L a)
    (actualNativeCorrectorLiteralShape432 1 L (by decide) hL hn ζ ξ U U' cutF rX a) z w ζ ξ

theorem actualNativeFirstPhysicalResidualLiteralShape432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(rX rF:Link n→List Read)(rC:Link m→List Read)
    (U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)(z w ζ ξ:ℂ):
    ActualNativeLiteralOccurrenceShape432
      (actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a rX rF rC U V W U' V' W' z w ζ ξ):=
  let h:=actualNativeFirstPhysicalProductLiteralShape432 L hL hn cutF cutC η K a rX rF rC U V W U' V' W' z w ζ ξ
  ⟨h.path_eq,h.occurrence⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeBareProjectionLiteralShape432
#print axioms Step17Source.Occupied.Marked.actualNativeFirstPhysicalProductLiteralShape432
#print axioms Step17Source.Occupied.Marked.actualNativeFirstPhysicalResidualLiteralShape432

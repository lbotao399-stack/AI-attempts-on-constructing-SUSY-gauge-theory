import ActualOldHistorySymLiteralGraphShapeRead432
import ActualRootContourPathReadAgreement432

/-! Actual contour motion changes only the scalar ζ in the
literal corrector and Gram subtraction. The full raw labels,
all transformed reads and added canonical comparison route
are invariant. This is a structural read theorem, not
coefficient equality between different contour values.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldColorPathLiftIso432
open scoped BigOperators Matrix
noncomputable section
variable {I J K Read:Type}
def ActualOldShapePreservesReads432 {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B):Prop:=
  ∀i j p,A.reads i j p=B.reads i j (u.shape i j p)

namespace ActualOldShapePreservesReads432
variable {A B:ActualCountableColorPath I J Read}{u:ActualOldColorPathLiftIso432 A B}
theorem refl(A:ActualCountableColorPath I J Read):
    ActualOldShapePreservesReads432 (ActualOldColorPathLiftIso432.refl A):=by intro i j p;rfl
theorem scale(h:ActualOldShapePreservesReads432 u)(z w:ℂ):
    ActualOldShapePreservesReads432 (u.scale z w):=h
theorem adj(h:ActualOldShapePreservesReads432 u):
    ActualOldShapePreservesReads432 u.adj:=fun i j p=>congrArg List.reverse (h j i p)
theorem add{A' B':ActualCountableColorPath I J Read}{v:ActualOldColorPathLiftIso432 A' B'}
    (h:ActualOldShapePreservesReads432 u)(g:ActualOldShapePreservesReads432 v):
    ActualOldShapePreservesReads432 (u.add v):=by
  intro i j p
  cases p with
  | inl p=>exact h i j p
  | inr p=>exact g i j p
theorem mul{A' B':ActualCountableColorPath J K Read}{v:ActualOldColorPathLiftIso432 A' B'}
    (h:ActualOldShapePreservesReads432 u)(g:ActualOldShapePreservesReads432 v):
    ActualOldShapePreservesReads432 (u.mul v):=by
  intro i j p
  exact congrArg₂ List.append (h i p.1 p.2.1) (g p.1 j p.2.2)
theorem series{A B:ℕ→ActualCountableColorPath I J Read}{u:∀n,ActualOldColorPathLiftIso432 (A n) (B n)}
    (h:∀n,ActualOldShapePreservesReads432 (u n))(z w:ℕ→ℂ):
    ActualOldShapePreservesReads432 (ActualOldColorPathLiftIso432.series u z w):=
  fun i j p=>h p.1 i j p.2
theorem pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}{u:ActualOldColorPathLiftIso432 A B}
    (h:ActualOldShapePreservesReads432 u)(n:ℕ):ActualOldShapePreservesReads432 (u.pow n):=by
  induction n with
  | zero=>exact refl _
  | succ n ih=>exact mul h ih

variable {N M:ℕ+}{A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {u:ActualOldColorPathLiftIso432 A B}
theorem spinSpatial(h:ActualOldShapePreservesReads432 u)(k:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualOldShapePreservesReads432 (u.spinSpatial k t):=fun i j p=>h _ _ p.2.2
theorem spinReality(h:ActualOldShapePreservesReads432 u):
    ActualOldShapePreservesReads432 u.spinRealityImage:=fun i j p=>h _ _ p.2.2
theorem spinRealityAverage(h:ActualOldShapePreservesReads432 u):
    ActualOldShapePreservesReads432 u.spinRealityAverage:=scale (add h (spinReality h)) (1/2) (1/2)
end ActualOldShapePreservesReads432

variable {N M:ℕ+}
open ActualOldShapePreservesReads432
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X:Paper.GaugeField N)(U:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)

/-- Same actual field and read map: signed pulled route
read lists are identically retained at every h/physical
spin label; the shape power recursion acts only on index. -/
theorem actualOldHistorySymProjectionSelfReads432
    {N:ℕ+}(hist:List ActualSmoothOccupiedStep)(V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ):
    ActualOldShapePreservesReads432
      (actualOldHistorySymmetricProjectionIso432 hist V V cut η K a r r stride):=by
  have hn:∀h:ActualStationaryHChannel,ActualOldShapePreservesReads432
      (actualOldHistorySignedFullSignSummandIso432 hist V V cut η K a r r stride h):=by
    intro h
    let t:Paper.Lattice N:=0
    let T:ActualOldColorPathLiftIso432
        (actualOldHistoryBandTransportBank432 hist (actualStationaryHPullField h t V)
          (actualOldSignedPhysicalPulledCut432 h t cut) (r∘actualStationaryHPositiveRead h t) stride a)
        _:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
    let E:ActualOldColorPathLiftIso432
        (actualOldHistoryBandErrorBank432 hist (actualStationaryHPullField h t V)
          (actualOldSignedPhysicalPulledCut432 h t cut) η K (r∘actualStationaryHPositiveRead h t) stride a)
        _:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
    have hT:ActualOldShapePreservesReads432 T:=by intro i j p;rfl
    have hE:ActualOldShapePreservesReads432 E:=by intro i j p;rfl
    exact scale (spinSpatial (mul hT (series (fun n=>pow hE n)
      actualBandBinomialCoefficient actualBandBinomialCoefficient)) h t) _ _
  have hA:ActualOldShapePreservesReads432
      (actualOldHistoryAxisFullSignAverageIso432 hist V V cut η K a r r stride):=
    fun i j p=>hn p.1 i j p.2
  exact scale (add (refl _) (spinRealityAverage (scale (add hA (adj hA)) (1/2) (1/2)))) (1/2) (1/2)

theorem actualOldHistorySymContourRawReads432(z ζ ξ:ℂ):
    ActualOldShapePreservesReads432
      (actualOldHistorySymCurrentProductIso432 hs s X X U U cutF cutC η K a rX rX rC rC
        Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ):=by
  let S:=actualOldHistoryCurrentS432 s X cutF a rX
  let uS:ActualOldColorPathLiftIso432 S S:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hs0:ActualOldShapePreservesReads432 uS:=by intro i j p;rfl
  have hAF:ActualOldShapePreservesReads432 (uS.AF z z):=by
    intro i j p
    cases i with
    | inl q=>rfl
    | inr q=>exact adj hs0 q.val j p
  have hAFs:ActualOldShapePreservesReads432 (uS.AF (star z) (star z)):=by
    intro i j p
    cases i with
    | inl q=>rfl
    | inr q=>exact adj hs0 q.val j p
  have hAG:ActualOldShapePreservesReads432 (uS.AG z z):=by
    intro i j p
    cases i with
    | inl q=>exact hs0 q.val j p
    | inr q=>rfl
  have hAGs:ActualOldShapePreservesReads432 (uS.AG (star z) (star z)):=by
    intro i j p
    cases i with
    | inl q=>exact hs0 q.val j p
    | inr q=>rfl
  have hP:=actualOldHistorySymProjectionSelfReads432 η K a hs X cutF rX 1
  have hH:=actualOldHistorySymProjectionSelfReads432 η K a (hs++[s]) U cutC rC s.L
  let hB:=add (refl _) (mul (mul (add (refl _) (scale hP (-1) (-1))) (refl Gin)) hP)
  let Aζ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ X cutF rX a
  let Aξ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ X cutF rX a
  let uA:ActualOldColorPathLiftIso432 Aζ Aξ:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hA:ActualOldShapePreservesReads432 uA:=by intro i j p;rfl
  exact mul (add
    (add (mul (mul (mul hAF hB) hP) (adj (mul hAFs hB)))
      (mul (mul hAG (add (refl _) (scale hH (-1) (-1)))) (adj hAGs)))
    (scale (refl _) (-ζ) (-ξ))) hA

theorem actualOldHistorySymContourResidualReads432(z ζ ξ:ℂ):
    ActualOldShapePreservesReads432
      (actualOldHistorySymCompressionResidualBetweenIso432 hs s X X U U cutF cutC η K a
        rX rX rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ):=by
  let h:=actualOldHistorySymContourRawReads432 hs s X U cutF cutC η K a rX rC Gin z ζ ξ
  intro i j p
  unfold actualOldHistorySymCompressionResidualExplicitIso432 actualCompressionGroupedResidual
  rw [h i j p]
  rw [(actualOldHistorySymCurrentProductIso432 hs s X X U U cutF cutC η K a
    rX rX rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ).lift i j p]

theorem actualOldHistorySymContourResolventReads432(z ζ ξ:ℂ):
    ActualOldShapePreservesReads432
      (actualOldHistorySymCompressionResolventBetweenIso432 hs s X X U U cutF cutC η K a
        rX rX rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z ζ ξ):=by
  let Aζ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ X cutF rX a
  let Aξ:=actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ X cutF rX a
  let uA:ActualOldColorPathLiftIso432 Aζ Aξ:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hA:ActualOldShapePreservesReads432 uA:=by intro i j p;rfl
  have hE:=actualOldHistorySymContourResidualReads432 hs s X U cutF cutC η K a rX rC Gin z ζ ξ
  exact mul hA (series (fun n=>pow hE n) (fun _=>1) (fun _=>1))

end Step17Source.Occupied.Marked

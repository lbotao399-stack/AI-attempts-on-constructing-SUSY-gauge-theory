import SelectedSector.Odd
import XuGap.ActualCommonFaithfulChart
import XuGap.NativeActualChiralScalarPoint947

/-! One common algebra on the actual classes. The anomaly, B-star
and chiral anchors below are constructed from these very labels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W}
variable {s : W}

structure Current (Q bar : Fin 2 → Module.End ℂ W) (s : W) where
  π : Bool → Module.End ℂ W
  M : W →ₛₗ[starRingEnd ℂ] W
  J : Fin 2 → Fin 2 → W
  one : W
  B : W
  cX : ℂ
  c₀ : ℂ
  nonzero : cX ≠ 0
  real : ∀ i j, M (J i j) = J j i
  chiral : ∀ j, bar j s = 0
  ward : ∀ i, bar 1 (J i 0) - bar 0 (J i 1) = cX • Q i s
  curl : (-1/(2*cX):ℂ) •
    (actualCommonClassDeriv Q bar 1 0 (bar 0 (J 0 0)) -
     actualCommonClassDeriv Q bar 0 0 (bar 0 (J 1 0))) = bar 1 B
  live : bar 1 B ≠ 0
  evenB : π false B = B
  evenJ : ∀ i j, π false (J i j) = J i j
  evenS : π false s = s

structure Laws (J : Current Q bar s) (F : ContinuumFields S.resolution (Bool × W)) where
  tags : Tags F Q bar
  faithful : Detect tags J.π
  star : ∀ p w, F.conjugate (p,w) = (p,J.M w)
  one : ∀ f : OriginalRealCompactTest, tags.R f false J.one = (∫ x, f.val x) • 1

variable {J : Current Q bar s} (N : Laws J F)

include N in
theorem Laws.real (i j : Fin 2) : F.conjugate (false,J.J i j) = (false,J.J j i) := by
  rw [N.star,J.real]

def Laws.anchors : ActualFreeFZAnchors F :=
  actualFreeFZAnchors_fromCommonClasses F N.tags.K N.tags.R N.tags.read N.tags.parity
    Q bar N.tags.hq N.tags.hb s J.J N.real J.cX J.c₀ J.nonzero J.chiral J.ward
    (J.M s) J.one J.B (N.star _ _) N.one J.curl

def Laws.closure : ActualFreeLabelClosure F :=
  ActualFreeLabelClosure.fromTagged F N.tags.parity N.tags.R N.tags.read

theorem Laws.scalar (f : OriginalRealCompactTest) :
    (F.smear (false,s) f.val).act = (N.anchors.fz f).scalar := rfl

theorem Laws.label (i j : Fin 2) : N.anchors.J i j = Finsupp.single (false,J.J i j) 1 := rfl

variable {L : Type} [Group L] [TopologicalSpace L] {U : Raw S W L}

theorem Laws.odd (n : Laws J U.fields) : U.odd :=
  n.faithful.odd J.B J.evenB J.live

variable {Λ : Type} [MeasurableSpace Λ] {Y : Type} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] {V : JointSpectrum Y}
    {G : ContinuumFields V.resolution (Bool × W)} {C : Common V G Λ}
    (n : Laws J U.fields) (e : Eligible C S U.fields)

include n e in
def Laws.registry : ActualRNU18Registry S W L := U.registry e n.odd

def Laws.sector : ContinuumSector S L (Bool × W) := (n.registry e).sector

theorem Laws.same : (n.sector e).fields = U.fields ∧
    (n.sector e).action = U.A.action ∧
    (n.registry e).scalar (false,s) = point U.fields (false,s) := ⟨rfl,rfl,rfl⟩

theorem Laws.pure (X : H →L[ℂ] H)
    (h : GraphComm S.resolution.dense ((n.sector e).fields.fields univ) X) :
    ∃ c : ℂ, X = c • 1 := by
  have h₀ := actualRNSelectedGood U.fields U.A U.a U.z (U.bare n.odd)
    (fun i => words U.fields (C.r i)) e.dense e.word
  exact h₀.pureComm X h

#print axioms XuGap.SelectedSector.Current
#print axioms XuGap.SelectedSector.Laws
#print axioms XuGap.SelectedSector.Laws.real
#print axioms XuGap.SelectedSector.Laws.anchors
#print axioms XuGap.SelectedSector.Laws.closure
#print axioms XuGap.SelectedSector.Laws.scalar
#print axioms XuGap.SelectedSector.Laws.label
#print axioms XuGap.SelectedSector.Laws.odd
#print axioms XuGap.SelectedSector.Laws.registry
#print axioms XuGap.SelectedSector.Laws.sector
#print axioms XuGap.SelectedSector.Laws.same
#print axioms XuGap.SelectedSector.Laws.pure
end XuGap.SelectedSector

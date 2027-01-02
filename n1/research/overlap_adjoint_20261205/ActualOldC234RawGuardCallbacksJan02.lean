import ActualOldOccupiedPhysicalGuardedPrior432
import B7ActualOldChronologicalOneUsedLoopC2432
import B7ActualOldChronologicalOneUsedClassical432
import ActualStationaryWardBasedFaceGauge432

/-! Source candidate, not strict replay. Reuse actual original Bad(U),
complete incident reads, same A.rawNative and held physical radius.
No generic stage-field replacement, independent callback values,
or declaration of the untracked native curvature normalization. -/

noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02

open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

variable {N : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩

/-- Actual based elementary face is evaluated at the end of its true
stored Paper prefix, then pulled back through the same actual physical
site equivalence used by actualNativeFieldToPaper. Its increasing axes
are the original sorted physical plane. -/
def actualCGuardRegisteredFace (cut root : Paper.Lattice N)
    (route : List Step) (plane : ActualStationaryPlane) :
    RegisteredFace N.val :=
  ((siteEquiv N cut).symm (actualOccupiedPaperRouteEnd root route),
    ⟨{plane.val.1,plane.val.2},Finset.card_pair (ne_of_lt plane.property)⟩)

def actualC2GuardFace (cut : Paper.Lattice N)
    (r : ActualOldLoopC2Record432 N) (j : Fin 2) : RegisteredFace N.val :=
  actualCGuardRegisteredFace cut r.root (r.route j) (r.plane j)

def actualC3GuardFace (cut : Paper.Lattice N)
    (r : ActualOrdinaryClassicalC3Record N) (j : Fin 3) : RegisteredFace N.val :=
  actualCGuardRegisteredFace cut r.root (r.route j) (r.plane j)

def actualC4GuardFace (cut : Paper.Lattice N)
    (r : ActualOrdinaryClassicalC4Record N) (j : Fin 4) : RegisteredFace N.val :=
  actualCGuardRegisteredFace cut r.root (r.route j) (r.plane j)

/-- Same actual physical site reindexing for every genuine positive-link
read. This is for support and predicate geometry only; original ordered
path lists are retained by the numerical record. -/
def actualCGuardReadLinks (cut : Paper.Lattice N)
    (rs : List (ActualStationaryLink N)) : Finset (Link N.val) := by
  classical
  exact rs.toFinset.image (fun e => ((siteEquiv N cut).symm e.1,e.2))

def actualC2GuardNumericalLinks (cut : Paper.Lattice N)
    (r : ActualOldLoopC2Record432 N) : Finset (Link N.val) :=
  actualCGuardReadLinks cut (actualOldLoopC2Reads432 r)

def actualC3GuardNumericalLinks (cut : Paper.Lattice N)
    (r : ActualOrdinaryClassicalC3Record N) : Finset (Link N.val) :=
  actualCGuardReadLinks cut (actualClassicalC3ReadList r)

def actualC4GuardNumericalLinks (cut : Paper.Lattice N)
    (r : ActualOrdinaryClassicalC4Record N) : Finset (Link N.val) :=
  actualCGuardReadLinks cut (actualClassicalC4ReadList r)

def actualCGuardEndpoints (rs : Finset (Link N.val)) :
    Finset (Site N.val) := by
  classical
  exact rs.biUnion (fun e => {e.1,advance e.1 e.2})

theorem actualCGuardEndpoints_mono {A B : Finset (Link N.val)}
    (h : A ⊆ B) : actualCGuardEndpoints A ⊆ actualCGuardEndpoints B := by
  classical
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨e,he,hx⟩
  exact Finset.mem_biUnion.mpr ⟨e,h he,hx⟩

/-- All four actual corners of a based positive face, including its
opposite corner, are endpoints of its exact native positive links. -/
theorem actualCGuardFaceVerticesCovered (p : RegisteredFace N.val) :
    actualOldIncomingFaceVertices432 p ⊆
    actualCGuardEndpoints (actualOldIncomingFaceLinks432 p) := by
  classical
  intro x hx
  let μ := orderedFaceAxis p.2 0
  let ν := orderedFaceAxis p.2 1
  change x ∈ ({p.1,advance p.1 μ,advance p.1 ν,
    advance (advance p.1 μ) ν} : Finset (Site N.val)) at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Finset.mem_biUnion.mpr ⟨(p.1,μ),by simp [actualOldIncomingFaceLinks432,μ,ν],by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨(p.1,μ),by simp [actualOldIncomingFaceLinks432,μ,ν],by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨(p.1,ν),by simp [actualOldIncomingFaceLinks432,μ,ν],by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨(advance p.1 μ,ν),by simp [actualOldIncomingFaceLinks432,μ,ν],by simp⟩

/-- Native old good predicate yields the physical chord inequality for
each possible incident face on the whole original declared support.
Strict bad >t leaves equality good. -/
theorem actualCGuardGoodChord (U : Config N.val) (tIn : ℝ)
    (X : Finset (Site N.val)) (p : RegisteredFace N.val)
    (x : Site N.val) (hx : x∈X)
    (hp : x∈actualOldIncomingFaceVertices432 p)
    (hg : actualOldOccupiedIncomingGood432 U tIn X = true) :
    chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0)
      (orderedFaceAxis p.2 1)) ≤ tIn := by
  classical
  have H : ∀ x∈X, actualOldIncomingFlagBad432 U tIn x=false := by
    have h := hg
    unfold actualOldOccupiedIncomingGood432 at h
    exact of_decide_eq_true h
  have hbad := H x hx
  unfold actualOldIncomingFlagBad432 at hbad
  have hn : ¬ (∃ p : RegisteredFace N.val,
      x∈actualOldIncomingFaceVertices432 p ∧
      tIn < chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0)
        (orderedFaceAxis p.2 1))) := of_decide_eq_false hbad
  exact le_of_not_gt (fun hb => hn ⟨p,hp,hb⟩)

/-- No separate asserted good flag for C. The registered face-link
inclusion in the genuine complete numeric record is the original
source dependency still to be checked from its imported based route.
The exact old support must contain those links' endpoints. -/
theorem actualCGuardGoodFromReadSupport (U : Config N.val) (tIn : ℝ)
    (X : Finset (Site N.val)) (p : RegisteredFace N.val)
    (numerical : Finset (Link N.val))
    (hface : actualOldIncomingFaceLinks432 p ⊆ numerical)
    (hs : actualCGuardEndpoints numerical ⊆ X)
    (hg : actualOldOccupiedIncomingGood432 U tIn X = true) :
    chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0)
      (orderedFaceAxis p.2 1)) ≤ tIn := by
  have hp : p.1∈actualOldIncomingFaceVertices432 p := by
    simp [actualOldIncomingFaceVertices432]
  have hx : p.1∈X := hs ((actualCGuardEndpoints_mono hface)
      (actualCGuardFaceVerticesCovered p hp))
  exact actualCGuardGoodChord U tIn X p p.1 hx hp hg

variable {I RR Q : Type} [Fintype I] [DecidableEq I] [Fintype RR]
variable (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)

/-- True selected old support and all potential U inputs, not just
numerical face reads or current nonzero branches. The hard roster is
computed from the actual A.w.loc coordinate image. Its identification
with all regular active links is an explicit actual source receipt;
for the original ordinary active-column window this is its true
coordinate registry. -/
structure ActualCRawGuardGeometry where
  support : Q → Finset (Site N.val)
  numerical : Q → Finset (Link N.val)
  allPotentialU : Q → Finset (Link N.val)
  numericalIn : ∀ q, numerical q ⊆ allPotentialU q
  endpointIn : ∀ q, actualCGuardEndpoints (numerical q) ⊆ support q
  goodReadsIn : ∀ q, actualOldOccupiedIncomingGoodReads432 (support q) ⊆ allPotentialU q
  completeUsed : ∀ q i, (A.w.loc i).1 ∈ allPotentialU q → i ∈ A.used

/-- Exactly the distinct regular physical coordinate inputs within
the complete potential source list, including its true bad tests. -/
def actualCRawHardLinks (R : ActualCRawGuardGeometry A (Q:=Q))
    (q : Q) : Finset (Link N.val) := by
  classical
  exact (R.allPotentialU q).filter fun e => ∃ i : I,(A.w.loc i).1=e

theorem actualCRawHardUses (R : ActualCRawGuardGeometry A (Q:=Q)) (q : Q)
    (e : Link N.val) (he : e ∈ actualCRawHardLinks A R q)
    (i : I) (hi : (A.w.loc i).1=e) : i∈A.used := by
  classical
  apply R.completeUsed q i
  rw [hi]
  exact (Finset.mem_filter.mp he).1

def actualCRawGood (R : ActualCRawGuardGeometry A (Q:=Q))
    (tIn : ℝ) (q : Q) (z : A.used → ℝ) : Bool :=
  actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (R.support q)

def actualCRawHard (R : ActualCRawGuardGeometry A (Q:=Q))
    (χhard : Link N.val → ℝ → ℝ) (q : Q) (z : A.used → ℝ) : ℝ :=
  actualOldOccupiedHardProduct432 A χhard (actualCRawHardLinks A R q) z

theorem actualCRawGoodReadEq (R : ActualCRawGuardGeometry A (Q:=Q))
    (tIn : ℝ) (q : Q) (z z' : A.used → ℝ)
    (h : ∀ e∈R.allPotentialU q,A.rawNative z e=A.rawNative z' e) :
    actualCRawGood A R tIn q z=actualCRawGood A R tIn q z' := by
  unfold actualCRawGood
  exact actualOldOccupiedIncomingGoodReadEq432 _ _ _ _
    (fun e he => h e (R.goodReadsIn q he))

theorem actualCRawHardBounds (R : ActualCRawGuardGeometry A (Q:=Q))
    (χhard : Link N.val → ℝ → ℝ) (q : Q) (z : A.used → ℝ)
    (hχ : ∀ e r,0≤χhard e r ∧ χhard e r≤1) :
    0≤actualCRawHard A R χhard q z ∧ actualCRawHard A R χhard q z≤1 := by
  unfold actualCRawHard actualOldOccupiedHardProduct432
  constructor
  · exact Finset.prod_nonneg (fun e _ => (hχ e _).1)
  · calc
      _ ≤ ∏ e∈actualCRawHardLinks A R q,(1:ℝ) :=
        Finset.prod_le_prod (fun e _ => (hχ e _).1)
          (fun e _ => (hχ e _).2)
      _ = 1 := by simp

/-- Use these actualCRawGood and actualCRawHard on K2/K3/K4 of the
old compiler with the literal geometry above. They preserve the original
held coordinate source, and no arbitrary extra scalar numerical
callback is supplied. The complete declared-X/regular source and
imported actual native color bound remain real premises. -/
end ExplicitRawC234Jan02
end Step17Source.Occupied

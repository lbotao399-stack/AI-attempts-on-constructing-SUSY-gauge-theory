import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldNativeOrderedPlaquetteChord432
import ActualOldNativePhysicalIncidentGeometryUnified432

/-! Actual original unaffected anchor predicate (primary Lemma10.3,
p117), using the actual registered fine positive faces and noise links,
their actual incident-site sets, and the original raw chord threshold.
No generic hWeak input, output flags or arbitrary external sector
data. The original source checks no input >T in the stated incident
radius; this does not imply a small-field branch outside that radius. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site

def actualOldNativeUnaffectedAnchor432(q:RawSite M.val)(R T:ℝ):Prop:=
  (¬∃p:RegisteredFace N.val,T<chord ((X).fineGroup p) ∧
    ∃y∈physicalFineIncident X step.L p, (nativeSupDist (toNativeSite q) y:ℝ)≤R) ∧
  (¬∃b:RegisteredBond M.val,T<chord ((X).noiseGroup b) ∧
    ∃y∈physicalNoiseIncident X b, (nativeSupDist (toNativeSite q) y:ℝ)≤R)

/-- Original positive physical face type: actual unordered pair
of distinct axes with the original lower/upper order. -/
def actualOldNativeComparisonPositiveFace432 (i j:Fin 4)(h:i<j):HistTwo:=
  ⟨{i,j},Finset.card_pair (ne_of_lt h)⟩

theorem actualOldNativeComparisonPositiveFaceAxes432(i j:Fin 4)(h:i<j):
    orderedFaceAxis (actualOldNativeComparisonPositiveFace432 i j h) 0=i ∧
    orderedFaceAxis (actualOldNativeComparisonPositiveFace432 i j h) 1=j:=by
  constructor
  · simp [orderedFaceAxis,actualOldNativeComparisonPositiveFace432,Finset.min'_pair,min_eq_left h.le]
  · simp [orderedFaceAxis,actualOldNativeComparisonPositiveFace432,Finset.max'_pair,max_eq_right h.le,
      show (1:Fin 2)≠0 by decide]

theorem actualOldNativeUnaffectedFinePlaquette432(q:RawSite M.val)(R T:ℝ)(hT:0≤T)
    (h:actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q R T)
    (z:RawSite N.val)(hz:(nativeSupDist (toNativeSite q)
      (nativeCenteredParent (m:=M.val) step.L z):ℝ)≤R):
    ∀i j:Fin 4,chord (plaquetteGroup U z i j)≤T:=by
  apply actualOldNativeOrderedPlaquetteChord432 U z T hT
  intro i j hij
  by_contra hh
  let p:RegisteredFace N.val:=(z,actualOldNativeComparisonPositiveFace432 i j hij)
  obtain ⟨hi,hj⟩:=actualOldNativeComparisonPositiveFaceAxes432 i j hij
  have hp:((X).fineGroup p)=plaquetteGroup U z i j:=by
    change plaquetteGroup U z (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)=_
    rw [hi,hj]
  apply h.1
  refine ⟨p,?_,nativeCenteredParent step.L z,?_,hz⟩
  · rw [hp]; exact lt_of_not_ge hh
  · simp [physicalFineIncident,registeredOrdinaryInput,p]

theorem actualOldNativeUnaffectedNoiseRead432(q:RawSite M.val)(R T:ℝ)
    (h:actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q R T)
    (e:Link M.val)(he:(nativeSupDist (toNativeSite q) (toNativeSite e.1):ℝ)≤R):
    chord (W e*(Q e)⁻¹)≤T:=by
  by_contra hh
  apply h.2
  refine ⟨e,?_,toNativeSite e.1,?_,he⟩
  · exact lt_of_not_ge hh
  · simp [physicalNoiseIncident,registeredOrdinaryInput]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnaffectedFinePlaquette432
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnaffectedNoiseRead432

# Source-only Lean candidate: ActualRouteRestrictedWick432.lean

Materialize this as an independent file in d01-target-native, using the exact strict v348 OriginalActualWickAllOutputBound851 dependency and ActualChronologicalWickRouteJoin432. No compiler ran in read-only state. This is the actual chosen-route coefficient, not a new Wick sum on each chart. Local charts can have different used coordinate types. The explicit global canonical open-list coefficient incorporates the open shuffle, so only one actual t.sign and no separate local Wick sign occur. The actual graph specialization proves sends remain in the same owner, and the exact split equivalence preserves dependent original slot indices. Actual complete owner factor and covariance/reference/instruction Fubini are existing physical source; the code below receives those scalar factors/measure on each local component (not arbitrary full Wick vectors). The remaining exact inverse for unrestricted independently valid local matchings into the global recursive roster is described after the source; no claim that that last step is native already.

```lean
import ActualChronologicalWickRouteJoin432
import ActualChronologicalCountableOutput432
import OriginalActualWickAllOutputBound851

noncomputable section
namespace Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
open Step17Source.Occupied.HardTwo
open XuGap.MagneticGrid XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851
  XuGap.ActualWickRecordCoverage851 XuGap.ActualWickRecordDecoration851
  XuGap.ActualWickUniqueness851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualSignedWickAssignmentRead851 XuGap.ActualGeneratedPathRow851
  XuGap.ActualExteriorCoefficientRead851 XuGap.ActualCanonicalOpenWord851
  XuGap.ActualOrderedPathProduct851
open OriginalActualCompletePathMatrix948
open MeasureTheory
open scoped BigOperators

variable {n : ℕ} {Out : Type*} [LinearOrder Out] [Fintype Out]
variable {O : Fin n → Type} [∀i, Fintype (O i)]
variable {P : (i : Fin n) → Fin n → Type} [∀i j, Fintype (P i j)]
local notation "Choice" => SlotChoice (O:=O) (P:=P)

structure ChosenRoute (O : Fin n → Type) (P : (i : Fin n) → Fin n → Type)
    [∀i, Fintype (O i)] [∀i j, Fintype (P i j)] where
  record : WickRecord (Fin n)
  assignment : ∀i, SlotChoice (O:=O) (P:=P) i
  mem : record ∈ actualOrderedRecordRoster n
  matched : generatedMatch record assignment

variable (T : ChosenRoute O P)

/-- Not another sum over Wick records: one actual valid assignment. -/
theorem chosenRoute_read_eq_generated
    (a : ∀i, O i → ℂ) (c : ∀i j, P i j → ℂ) (target : ∀i, O i → Out)
    (h : ℝ) (out : Finset Out) :
    generatedActualPayload a c target h out T.assignment =
      actualRecordPathRead a c target h out T.record T.assignment := by
  classical
  unfold generatedActualPayload
  rw [Finset.sum_eq_single T.record]
  · intro q hq hne
    apply actualRecordPathMismatchZero
    intro hqm
    have hq' : q ∈ actualWickRecords (List.finRange n) := by
      simpa [actualOrderedRecordRoster] using hq
    have ht' : T.record ∈ actualWickRecords (List.finRange n) := by
      simpa [actualOrderedRecordRoster] using T.mem
    exact hne (actualWickDecorationInjective _ (actualFinRangeSorted n)
      q T.record hq' ht'
      (funext (fun i => (hqm i).trans (T.matched i).symm)))
  · intro hx
    exact False.elim (hx T.mem)

/-- Fixed signed output list (one ordered target for each open slot).
No held numerical value enters this list. -/
def routeOpenWord (target : ∀i, O i → Out) : List Out :=
  (List.finRange n).filterMap (fun i =>
    actualAssignedTarget target i (T.assignment i))

def routeOutputSign (target : ∀i, O i → Out) (out : Finset Out) : ℂ :=
  actualOutputCoefficient out (openProduct (signedBasis Out) (routeOpenWord T target))

/-- Complete original coefficient is one sign, the product of literal
slot scalars, and the one canonical open word coefficient. -/
theorem chosenRoute_read_scalar
    (a : ∀i, O i → ℂ) (c : ∀i j, P i j → ℂ) (target : ∀i, O i → Out)
    (h : ℝ) (out : Finset Out) :
    actualRecordPathRead a c target h out T.record T.assignment =
      T.record.sign *
        (∏ i, actualAssignedCoeff a c h i (T.assignment i)) *
        routeOutputSign T target out := by
  classical
  have hm := T.matched
  unfold generatedMatch at hm
  unfold actualRecordPathRead markedSlotValue
  simp only [hm, if_true]
  rw [actualOrderedProductFinRange, actualAssignedKernelProduct, smul_smul, map_smul]
  rw [← List.prod_toFinset _ (List.nodup_finRange n)]
  have he : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [he]
  rfl

section Fibers
variable {C : Type*} [Fintype C] [DecidableEq C] (owner : Fin n → C)

/-- Exact inverse restriction and union, with original global slot indices.
No Fin(card) reordering and no chosen orbit representatives. -/
def actualRouteSplitChoices :
    (∀i, Choice i) ≃ (∀ c : C, ∀i : {i : Fin n // owner i = c}, Choice i.1) where
  toFun d c i := d i.1
  invFun d i := d (owner i) ⟨i, rfl⟩
  left_inv d := rfl
  right_inv d := by
    funext c i
    rcases i with ⟨i, hi⟩
    subst c
    rfl

def routeFiber (c : C) : Finset (Fin n) :=
  Finset.univ.filter (fun i => owner i = c)

theorem routeFiberCover :
    (Finset.univ : Finset C).biUnion (routeFiber owner) =
      (Finset.univ : Finset (Fin n)) := by
  classical
  ext i
  simp [routeFiber]

theorem routeFiberDisjoint (c c' : C) (hne : c ≠ c') :
    Disjoint (routeFiber owner c) (routeFiber owner c') := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hi').2)

theorem routeFiberProduct {A : Type*} [CommMonoid A] (x : Fin n → A) :
    (∏ c : C, ∏ i ∈ routeFiber owner c, x i) = ∏ i, x i := by
  classical
  calc
    _ = ∏ i ∈ (Finset.univ : Finset C).biUnion (routeFiber owner), x i := by
      symm
      apply Finset.prod_biUnion
      intro c _ c' _ hne
      exact routeFiberDisjoint owner c c' hne
    _ = _ := by rw [routeFiberCover owner]

def routePartner (i : Fin n) : Choice i → Option (Fin n)
  | .inr (.inl p) => some p.1
  | _ => none

def routeNoCross (d : ∀i, Choice i) : Prop :=
  ∀i j, routePartner i (d i) = some j → owner i = owner j

def routeFiberNoCross (d : ∀ c : C, ∀i : {i : Fin n // owner i = c}, Choice i.1) :
    Prop :=
  ∀c i j, routePartner i.1 (d c i) = some j → owner j = c

theorem routeNoCross_split (d : ∀i, Choice i) :
    routeNoCross owner d ↔ routeFiberNoCross owner (actualRouteSplitChoices owner d) := by
  constructor
  · intro hd c i j hij
    exact (hd i.1 j hij).symm.trans i.property
  · intro hd i j hij
    exact (hd (owner i) ⟨i,rfl⟩ j hij).symm

/-- Exact union / restriction bijection also retaining per-fiber send closure. -/
def routeClosedChoicesEquiv :
    {d : ∀i, Choice i // routeNoCross owner d} ≃
    {d : ∀ c : C, ∀i : {i : Fin n // owner i = c}, Choice i.1 //
      routeFiberNoCross owner d} where
  toFun d := ⟨actualRouteSplitChoices owner d.val,
    (routeNoCross_split owner d.val).mp d.property⟩
  invFun d := ⟨(actualRouteSplitChoices owner).symm d.val, by
    apply (routeNoCross_split owner _).mpr
    simpa only [Equiv.apply_symm_apply] using d.property⟩
  left_inv d := Subtype.ext ((actualRouteSplitChoices owner).symm_apply_apply d.val)
  right_inv d := Subtype.ext ((actualRouteSplitChoices owner).apply_symm_apply d.val)

/-- Restrict fixed actual decorated record to the fibers with the SAME
original indices; local decoration equations precisely recover global
matching without sign or target duplication. -/
def routeFiberMatches (t : WickRecord (Fin n))
    (d : ∀ c : C, ∀i : {i : Fin n // owner i = c}, Choice i.1) : Prop :=
  ∀c i, actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs i.1 =
    generatedSlotDecoration i.1 (d c i)

theorem routeFiberMatches_iff (t : WickRecord (Fin n)) (d : ∀i, Choice i) :
    generatedMatch t d ↔ routeFiberMatches owner t (actualRouteSplitChoices owner d) := by
  constructor
  · intro hd c i
    exact hd i.1
  · intro hd i
    exact hd (owner i) ⟨i,rfl⟩

/-- Literal original record restrictions, not synthetic local pair paths.
Global reconstruction of lists is by original input-index scan. -/
def routeLocalOpened (c : C) : List (Fin n) :=
  T.record.opens.filter (fun i => owner i = c)
def routeLocalPaired (c : C) : List (Fin n × Fin n) :=
  T.record.pairs.filter (fun p => owner p.1 = c)

theorem routeLocalOpened_mem (i : Fin n) :
    i ∈ T.record.opens ↔ ∃ c, i ∈ routeLocalOpened T owner c := by
  constructor
  · intro h
    exact ⟨owner i, by simp [routeLocalOpened,h]⟩
  · rintro ⟨c,h⟩
    exact (List.mem_filter.mp h).1

theorem routeLocalPaired_mem (p : Fin n × Fin n) :
    p ∈ T.record.pairs ↔ ∃ c, p ∈ routeLocalPaired T owner c := by
  constructor
  · intro h
    exact ⟨owner p.1, by simp [routeLocalPaired,h]⟩
  · rintro ⟨c,h⟩
    exact (List.mem_filter.mp h).1

/-- Slot-specific coefficient on the actual owner chart. Outside-fiber
coefficient values are never read. Local scalar carries the accept=1
and paired h^-2 already defined by actualPathChoiceCoeff. -/
variable {Z : C → Type*}
variable (a : ∀c, Z c → ∀i, O i → ℂ)
variable (p : ∀c, Z c → ∀i j, P i j → ℂ)

def routeLocalProduct (h : ℝ) (c : C) (z : Z c) : ℂ :=
  ∏ i ∈ routeFiber owner c,
    actualAssignedCoeff (a c z) (p c z) h i (T.assignment i)

theorem routeLocalProduct_regroup (h : ℝ) (z : ∀c, Z c) :
    (∏ c, routeLocalProduct T owner a p h c (z c)) =
      ∏ i, actualAssignedCoeff
        (fun j => a (owner j) (z (owner j)) j)
        (fun j k => p (owner j) (z (owner j)) j k)
        h i (T.assignment i) := by
  classical
  rw [← routeFiberProduct owner]
  apply Finset.prod_congr rfl
  intro c _
  unfold routeLocalProduct
  apply Finset.prod_congr rfl
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  subst c
  rfl

/-- Reassembles the SAME global canonical exterior order after restricting
all numerical factors. This avoids a separate local Wick sign convention:
record.sign is the actual global pairing sign, and routeOutputSign is the
actual global canonical open wedge (including all open reorder signs). -/
theorem routePointwiseReassembly (h : ℝ) (z : ∀c, Z c)
    (target : ∀i, O i → Out) (out : Finset Out) :
    actualRecordPathRead
      (fun j => a (owner j) (z (owner j)) j)
      (fun j k => p (owner j) (z (owner j)) j k)
      target h out T.record T.assignment =
    T.record.sign * (∏ c, routeLocalProduct T owner a p h c (z c)) *
      routeOutputSign T target out := by
  rw [chosenRoute_read_scalar, routeLocalProduct_regroup]

/-- Deterministic per-path SUP envelope across different selected charts.
Not a row sum observed after one particular Gaussian draw. -/
variable (wo : ∀i, O i → ℝ) (wp : ∀i j, P i j → ℝ)
def routeFiberPrice (h : ℝ) (c : C) : ℝ :=
  ∏ i ∈ routeFiber owner c,
    actualPathChoiceWeight (wo i) (wp i) h (T.assignment i)

theorem routeLocalProduct_bound (h : ℝ) (c : C) (z : Z c)
    (ha : ∀i ∈ routeFiber owner c, ∀q, ‖a c z i q‖ ≤ wo i q)
    (hp : ∀i ∈ routeFiber owner c, ∀j q, ‖p c z i j q‖ ≤ wp i j q) :
    ‖routeLocalProduct T owner a p h c z‖ ≤ routeFiberPrice T owner wo wp h c := by
  classical
  unfold routeLocalProduct routeFiberPrice
  rw [norm_prod]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i hi =>
    actualPathCoeffDominated (a c z i) (p c z i) (wo i) (wp i) h
      (ha i hi) (hp i hi) (T.assignment i))

/-- Integrated local coefficient: S_c is literal existing selected
mandatory/frozen/ratio/rare/score payload including density. Parameter
μ_c is that component's actual used-coordinate + reference/instruction
law; its type Z_c may differ with c. No common fictitious measure. -/
variable [∀c, MeasurableSpace (Z c)] (μ : ∀c, Measure (Z c))
variable (S : ∀c, Z c → ℂ)
def routeLocalIntegral (h : ℝ) (c : C) : ℂ :=
  ∫ z, S c z * routeLocalProduct T owner a p h c z ∂(μ c)

theorem routeLocalIntegral_bound (h : ℝ) (c : C)
    (hprice : 0 ≤ routeFiberPrice T owner wo wp h c)
    (hS : Integrable (S c) (μ c))
    (hInt : Integrable (fun z => S c z * routeLocalProduct T owner a p h c z) (μ c))
    (ha : ∀ z i, i ∈ routeFiber owner c → ∀q, ‖a c z i q‖ ≤ wo i q)
    (hp : ∀ z i, i ∈ routeFiber owner c → ∀j q, ‖p c z i j q‖ ≤ wp i j q) :
    ‖routeLocalIntegral T owner a p μ S h c‖ ≤
      (∫ z, ‖S c z‖ ∂(μ c)) * routeFiberPrice T owner wo wp h c := by
  unfold routeLocalIntegral
  calc
    _ ≤ ∫ z, ‖S c z * routeLocalProduct T owner a p h c z‖ ∂(μ c) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖S c z‖ * routeFiberPrice T owner wo wp h c ∂(μ c) := by
      apply integral_mono_ae hInt.norm (hS.norm.mul_const _)
      exact ae_of_all _ (fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (routeLocalProduct_bound T owner a p wo wp h c z (ha z) (hp z))
          (norm_nonneg _))
    _ = _ := integral_mul_const _ _

/-- Actual one-route final coefficient after the true component-wise
Fubini. Only one canonical output word; never resums W. -/
def routeIntegratedRead (h : ℝ) (target : ∀i, O i → Out) (out : Finset Out) : ℂ :=
  T.record.sign * (∏ c, routeLocalIntegral T owner a p μ S h c) *
    routeOutputSign T target out

theorem routeIntegratedRead_allTargets (h : ℝ) (target : ∀i, O i → Out) :
    (∑out : Finset Out, ‖routeIntegratedRead T owner a p μ S h target out‖) ≤
      ∏ c, ‖routeLocalIntegral T owner a p μ S h c‖ := by
  classical
  have hs := actualWickSign (List.finRange n) T.record
    (by simpa [actualOrderedRecordRoster] using T.mem)
  unfold routeIntegratedRead routeOutputSign
  simp only [norm_mul,hs,one_mul,norm_prod]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (actualCanonicalAllTargets (routeOpenWord T target))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans_eq (mul_one _)

end Fibers

/-- Expose exactly the middle inequality of strict v348, BEFORE summing
routes into a possibly cancelling W coefficient. This is the bound
that permits changing the actual component chart from route to route. -/
theorem actualPreRouteEnvelopeSum
    (wo : ∀i, O i → ℝ) (wp : ∀i j, P i j → ℝ) (h b s : ℝ)
    (hh : 0 < h) (hb : 0 < b)
    (ho : ∀i q, 0 ≤ wo i q) (hp : ∀i j q, 0 ≤ wp i j q)
    (hopen : ∀i, ∑q, wo i q ≤ s) (hpair : ∀i, ∑j, ∑q, wp i j q ≤ b) :
    (∑d : ∀i, Choice i,
      actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q => actualPathChoiceKey q)
        (fun i q => actualPathChoiceWeight (wo i) (wp i) h q) d) ≤
      (s+2*(Real.sqrt b/h))^n := by
  classical
  have hu : 0 < Real.sqrt b/h := div_pos (Real.sqrt_pos.2 hb) hh
  have bound := actualFullPathMatchingAggregate851 (Function.Embedding.refl (Fin n))
    (fun _ q => actualPathChoiceKey q) (fun i q => actualPathChoiceWeight (wo i) (wp i) h q)
    (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
    (fun i q => actualPathWeightNonneg (wo i) (wp i) h (ho i) (hp i) q)
    (fun i => actualGeneratedPathRow (wo i) (wp i) h b s hh hb (hopen i) (hpair i))
  simpa using bound

/-- On the valid chosen matching the deterministic product is exactly
the original valid path weight, not an extra acceptance factor. -/
theorem chosenRouteEnvelope_valid
    (wo : ∀i, O i → ℝ) (wp : ∀i j, P i j → ℝ) (h : ℝ) :
    actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
      (fun _ q => actualPathChoiceKey q)
      (fun i q => actualPathChoiceWeight (wo i) (wp i) h q) T.assignment =
    ∏i, actualPathChoiceWeight (wo i) (wp i) h (T.assignment i) := by
  classical
  have ht' : T.record ∈ actualWickRecords (List.finRange n) := by
    simpa [actualOrderedRecordRoster] using T.mem
  have hv := actualWickGeneratedValidDecoration (Function.Embedding.refl (Fin n))
    (List.finRange n) (List.nodup_finRange n) (actualFinRangeSorted n) T.record ht'
  have he : actualRecordDecoration (Function.Embedding.refl (Fin n)) T.record.pairs =
      fun i => actualChoiceDecoration851 (actualPathChoiceKey (T.assignment i)) :=
    funext T.matched
  rw [he] at hv
  unfold actualValidPathBareWeight851
  rw [if_pos hv]

end Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
```

## Exact graph adapter (separate section to avoid unnecessary dependent typeclass elaboration)
Use existing `ActualChronologicalWickRouteJoin432`. For actual Fintype K,Out,V, linear Out, actual chosen n slot embedding key:Fin n↪K and primitive PathMatrix O,C, actual d:∀i,ActualWickPhysicalChoice key O C i, origin and complete actual projected read D/openRead/pairRead. Let G=actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead and owner(i)=G.connectedComponentMk (.inr i). For each original slot j, require an actual pre-CAR origin v∈origin j of nonempty projected support; genuine marked/old/region labels have such anchor. The route-origin self inclusion origin j⊆actualWickRouteOrigin ... j follows by cases d j: open/accept identical, send union. If d i is send ⟨j,p⟩, same v∈routeOrigin i via union. Then both .inr i and .inr j are connected to .inl v by existing actualWickRouteOrigin_join; owner equality by SimpleGraph.ConnectedComponent.eq.mpr of (reach_i.symm.trans reach_j) (adjust orientation to lemma source .inl v → .inr). This registers routeNoCross on actual chosen route graph. The fiber split keeps original dependent path identities; local no-cross means no chart uses rejected global target or a different path value. 

## Exact global record reconstruction of independently valid local matchings
The source above proves the choice bijection and restricted global matching equivalence; to get unrestricted local gas enumeration the local record must be valid on its increasing original-index fiber, not just arbitrary lists. For each owner c, let w_c be List.finRange n filtered by owner c. A local valid record has opens and pairs drawn from actualWickRecords w_c. Use actualWickRecordSlots, actualWickForwardPairs, actualWickPairSorted and actualWickRecordNodup to get forward disjoint matching covering w_c. Since fibers partition slots, union opens and pair endpoints covers full original index exactly once, and every pair forward. Recover the global pair list by scanning original FinRange and taking its unique outgoing pair where present; recover opens by scanning actual open predicate. Ordered Wick recursion generates this unique matching: induct on first input i. If open, remove i and apply extendFirstRecord head-open. If paired (i,j), remove i and convert j to open, preserve suffix pair list; induction gives suffix record; select j in its open list using firstContractRecords (induct through opens to produce precisely that pair, remove j, sign (-1)^position). Then extendFirstRecord produces global actual lists, and actualWickRecordDataUnique proves uniqueness including sign. This is an existence proof, not a new sum. The code above chooses global t from actual roster where given and retains its actual t.sign. For disconnected odd sources global sign = χ_in χ_open ∏ ε_c proven earlier; explicit global open list absorbs χ_open. Do not re-evaluate W on each component; only local scalar product on chosen assignment, then canonical global open list and one global sign. Output collisions still zero from actualCanonicalAllTargets. For local selected graph, use exact disjoint actual projected support, stable seed IDs, old labels, no shared source coordinate or output endpoint; route geometry adds no numerical weight. Exact physical chart Q_c from principal full Windows covariance, not chart-dependent arbitrary new source. Same normalized scalar envelope S_c integrates by actual joint ratio/rare/score supplier, so product of these prices times deterministic per-path weights; sum pre-route envelope by actualPreRouteEnvelopeSum, then actual connected roots. Distinct charts never share a fictitious common μ.
Source proofreading addendum: remove unused hprice premise from routeLocalIntegral_bound (pointwise inequality multiplies by nonnegative norm S, and integrability of constant multiplier does not require hprice). Prefer final `_ = _ := by rw [integral_mul_const]` rather than explicit lemma argument count. In chosenRoute_read_scalar after `rw [he]`, use `simp [routeOutputSign,routeOpenWord,smul_eq_mul]` if definitional scalar multiplication is not rfl. These are source syntax guards, no compiler evidence. Actual source algebra unchanged.

## Second native leaf candidate: literal first contraction split (for global reconstruction from independent local records)
Avoid reconstructing arbitrary t.sign or generic matching proofs. These two recursive lemmas are executable Lean source candidates with no sorry; the second gives a complete data selector, and the first produces the actual named contraction at any original open-list occurrence.

```lean
namespace Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
open XuGap.ActualWickOrderedRecords851
variable {A : Type*}

theorem firstContract_exactSplit (i j : A) (pre post : List A) :
    (⟨pre ++ post, [(i,j)], (-1:ℂ)^pre.length⟩ : WickRecord A) ∈
      firstContractRecords i (pre ++ j :: post) := by
  induction pre with
  | nil => simp [firstContractRecords]
  | cons x pre ih =>
    simp only [List.cons_append, firstContractRecords, List.mem_cons, List.mem_map]
    right
    refine ⟨⟨pre ++ post, [(i,j)], (-1:ℂ)^pre.length⟩, ih, ?_⟩
    simp only [List.length_cons, pow_succ, WickRecord.mk.injEq]
    exact ⟨rfl,rfl,by ring⟩

theorem firstContract_splitData (i : A) (w : List A)
    (q : WickRecord A) (hq : q ∈ firstContractRecords i w) :
    ∃ pre j post, w = pre ++ j :: post ∧ q.opens = pre ++ post ∧
      q.pairs = [(i,j)] ∧ q.sign = (-1:ℂ)^pre.length := by
  induction w generalizing q with
  | nil => simp [firstContractRecords] at hq
  | cons x w ih =>
    simp only [firstContractRecords, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨t,ht,rfl⟩
    · exact ⟨[],x,w,by simp⟩
    · obtain ⟨pre,j,post,hw,ho,hp,hs⟩ := ih t ht
      exact ⟨x::pre,j,post,by simp [hw],by simp [ho],hp,by simp [hs,pow_succ, mul_neg]⟩

end Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
```

Full local-record union proof without an arbitrary valid-matching oracle, using these leaves and actual Wick recursion:
* Fix linearly ordered original index list w, owner: index→C, local record R_c∈actualWickRecords(w.filter(owner=c)). Induct on w. Empty each local record uniquely empty.
* For i::w, fix c0=owner i. Since local word c0 is i::w_c0, its actual record membership is extendFirstRecord i q for genuine suffix q. Expand membership as open-head or actual firstContractRecords source t using List.mem_flatMap/List.mem_map. Set local suffix bank R'_c0=q, others unchanged (Function.update). For other c, filtering i::w yields suffix unchanged. IH gives genuine global suffix record Q whose filtered open/pair lists recover all R'_c.
* If i open, choose global open-head extendFirstRecord i Q; exact filtered lists immediate (conditional owner=c0). If paired, use firstContract_splitData to recover q.opens=pre ++ j::post, t.opens=pre++post, t.pairs=[(i,j)] and t.sign. Because Q.opens.filter(owner=c0)=q.opens, j∈Q.opens and owner j=c0. Split literal Q.opens at j using List.append_of_mem / membership induction. Q.opens and q.opens nodup by actualRecordNodup; equality of the filtered split with local split and unique j implies the same pre/post partitions. Apply firstContract_exactSplit on the global split, then extendFirstRecord. Filtering global new open list deletes exactly j from c0 and nowhere else; new pair prepended belongs only c0. Thus filtered lists are precisely the independently chosen local records. No new local coefficient or fitting; global sign is the actual source recursion's sign.
* Global uniqueness by exact original ordered list reconstruction: actualDecoratedOpenList and actualDecoratedPairList scan original w, and actualWickRecordDataUnique says same ordered lists imply same record/sign. Alternatively use both actual records' open and first-sender pair lists increasing (actualWickOpenSublist, actualWickPairSorted), membership recovered from union of local fibers, eqOrderedListsOfSameMembers gives equality, then actualWickRecordDataUnique. This is a genuine unrestricted inverse when local choices themselves are valid; no appeal to arbitrary global validity oracle. Current full induction formalization (especially split uniqueness/filter) remains unimplemented, but source proof is exact.
D01 NARROW mathematical ACCEPT 06:38 UTC of the route source, including unique chosen record, dependent split/union, sender closure, local varying chart integration, pre-route envelope, and independently valid local records recursive inverse. D01 guard improvement: in routeLocalIntegral_bound replace ha,hp by hypotheses only on live S_c(z)≠0 (or actual structural local payload live):
```lean
    (ha : ∀ z, S c z ≠ 0 → ∀ i, i ∈ routeFiber owner c → ∀q, ‖a c z i q‖ ≤ wo i q)
    (hp : ∀ z, S c z ≠ 0 → ∀ i, i ∈ routeFiber owner c → ∀j q, ‖p c z i j q‖ ≤ wp i j q)
```
In pointwise integrand comparison use
```lean
      exact ae_of_all _ (fun z => by
        by_cases hz : S c z = 0
        · simp [hz]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (routeLocalProduct_bound T owner a p wo wp h c z (ha z hz) (hp z hz))
            (norm_nonneg _))
```
Do not use full signed W cancellation as guard. hInt from actual measurable local product and dominated bound; scalar chart S includes actual proper selected factor guard. This still requires deterministic per-path SUP independent of assignment/chart, not per-draw row sums. No native replay.

## Native actual route graph specialization candidate
This is the missing direct binding from the abstract fiber equivalence above to the literal selected route graph, using the actual prior source. Keep as separate file if elaboration of the full import is heavy.
```lean
namespace Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948
variable {K Out : Type*} [Fintype K] [Fintype Out] [LinearOrder Out]
variable {n : ℕ} (key : Fin n ↪ K) (O : PathMatrix K Out) (C : PathMatrix K K)
variable (d : ∀i, ActualWickPhysicalChoice key O C i)
variable {V : Type*} [DecidableEq V] [Fintype V]
variable (origin : Fin n → Finset V)
variable (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)
variable (D : V → ActualOutputDecoratedRead N M)
variable (openRead : ∀ i, OpenOccurrence key O i → ActualOutputDecoratedRead N M)
variable (pairRead : ∀ i j, C.Path (key i) (key j) → ActualOutputDecoratedRead N M)

/-- The physical owner of a slot is the component of its selected route
vertex in the literal augmented output-support graph. -/
def physicalRouteOwner (i : Fin n) :=
  (actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead).connectedComponentMk (.inr i)

theorem routeOwnOriginSubset (i : Fin n) :
    origin i ⊆ actualWickRouteOrigin key O C d origin i := by
  intro v hv
  unfold actualWickRouteOrigin
  cases hi : d i with
  | inl q => simpa [hi] using hv
  | inr q =>
    cases q with
    | inl p => exact Finset.mem_union_left _ hv
    | inr p => simpa [hi] using hv

/-- Genuine selected send and its accepting slot share one actual
component. A source anchor of recipient j joins both route vertices,
so even an accept whose numerical contribution is 1 has a true owner. -/
theorem physicalRouteOwner_send (i j : Fin n) (q : C.Path (key i) (key j))
    (hd : d i = .inr (.inl ⟨j,q⟩))
    (v : V) (hv : v ∈ origin j)
    (hS : (projectedDecoratedSupport N M L cutN (D v)).Nonempty) :
    physicalRouteOwner key O C d origin N M L cutN D openRead pairRead i =
      physicalRouteOwner key O C d origin N M L cutN D openRead pairRead j := by
  have hvi : v ∈ actualWickRouteOrigin key O C d origin i := by
    simp [actualWickRouteOrigin,hd,hv]
  have hvj := routeOwnOriginSubset key O C d origin j hv
  unfold physicalRouteOwner
  apply SimpleGraph.ConnectedComponent.eq.mpr
  exact (actualWickRouteOrigin_join key O C d origin N M L cutN D openRead pairRead i v hvi hS).symm.trans
    (actualWickRouteOrigin_join key O C d origin N M L cutN D openRead pairRead j v hvj hS)

/-- Complete original slot occurrences each have a true nonempty
origin support. This is the actual raw/old/hybrid roster property,
not a claim that arbitrary position or numerical zero is an origin. -/
theorem physicalRouteOwner_closed
    (hAnchor : ∀j, ∃v ∈ origin j,
      (projectedDecoratedSupport N M L cutN (D v)).Nonempty) :
    ∀ i j, routePartner (O:=fun i=>OpenOccurrence key O i)
      (P:=fun i j=>C.Path (key i) (key j)) i (d i) = some j →
      physicalRouteOwner key O C d origin N M L cutN D openRead pairRead i =
        physicalRouteOwner key O C d origin N M L cutN D openRead pairRead j := by
  intro i j hij
  cases hd:d i with
  | inl p => simp [routePartner,hd] at hij
  | inr p =>
    cases p with
    | inr u => simp [routePartner,hd] at hij
    | inl p =>
      have hj : p.1 = j := by simpa [routePartner,hd] using hij
      subst j
      obtain ⟨v,hv,hS⟩ := hAnchor p.1
      exact physicalRouteOwner_send key O C d origin N M L cutN D openRead pairRead
        i p.1 p.2 hd v hv hS

end Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
```
The subgroup Fintype/DecidableEq for component fibers may be supplied by classical finite quotient; actual source earlier uses ActualPhysicalComponent subtype, not a synthetic group. If routeOwnOriginSubset branch simplification needs `simp [actualWickRouteOrigin,hi,hv]` after cases, use this exact goal. No compiler since environment unavailable.

## Complete one-route absolute integrated estimate using actual v348 envelope
Insert inside the same Fibers/integral section (or copy exact variables into a new section after chosenRouteEnvelope_valid). Use previous D01 structural-live version of routeLocalIntegral_bound, with no unused hprice premise. This theorem carries the actual selected scalar prices, rather than claiming uniform absolute mass per unrelated chart.
```lean
theorem routeIntegratedRead_preRoutePrice
    (h : ℝ) (target : ∀i, O i → Out)
    (hS : ∀c, Integrable (S c) (μ c))
    (hInt : ∀c, Integrable (fun z => S c z * routeLocalProduct T owner a p h c z) (μ c))
    (ha : ∀c z, S c z ≠ 0 → ∀i, i ∈ routeFiber owner c → ∀q, ‖a c z i q‖ ≤ wo i q)
    (hp : ∀c z, S c z ≠ 0 → ∀i, i ∈ routeFiber owner c → ∀j q, ‖p c z i j q‖ ≤ wp i j q) :
    (∑out : Finset Out, ‖routeIntegratedRead T owner a p μ S h target out‖) ≤
      (∏c, ∫z, ‖S c z‖ ∂(μ c)) *
        actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
          (fun _ q => actualPathChoiceKey q)
          (fun i q => actualPathChoiceWeight (wo i) (wp i) h q) T.assignment := by
  classical
  calc
    _ ≤ ∏ c, ‖routeLocalIntegral T owner a p μ S h c‖ :=
      routeIntegratedRead_allTargets T owner a p μ S h target
    _ ≤ ∏ c, (∫z, ‖S c z‖ ∂(μ c)) * routeFiberPrice T owner wo wp h c :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun c _ => routeLocalIntegral_bound T owner a p wo wp μ S h c
          (hS c) (hInt c) (ha c) (hp c))
    _ = (∏ c, ∫z, ‖S c z‖ ∂(μ c)) * (∏ c, routeFiberPrice T owner wo wp h c) :=
      Finset.prod_mul_distrib
    _ = _ := by
      unfold routeFiberPrice
      rw [routeFiberProduct owner, chosenRouteEnvelope_valid]
```
Check argument order of generalized section vars when materializing with Lean (wo/wp occur before μ,S in source; if Lean orders them differently, named args preferred). No fake common chart measure. To sum, for each literal d with unique global record choose its ACTUAL owner component chart construction from true selected graph; this theorem gives C_d times deterministic valid path price. On fixed certified scalar price bound B, use finite sum of valid choices ≤ full positive envelope sum actualPreRouteEnvelopeSum, hence B(s+2√b/h)^n; for actual varying scalar/seed cost keep C_d inside original rooted tree sum. C_d is obtained from prior same-law full-live owner/ratio/rare/score bound (and actual local joined scalar exponents) on one component, not assumed global normalization. Distinct chart dimensions/refs are permitted because these are already integrated numeric coefficients. This is exact B1 v348 pre-route bound use, and not an absolute bound of a signed sum after cancellation.
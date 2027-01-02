import OriginalActualGeneratedSeedGeometry851
import OriginalActualNativeFaceSelectorBall851
import ActualComparisonCanonicalCAR432
import ActualHistoricalChronologicalThresholdJan02

/-! Literal original November §7.1 connected ball cover and
Components §1 slot metric: minimum number of native periodic
maximum-radius b balls whose UNION is nearest-neighbor connected.
The cover is geometry, never an additional numerical field read.
No replacement by site count, bounding-box volume, or length of
the selected paths. Source candidate; on a finite torus a witness
always exists (e.g. all native centers). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualThreeListArgumentMatrices948
variable {n:ℕ}[NeZero n]
local notation "NS" => NativeSite n
local notation "d" => XuGap.ActualNativeFaceSelectorBall851.nativeSupDist

/-- Exact native periodic maximum-norm ball, not a coordinate
box without modular wrap. Dist itself is the original minimum
integer radius of a signed displacement lift. -/
def actualHistoricalPhysicalBallJan02(b:ℕ)(x:NS):Finset NS:=
  Finset.univ.filter (fun y=>d x y≤b)

def actualHistoricalCoverUnionJan02(b:ℕ)(K:Finset NS):Finset NS:=
  K.biUnion (actualHistoricalPhysicalBallJan02 b)

/-- Original nearest-neighbor step, BOTH endpoints in the
union. Balls touching at nearest-neighbor boundary are allowed;
connectedness of pairwise overlapping center balls is not imposed. -/
def actualHistoricalCoverNNStepJan02(X:Finset NS)(x y:NS):Prop:=
  x∈X∧y∈X∧∃μ:Fin 4,∃s:ℤ,(s=1∨s= -1)∧
    y=XuGap.ActualNativeFaceSelectorBall851.torusShift x
      (fun ν=>if ν=μ then s else 0)

def actualHistoricalCoverConnectedJan02(X:Finset NS):Prop:=
  ∀x∈X,∀y∈X,Relation.ReflTransGen (actualHistoricalCoverNNStepJan02 X) x y

def actualHistoricalCoverWitnessJan02(b:ℕ)(X:Finset NS)(K:Finset NS):Prop:=
  X⊆actualHistoricalCoverUnionJan02 b K∧
    actualHistoricalCoverConnectedJan02 (actualHistoricalCoverUnionJan02 b K)

/-- Minimum native ball cover number. The nonempty witness
receipt is genuine geometry and is available for every finite
torus support; it is not a numerical coefficient assumption.
The conditional implementation uses zero only on the
impossible geometry case, not as a prior emission event. -/
def actualHistoricalCoverNumberJan02(b:ℕ)(X:Finset NS):ℕ:=by
  classical
  exact if h:∃k:ℕ,∃K:Finset NS,K.card=k∧actualHistoricalCoverWitnessJan02 b X K
    then Nat.find h else 0

theorem actualHistoricalCoverNumberWitnessJan02(b:ℕ)(X:Finset NS)
    (h:∃K:Finset NS,actualHistoricalCoverWitnessJan02 b X K):
    ∃K:Finset NS,K.card=actualHistoricalCoverNumberJan02 b X∧
      actualHistoricalCoverWitnessJan02 b X K:=by
  obtain ⟨K,hK⟩:=h
  have hh:∃k:ℕ,∃T:Finset NS,T.card=k∧actualHistoricalCoverWitnessJan02 b X T:=
    ⟨K.card,K,rfl,hK⟩
  unfold actualHistoricalCoverNumberJan02
  rw [dif_pos hh]
  exact Nat.find_spec hh

theorem actualHistoricalCoverNumberMinJan02(b:ℕ)(X K:Finset NS)
    (hK:actualHistoricalCoverWitnessJan02 b X K):
    actualHistoricalCoverNumberJan02 b X≤K.card:=by
  have hh:∃k:ℕ,∃T:Finset NS,T.card=k∧actualHistoricalCoverWitnessJan02 b X T:=
    ⟨K.card,K,rfl,hK⟩
  unfold actualHistoricalCoverNumberJan02
  rw [dif_pos hh]
  exact Nat.find_min' hh ⟨K,rfl,hK⟩

theorem actualHistoricalFullCoverUnionJan02(b:ℕ):
    actualHistoricalCoverUnionJan02 (n:=n) b Finset.univ=Finset.univ:=by
  classical
  ext x
  constructor
  · intro _; exact Finset.mem_univ x
  · intro _
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ x,Finset.mem_filter.mpr
      ⟨Finset.mem_univ x,by rw [nativeSupSelf]; exact Nat.zero_le b⟩⟩

/-- The exact full native torus permits the original unit
steps. A positive run of t unit steps is the literal one-axis
modular translation; prove without a small lifted chart. -/
theorem actualHistoricalTorusPositiveRunJan02(x:NS)(μ:Fin 4)(t:ℕ):
    Relation.ReflTransGen (actualHistoricalCoverNNStepJan02 (n:=n) Finset.univ)
      x (XuGap.ActualNativeFaceSelectorBall851.torusShift x
        (fun ν=>if ν=μ then (t:ℤ) else 0)):=by
  induction t with
  | zero=>simpa [XuGap.ActualNativeFaceSelectorBall851.torusShift] using
      (Relation.ReflTransGen.refl : Relation.ReflTransGen
        (actualHistoricalCoverNNStepJan02 (n:=n) Finset.univ) x x)
  | succ t ih=>
    apply Relation.ReflTransGen.tail ih
    refine ⟨Finset.mem_univ _,Finset.mem_univ _,μ,1,Or.inl rfl,?_⟩
    funext ν
    by_cases h:ν=μ
    · simp [XuGap.ActualNativeFaceSelectorBall851.torusShift,h,add_assoc]
    · simp [XuGap.ActualNativeFaceSelectorBall851.torusShift,h]

/-- The full native torus is nearest-neighbor connected:
fix its four true coordinates consecutively, with each
modular positive run of length <period. This holds even
when a small physical chart does not exist. -/
theorem actualHistoricalTorusNNConnectedJan02:
    actualHistoricalCoverConnectedJan02 (n:=n) Finset.univ:=by
  intro x _ y _
  let u:ℕ→NS:=fun k μ=>if μ.val<k then y μ else x μ
  have h0:u 0=x:=by funext μ; simp [u]
  have h4:u 4=y:=by funext μ; simp [u,μ.isLt]
  have hstep:∀k<4,Relation.ReflTransGen
      (actualHistoricalCoverNNStepJan02 (n:=n) Finset.univ) (u k) (u (k+1)):=by
    intro k hk
    let μ:Fin 4:=⟨k,hk⟩
    let t:ℕ:=(y μ-x μ).val
    have hrun:=actualHistoricalTorusPositiveRunJan02 (u k) μ t
    have he:XuGap.ActualNativeFaceSelectorBall851.torusShift (u k)
        (fun ν=>if ν=μ then (t:ℤ) else 0)=u (k+1):=by
      funext ν
      by_cases hv:ν=μ
      · subst ν
        simp [XuGap.ActualNativeFaceSelectorBall851.torusShift,u,μ,t,ZMod.natCast_zmod_val]
      · have hne:ν.val≠k:=by
          intro h
          exact hv (Fin.ext h)
        have hiff:ν.val<k+1↔ν.val<k:=by omega
        simp [XuGap.ActualNativeFaceSelectorBall851.torusShift,u,hiff,hv]
    exact he ▸ hrun
  have hrun:∀k≤4,Relation.ReflTransGen
      (actualHistoricalCoverNNStepJan02 (n:=n) Finset.univ) x (u k):=by
    intro k
    induction k with
    | zero=>intro _; simpa [h0] using (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (actualHistoricalCoverNNStepJan02 (n:=n) Finset.univ) x x)
    | succ k ih=>
      intro hk
      exact (ih (by omega)).trans (hstep k (by omega))
  simpa [h4] using hrun 4 (by decide)

/-- Therefore the literal minimum cover exists for EVERY
native finite support; the impossible zero fallback is never
used on the actual finite periodic lattice. -/
theorem actualHistoricalCoverAlwaysExistsJan02(b:ℕ)(X:Finset NS):
    ∃K:Finset NS,actualHistoricalCoverWitnessJan02 b X K:=by
  refine ⟨Finset.univ,?_⟩
  unfold actualHistoricalCoverWitnessJan02
  rw [actualHistoricalFullCoverUnionJan02]
  exact ⟨Finset.subset_univ _,actualHistoricalTorusNNConnectedJan02⟩

/-- Actual minimum connected cover pays the entire finite support
cardinality. The modular ball cardinal bound is the original
native displacement box injection (not an injective torus
parametrization assumed globally). -/
theorem actualHistoricalCoverSupportCardJan02(b:ℕ)(X:Finset NS):
    X.card≤(2*b+1)^4*actualHistoricalCoverNumberJan02 b X:=by
  classical
  obtain ⟨K,hK,hW⟩:=actualHistoricalCoverNumberWitnessJan02 b X
    (actualHistoricalCoverAlwaysExistsJan02 b X)
  have hBall:∀x:NS,(actualHistoricalPhysicalBallJan02 b x).card≤(2*b+1)^4:=by
    intro x
    apply (Finset.card_le_card (show actualHistoricalPhysicalBallJan02 b x⊆
      XuGap.ActualNativeFaceSelectorBall851.actualSiteBall b x from fun y hy=>
        XuGap.ActualNativeFaceSelectorBall851.distInBall b x y (Finset.mem_filter.mp hy).2)).trans
    exact XuGap.ActualNativeFaceSelectorBall851.ballCard b x
  calc
    _≤(actualHistoricalCoverUnionJan02 b K).card:=Finset.card_le_card hW.1
    _≤∑x∈K,(actualHistoricalPhysicalBallJan02 b x).card:=Finset.card_biUnion_le
    _≤∑x∈K,(2*b+1)^4:=Finset.sum_le_sum fun x _=>hBall x
    _=_:=by simp [←hK,Nat.mul_comm]

/-- On the physical previous/current fine lattice the label
support is a set of actual Site values. Reindex by the exact
original native coordinate map before computing the cover. -/
def actualHistoricalPhysicalCoverNumberJan02(b:ℕ)(X:Finset (Site n)):ℕ:=
  actualHistoricalCoverNumberJan02 b (X.image toNativeSite)

variable [LinearOrder (Slot n)][LinearOrder (SignedSlot (Slot n))]

/-- Actual previous exterior slot weight: farthest slot initial
site distance in the original periodic maximum metric. Empty
basis gives natural 0 exactly. Signed spin/color/reality do not
change the underlying physical slot coordinate. -/
def actualHistoricalFarthestSlotJan02(o:Site n)(B:Finset (SignedSlot (Slot n))):ℕ:=
  B.sup (fun a=>d (toNativeSite o)
    (toNativeSite (actualOldComparisonUnderlyingCoord432 a).1))

theorem actualHistoricalFarthestSlotEmptyJan02(o:Site n):
    actualHistoricalFarthestSlotJan02 o ∅=0:=rfl

theorem actualHistoricalFarthestSlotBoundJan02(o:Site n)(B:Finset (SignedSlot (Slot n)))
    (a:SignedSlot (Slot n))(ha:a∈B):
    d (toNativeSite o) (toNativeSite (actualOldComparisonUnderlyingCoord432 a).1)≤
      actualHistoricalFarthestSlotJan02 o B:=
  Finset.le_sup ha

end Step17Source.Occupied.Marked

import ActualOldFirstFinitePhysicalRawRoster432
import ActualOldFirstRawBirthChosenWordEnvelope432

/-! First original microscopic selected component: actual finite
raw roster, whole comparison word, all old and comparison
basis choices, and every actual current Wick assignment.
The signed read retains the actual structural component mask;
the positive common bank may overcount those d. No arbitrary
raw mark or canonical word and no scalar-normalization change. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k J:ℕ}{Chart:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "Out" => SignedSlot (Slot M.val)
local notation "K0" => ActualSlots (Slot N.val)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (T:ActualOldFinalMergedKBranchData432 (K:=K) D R)
variable (follower:List (Slot N.val))(followerRead:List Read)

/-- Finite exact original E1 or E2 roster. Both actual E2
force carriers are retained; no per-mark vacuum scalar. -/
abbrev ActualOldFirstFiniteMarkLabel432:=
  ActualOldFiniteE1Label432 N.val k J⊕ActualOldFiniteE2PhysicalLabel432 x k J

def actualOldFirstFiniteMarkDecode432:
    ActualOldFirstFiniteMarkLabel432 (N:=N)(x:=x)(k:=k)(J:=J)→
      ActualOldCompleteRawMark432 D x k
  | .inl e=>actualOldFiniteE1Mark432 D x e
  | .inr e=>actualOldFiniteE2Mark432 D x e

def actualOldFirstFiniteMarkWhich432:
    ActualOldFirstFiniteMarkLabel432 (N:=N)(x:=x)(k:=k)(J:=J)→Bool
  | .inl _=>true
  | .inr _=>false

/-- Canonical noncollided raw marks, on the actual selected
owner component. An exceptional mark cannot enter a component
which fails to contain its actual initial touched owner. Other
structural graph admission still belongs to the mask below. -/
abbrev ActualOldFirstFiniteAdmittedLabel432 (which:Bool):=
  {p:ActualOldFirstFiniteMarkLabel432 (N:=N)(x:=x)(k:=k)(J:=J) //
    actualOldFirstFiniteMarkWhich432 p=which ∧
      actualOldFirstFiniteRawAdmitted432 D R follower (actualOldFirstFiniteMarkDecode432 D p)}

def actualOldFirstFiniteBranch432 (which:Bool)
    (p:ActualOldFirstFiniteAdmittedLabel432 (k:=k)(J:=J) D R follower which)
    (A C:Basis):ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x):=
  actualOldFirstFiniteRawBranch432 D R follower followerRead
    (actualOldFirstFiniteMarkDecode432 D p.val) p.property.2 A C

variable (W0:ActualOldResolvedWick432 N M Read)
variable (W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
variable (which:Bool)
local notation "Q" => ActualOldFirstFiniteAdmittedLabel432 (k:=k)(J:=J) D R follower which
local notation "B" => actualOldFirstFiniteBranch432 D R follower followerRead which
local instance : Fintype Q:=Fintype.ofFinite Q
local instance (p:Q)(A C:Basis):
    Fintype (ActualOldCompleteChosenAssignment432 D R (B p A C) W0):=by
  let key:=actualOldCompleteMarkedKey432 D R (B p A C)
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI:∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldCompleteChosenAssignment432 ActualPhysicalAssignment
  infer_instance
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))

/-- Current complete component admission computed on the
actual chosen numerical-independent label and complete read
table. Its producer must be the original intersection graph.
The actual physical raw label, E/K replacement, word label
and d are retained before the mask. -/
abbrev ActualOldFirstFiniteRawMask432:=
  ∀(p:Q)(j:Fin Lw.count)(A C:Basis),
    ActualOldCompleteChosenAssignment432 D R (B p A C) W0→Bool
variable (allowed:ActualOldFirstFiniteRawMask432 D R follower followerRead W0 which Lw)

/-- The exact finite truncated selected signed birth read.
Physical hPhys never changes in the raw scalar. hW=1 is
only the separate current exterior weight convention. -/
def actualOldFirstFiniteBirthRead432
    (β hPhys t hW:ℝ)(U:Chart→Config N.val)(α:Fin 2)
    (oldScalar:Chart→E→ℂ)(optionalScalar:Chart→S→ℂ)
    (baseK:Chart→K→OldInheritedExt432 N.val)(d0:Chart→ℂ)
    (V:Chart→OldInheritedExt432 M.val)(out:Finset Out)(z:Chart):ℂ:=
  ∑p:Q,∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
    ∑d:ActualOldCompleteChosenAssignment432 D R (B p A C) W0,
      if allowed p j A C d then
        actualOutputCoefficient out (actualOldFirstRawBirthChosenWordVector432 D R (B p A C) T
          W0 (W z) (agree z) (ho z) (hc z) β hPhys t hW (U z) α
          (oldScalar z) (optionalScalar z) (baseK z) (Lw.word j z) (d0 z) (V z) d)
      else 0

/-- Common positive per-output bank for this literal finite
roster. Pricing all d is only an upper bound on the masked
signed read (and still uses the same fixed component). -/
def actualOldFirstFiniteBirthBasisBank432
    (h:ℝ)(scalarPrice:Q→Fin Lw.count→Basis→Basis→ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)(out:Finset Out):ℝ:=
  ∑p:Q,∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
    ∑d:ActualOldCompleteChosenAssignment432 D R (B p A C) W0,
      actualOldFirstRawBirthChosenWordEnvelope432 D R (B p A C) W0 h
        (scalarPrice p j A C) gPrice wo wp d out

theorem actualOldFirstFiniteBirthBasisBank_bound432
    (β hPhys t:ℝ)(hh:0<hPhys)(U:Chart→Config N.val)(α:Fin 2)
    (oldScalar:Chart→E→ℂ)(optionalScalar:Chart→S→ℂ)
    (baseK:Chart→K→OldInheritedExt432 N.val)(d0:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (scalarPrice:Q→Fin Lw.count→Basis→Basis→ℝ)(gPrice:Finset Out→ℝ)
    (hScalar:∀z p j A C,‖actualOldFirstRawBirthChosenWordScalar432 D R (B p A C) T
      β hPhys t (U z) α (oldScalar z) (optionalScalar z) (baseK z) (Lw.word j z) (d0 z)‖
      ≤scalarPrice p j A C)
    (hG:∀z A,‖actualOutputCoefficient A (V z)‖≤gPrice A)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (out:Finset Out)(z:Chart):
    ‖actualOldFirstFiniteBirthRead432 D R T follower followerRead W0 W agree ho hc which Lw allowed
      β hPhys t hPhys U α oldScalar optionalScalar baseK d0 V out z‖≤
      actualOldFirstFiniteBirthBasisBank432 D R follower followerRead W0 which Lw
        hPhys scalarPrice gPrice wo wp out:=by
  classical
  unfold actualOldFirstFiniteBirthRead432 actualOldFirstFiniteBirthBasisBank432
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro p _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro A _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro C _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro d _
  have hb:=actualOldFirstRawBirthChosenWordEnvelope_bound432 D R (B p A C) T
    W0 W agree ho hc β hPhys t hh U α oldScalar optionalScalar baseK (Lw.word j) d0 V
    (scalarPrice p j A C) gPrice (fun z=>hScalar z p j A C) hG wo wp hoo hcp z d out
  by_cases hd:allowed p j A C d=true
  · simpa [hd] using hb
  · simpa [hd] using (norm_nonneg _).trans hb

/-- The SAME finite structural mask and actual raw birth scalar
on both reads. Remove graph/output letter weight only. No
change to the actual physical current normalization. -/
theorem actualOldFirstFiniteBirthRead_weight432
    (β hPhys t:ℝ)(hh:0<hPhys)(U:Chart→Config N.val)(α:Fin 2)
    (oldScalar:Chart→E→ℂ)(optionalScalar:Chart→S→ℂ)
    (baseK:Chart→K→OldInheritedExt432 N.val)(d0:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (out:Finset Out)(z:Chart):
    actualOldFirstFiniteBirthRead432 D R T follower followerRead W0 W agree ho hc which Lw allowed
      β hPhys t hPhys U α oldScalar optionalScalar baseK d0
      (fun z=>actualExteriorLetterWeightMap (hPhys:ℂ) (V z)) out z=
      (hPhys:ℂ)^out.card*
        actualOldFirstFiniteBirthRead432 D R T follower followerRead W0 W agree ho hc which Lw allowed
          β hPhys t 1 U α oldScalar optionalScalar baseK d0 V out z:=by
  classical
  unfold actualOldFirstFiniteBirthRead432
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro d _
  split
  · rw [actualOldFirstRawBirthChosenWordWeight432 D R (B p A C) T W0 (W z)
      (agree z) (ho z) (hc z) β hPhys t hh (U z) α (oldScalar z)
      (optionalScalar z) (baseK z) (Lw.word j z) (d0 z) (V z) d,
      actualExteriorLetterWeightCoeff]
  · simp

/-- Complete selected allowed-term reads are kept before the
original used-coordinate/outer reference integration. The
exact structural mask decides a component, not the numerical
value. An excluded term contributes no new support. -/
def actualOldFirstFiniteBirthAssignedReads432
    (graph contour:List Read)(p:Q)(j:Fin Lw.count)(A C:Basis)
    (d:ActualOldCompleteChosenAssignment432 D R (B p A C) W0)(z:Chart):List Read:=
  if allowed p j A C d then
    actualOldFirstRawBirthChosenWordReads432 D R (B p A C) T W0 (W z)
      (agree z) (ho z) (hc z) (Lw.word j z) graph contour d
  else []

/-- Exact full positive mass of the finite first birth bank,
before any signed sum. The complete raw degree is the actual
canonical mark+follower length; old and comparison lengths
remain separate. No extra output or hidden assignment count. -/
theorem actualOldFirstFiniteBirthBasisBank_mass432
    (h s b:ℝ)(hh:0<h)(hb:0<b)
    (scalarPrice:Q→Fin Lw.count→Basis→Basis→ℝ)(hs:∀p j A C,0≤scalarPrice p j A C)
    (gPrice:Finset Out→ℝ)(hG:∀B,0≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b):
    (∑out:Finset Out,
      actualOldFirstFiniteBirthBasisBank432 D R follower followerRead W0 which Lw
        h scalarPrice gPrice wo wp out)≤
      ∑p:Q,∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
        scalarPrice p j A C*(∑A:Finset Out,gPrice A)*(h*s+2*Real.sqrt b)^
          ((actualOldCompleteRawMarkWord432 (B p A C).mark++follower).length+A.card+C.card):=by
  classical
  unfold actualOldFirstFiniteBirthBasisBank432
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro A _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro C _
  rw [Finset.sum_comm]
  have hm:=actualOldFirstRawBirthChosenWordEnvelope_mass432 D R (B p A C) W0
    h s b hh hb (scalarPrice p j A C) (hs p j A C) gPrice hG wo wp hwo hwp hopen hpair
  have hlen:=(actualOldRawCanonicalLength _ _ _ (B p A C).canonical).2.1
  rw [actualOldThreeListWordLength,hlen] at hm
  simpa [actualOldFirstFiniteBranch432,actualOldFirstFiniteRawBranch432] using hm

end
end Step17Source.Occupied.Marked

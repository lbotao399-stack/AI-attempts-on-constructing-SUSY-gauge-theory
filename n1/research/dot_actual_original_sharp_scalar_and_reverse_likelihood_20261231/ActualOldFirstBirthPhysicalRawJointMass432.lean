import ActualOldFirstBirthPhysicalRawScalarPrice432

/-! Actual first selected finite raw birth common positive
weighted mass. The true p-dependent whole final K price
stays INSIDE the actual raw label sum; pure finite algebra
does not factor physical laws. Exact common raw price from
literal microscopic E1/E2/force. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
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
variable (follower:List (Slot N.val))(followerRead:List Read)
variable (which:Bool)
local notation "Q" => ActualOldFirstFiniteAdmittedLabel432 (k:=k)(J:=J) D R follower which
local instance : Fintype Q:=Fintype.ofFinite Q
variable (W0:ActualOldResolvedWick432 N M Read)
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))

/-- True raw mark degree only, independently of fixed
follower and old/comparison bases. -/
def actualOldFirstSelectedMarkDegree432(p:Q):ℕ:=
  (actualOldCompleteRawMarkWord432 (actualOldFirstFiniteMarkDecode432 D p.val)).length

/-- Actual p-dependent joint common positive sum. Uniform
old and optional component scalar caps from the fixed same
R, and one graph/divisor/follower factor. The whole K basis
precise radius price is still indexed by true raw p and
replacement; do not take product of unrelated p averages. -/
def actualOldFirstPhysicalRawJointMassBudget432
    (U0:Config N.val)(β h t τ Ccollar ρ:ℝ)
    (oldPrice:(Σe:E,Fin (mult e))→ℝ)(optionalPrice:S→ℝ)
    (kPrice:Q→Basis→ℝ)(compPrice:Fin Lw.count→Basis→ℝ)
    (divPrice:ℝ)(gPrice:Finset Out→ℝ):ℝ:=
  (R.oldE.map oldPrice).prod*(R.optionalS.map optionalPrice).prod*
    divPrice*(∑B:Finset Out,gPrice B)*ρ^follower.length*
    (∑p:Q,actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val*
       ρ^(actualOldFirstSelectedMarkDegree432 D R follower which p)*
       (∑A:Basis,ρ^A.card*kPrice p A))*
    (∑j:Fin Lw.count,∑C:Basis,ρ^C.card*compPrice j C)

theorem actualOldFirstPhysicalRawJointMass_bound432
    (U0:Config N.val)(β h t τ Ccollar s b:ℝ)(hh:0<h)(hb:0<b)
    (oldPrice:(Σe:E,Fin (mult e))→ℝ)(optionalPrice:S→ℝ)
    (kPrice:Q→Basis→ℝ)(compPrice:Fin Lw.count→Basis→ℝ)(divPrice:ℝ)
    (gPrice:Finset Out→ℝ)(hG:∀B,0≤gPrice B)
    (hScalar0:∀p j A C,0≤actualOldFirstBirthPhysicalRawScalarPrice432 D R follower which Lw
      U0 β h t τ Ccollar oldPrice optionalPrice kPrice compPrice divPrice p j A C)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b):
    (∑out:Finset Out,
      actualOldFirstFiniteBirthBasisBank432 D R follower followerRead W0 which Lw h
        (actualOldFirstBirthPhysicalRawScalarPrice432 D R follower which Lw
          U0 β h t τ Ccollar oldPrice optionalPrice kPrice compPrice divPrice)
        gPrice wo wp out)≤
      actualOldFirstPhysicalRawJointMassBudget432 D R follower which Lw
        U0 β h t τ Ccollar (h*s+2*Real.sqrt b) oldPrice optionalPrice
          kPrice compPrice divPrice gPrice:=by
  classical
  let sp:=actualOldFirstBirthPhysicalRawScalarPrice432 D R follower which Lw
    U0 β h t τ Ccollar oldPrice optionalPrice kPrice compPrice divPrice
  refine (actualOldFirstFiniteBirthBasisBank_mass432 D R follower followerRead W0 which Lw
    h s b hh hb sp hScalar0 gPrice hG wo wp hwo hwp hopen hpair).trans ?_
  -- The exact finite p,j,A,C product sum separates only
  -- the declared common coefficient factors. p-dependent
  -- K remains in the same p sum. No physical expectation
  -- appears in this algebra.
  unfold actualOldFirstPhysicalRawJointMassBudget432 sp
    actualOldFirstBirthPhysicalRawScalarPrice432 actualOldFirstBirthScalarPrice432
  simp only [actualOldFirstFiniteBranch432,actualOldFirstFiniteRawBranch432,
    actualOldFirstSelectedMarkDegree432,List.length_append,pow_add]
  rw [Finset.mul_sum]
  -- commute j and A within each p, then distribute exact
  -- comparison-basis and K-basis finite sums.
  simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_comm]
  ring_nf

end
end Step17Source.Occupied.Marked

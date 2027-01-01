import ActualOrdinaryA0OriginalNativeCenteredRootRead432

/-! Exact root-hit geometric pressure of the actual native centered
canonical route. Counting a stored physical link at a fixed actual
lift never incurs the fine period volume: the actual residue and one
ordered path position determine the fine source uniquely. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

variable {n:ℕ}[NeZero n]

theorem actualA0OriginalNativeStepEndInj432(s:Step):
    Function.Injective (fun x:Site n=>stepEnd x s):=by
  intro x y h
  rcases s with j|j
  · have e:=congrArg (fun x=>retreat x j) h
    simpa [stepEnd,retreat_advance] using e
  · have e:=congrArg (fun x=>advance x j) h
    simpa [stepEnd,advance_retreat] using e

theorem actualA0OriginalNativeStepReadInj432(s:Step):
    Function.Injective (fun x:Site n=>actualA0OriginalNativeStepRead432 x s):=by
  intro x y h
  have e:=congrArg Prod.fst h
  rcases s with j|j
  · exact e
  · have ee:=congrArg (fun x=>advance x j) e
    simpa [actualA0OriginalNativeStepRead432,advance_retreat] using ee

theorem actualA0OriginalNativeRouteReadIndexInj432(p:List Step)(i:ℕ)
    (x y:Site n)(hx:i<(actualA0OriginalNativeRouteReads432 x p).length)
    (hy:i<(actualA0OriginalNativeRouteReads432 y p).length)
    (he:(actualA0OriginalNativeRouteReads432 x p)[i]=(actualA0OriginalNativeRouteReads432 y p)[i]):x=y:=by
  induction p generalizing i x y with
  | nil=>simp [actualA0OriginalNativeRouteReads432] at hx
  | cons s p ih=>
    cases i with
    | zero=>
      apply actualA0OriginalNativeStepReadInj432 s
      simpa [actualA0OriginalNativeRouteReads432] using he
    | succ i=>
      apply actualA0OriginalNativeStepEndInj432 s
      apply ih i (stepEnd x s) (stepEnd y s)
      · simpa [actualA0OriginalNativeRouteReads432] using he

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)

theorem actualA0OriginalNativeCenteredRouteResidue432(x y:Site N.val)(z:LiftVector)
    (h:actualA0PhysicalResidueDigit432 step (actualA0OriginalNativeSiteCoord432 x)=
      actualA0PhysicalResidueDigit432 step (actualA0OriginalNativeSiteCoord432 y)):
    actualA0OriginalNativeCenteredRootRoute432 step x z=
      actualA0OriginalNativeCenteredRootRoute432 step y z:=by
  unfold actualA0OriginalNativeCenteredRootRoute432 actualA0NativeCenteredRootLift432
  congr 1
  funext k
  have he:=congrArg (fun r:HistAlias step.L=>(r k).val) h
  change (actualA0OriginalNativeSiteCoord432 x k).val%step.L=
    (actualA0OriginalNativeSiteCoord432 y k).val%step.L at he
  have he':((actualA0OriginalNativeSiteCoord432 x k).val:ℤ)%step.L=
      ((actualA0OriginalNativeSiteCoord432 y k).val:ℤ)%step.L:=by exact_mod_cast he
  simp only [actualA0NativeCenteredOffset432,he']

/-- Physical fixed read link hit count for one given unwrapped
actual cover displacement. Repeated occurrences in a winding path
are allowed; picking a witness is proof-only. -/
theorem actualA0OriginalNativeCenteredRootHitCard432(q:Link N.val)(z:LiftVector):
    ((Finset.univ:Finset (Site N.val)).filter
      (fun x=>q∈actualA0OriginalNativeCenteredRootReads432 step x z)).card≤
      step.L^4*(step.L*actualOrdinaryEllCoverLength432 z+4*step.L):=by
  classical
  let Q:Finset (Site N.val):=Finset.univ.filter
    (fun x=>q∈actualA0OriginalNativeCenteredRootReads432 step x z)
  let H:=step.L*actualOrdinaryEllCoverLength432 z+4*step.L
  have hMem (x:Q):q∈actualA0OriginalNativeCenteredRootReads432 step x.val z:=
    (Finset.mem_filter.mp x.property).2
  let idx (x:Q):ℕ:=Classical.choose (List.mem_iff_getElem.mp (hMem x))
  have hIdx (x:Q):∃h:idx x<(actualA0OriginalNativeCenteredRootReads432 step x.val z).length,
      (actualA0OriginalNativeCenteredRootReads432 step x.val z)[idx x]=q:=
    Classical.choose_spec (List.mem_iff_getElem.mp (hMem x))
  have hBound (x:Q):idx x<H:=(Classical.choose (hIdx x)).trans_le
    (actualA0OriginalNativeCenteredRootReadLength432 step x.val z)
  let f:Q→HistAlias step.L×Fin H:=fun x=>
    (actualA0PhysicalResidueDigit432 step (actualA0OriginalNativeSiteCoord432 x.val),⟨idx x,hBound x⟩)
  have hF:Function.Injective f:=by
    intro x y hf
    have hr:=congrArg Prod.fst hf
    have hi:idx x=idx y:=congrArg (fun u=>u.2.val) hf
    have hp:=actualA0OriginalNativeCenteredRouteResidue432 step x.val y.val z hr
    apply Subtype.ext
    obtain ⟨hx,hxe⟩:=hIdx x
    obtain ⟨hy,hye⟩:=hIdx y
    apply actualA0OriginalNativeRouteReadIndexInj432 (actualA0OriginalNativeCenteredRootRoute432 step x.val z) (idx x)
    · exact hxe.trans (by simpa [←hp,←hi,actualA0OriginalNativeCenteredRootReads432] using hye.symm)
  have hc:=Fintype.card_le_of_injective f hF
  rw [Fintype.card_coe] at hc
  simpa [Q,H,Fintype.card_prod,Fintype.card_fin,HistAlias,Fintype.card_fun] using hc

/-- Raw flat literal coefficient mass of all genuine fine source
sites whose canonical path hits the fixed physical stored link.
For a given x,z the coarse root is unique, so exactly 4×4 axes
and no second coarse volume. -/
def actualA0OriginalNativeCenteredRootHitMass432(S:ActualDiagonalPoleSplit)
    (η:ℝ)(q:Link N.val)(z:LiftVector):ℝ:=
  ∑x∈(Finset.univ:Finset (Site N.val)).filter
    (fun x=>q∈actualA0OriginalNativeCenteredRootReads432 step x z),
      ∑i:Fin 4,∑j:Fin 4,
        |actualA0LiteralNativeCenteredPhysicalCoeff432 S step
          (actualA0OriginalNativeSiteCoord432 x) i j z| *
          actualA0NativeFineRootWeight432 step η (actualA0OriginalNativeSiteCoord432 x) z

theorem actualA0OriginalNativeCenteredRootHitMassPrice432(S:ActualDiagonalPoleSplit)
    (η C:ℝ)(hη:0<η)(hC:0≤C)
    (hP:∀(x:A0NativeSite432 N)(i j:Fin 4)(z:LiftVector),
      |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (q:Link N.val)(z:LiftVector):
    actualA0OriginalNativeCenteredRootHitMass432 step S η q z≤
      16*(step.L:ℝ)^5*(4+4/η)*C*Real.exp (2*η)*
        Real.exp (-(η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  classical
  let d:ℝ:=actualOrdinaryEllCoverLength432 z
  let P:=C*Real.exp (2*η)*Real.exp (-(η/2)*d)
  have hd:0≤d:=by positivity
  have hP0:0≤P:=by dsimp [P]; positivity
  have hOne (x:Site N.val)(i j:Fin 4):
      |actualA0LiteralNativeCenteredPhysicalCoeff432 S step (actualA0OriginalNativeSiteCoord432 x) i j z| *
      actualA0NativeFineRootWeight432 step η (actualA0OriginalNativeSiteCoord432 x) z≤P:=by
    calc
      _≤(C*Real.exp (-η*d))*(Real.exp (2*η)*actualA0NativeRootWeight432 η z):=
        mul_le_mul (hP _ _ _ _) (actualA0NativeFineRootWeightLe432 step η hη _ _) (Real.exp_pos _).le
          (mul_nonneg hC (Real.exp_pos _).le)
      _=P:=by
        unfold actualA0NativeRootWeight432
        dsimp [P,d]
        rw [show (C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))) *
            (Real.exp (2*η)*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))=
            C*Real.exp (2*η)*(Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))*
              Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))) by ring,
          ←Real.exp_add]
        congr 1
        ring_nf
  let Q:Finset (Site N.val):=Finset.univ.filter
    (fun x=>q∈actualA0OriginalNativeCenteredRootReads432 step x z)
  have hc:(Q.card:ℝ)≤(step.L:ℝ)^4*((step.L:ℝ)*d+4*(step.L:ℝ)):=by
    dsimp [Q,d]
    exact_mod_cast (actualA0OriginalNativeCenteredRootHitCard432 step q z)
  have hh:actualA0OriginalNativeCenteredRootHitMass432 step S η q z≤
      (Q.card:ℝ)*(16*P):=by
    unfold actualA0OriginalNativeCenteredRootHitMass432
    change (∑x∈Q,∑i:Fin 4,∑j:Fin 4,_)≤_
    calc
      _≤∑x∈Q,∑i:Fin 4,∑j:Fin 4,P:=
        Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hOne x i j
      _=_:=by simp [nsmul_eq_mul]; ring_nf; simp
  have hExp:d≤(4/η)*Real.exp ((η/4)*d):=by
    have h:=Real.add_one_le_exp ((η/4)*d)
    have hE:η*d≤4*Real.exp ((η/4)*d):=by linarith
    calc
      d≤(4*Real.exp ((η/4)*d))/η:=(le_div_iff₀ hη).mpr (by linarith)
      _=_:=by ring
  have hPoly:d+4≤(4+4/η)*Real.exp ((η/4)*d):=by
    have he:1≤Real.exp ((η/4)*d):=Real.one_le_exp (by positivity)
    nlinarith [hExp,mul_le_mul_of_nonneg_left he (by norm_num: (0:ℝ)≤4)]
  calc
    _≤((step.L:ℝ)^4*((step.L:ℝ)*d+4*(step.L:ℝ)))*(16*P):=
      hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    _=16*(step.L:ℝ)^5*C*Real.exp (2*η)*(Real.exp (-(η/2)*d)*(d+4)):=by dsimp [P]; ring
    _≤16*(step.L:ℝ)^5*C*Real.exp (2*η)*
        (Real.exp (-(η/2)*d)*((4+4/η)*Real.exp ((η/4)*d))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPoly (Real.exp_pos _).le) (by positivity)
    _=_:=by
      rw [show Real.exp (-(η/2)*d)*((4+4/η)*Real.exp ((η/4)*d))=
        (4+4/η)*(Real.exp (-(η/2)*d)*Real.exp ((η/4)*d)) by ring,←Real.exp_add]
      have he:-(η/2)*d+(η/4)*d=-(η/4)*d:=by ring
      rw [he]
      ring


theorem actualA0OriginalNativeCenteredRootHitSummable432(S:ActualDiagonalPoleSplit)
    (η C:ℝ)(hη:0<η)(hC:0≤C)
    (hP:∀(x:A0NativeSite432 N)(i j:Fin 4)(z:LiftVector),
      |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (q:Link N.val):
    Summable (actualA0OriginalNativeCenteredRootHitMass432 step S η q)∧
      (∑'z:LiftVector,actualA0OriginalNativeCenteredRootHitMass432 step S η q z)≤
        16*(step.L:ℝ)^5*(4+4/η)*C*Real.exp (2*η)*
          ((1+Real.exp (-(η/4)))/(1-Real.exp (-(η/4))))^4:=by
  let B:=16*(step.L:ℝ)^5*(4+4/η)*C*Real.exp (2*η)
  have hS:Summable (fun z:LiftVector=>B*Real.exp (-(η/4)*(actualOrdinaryEllCoverLength432 z:ℝ))):=
    (actualA0FixedLiftMassSummable432 (η/4) (by positivity)).mul_left B
  have h0:∀z:LiftVector,0≤actualA0OriginalNativeCenteredRootHitMass432 step S η q z:=by
    intro z
    unfold actualA0OriginalNativeCenteredRootHitMass432
    exact Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hR:=actualA0OriginalNativeCenteredRootHitMassPrice432 step S η C hη hC hP q
  have ht:=Summable.of_nonneg_of_le h0 hR hS
  refine ⟨ht,(ht.tsum_le_tsum hR hS).trans_eq ?_⟩
  rw [tsum_mul_left]
  exact congrArg (B*·) (actualA0FixedLiftMassExact432 (η/4) (by positivity))

end

noncomputable section
def ActualA0OriginalNativeCenteredRootHitSummability432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep):Prop:=
  ∃η C:ℝ,0<η∧0≤C∧∀(N:ℕ+)(q:Link N.val),
    Summable (actualA0OriginalNativeCenteredRootHitMass432 step S η q)∧
      (∑'z:LiftVector,actualA0OriginalNativeCenteredRootHitMass432 step S η q z)≤
        16*(step.L:ℝ)^5*(4+4/η)*C*Real.exp (2*η)*
          ((1+Real.exp (-(η/4)))/(1-Real.exp (-(η/4))))^4

theorem actualA0OriginalNativeCenteredRootHitFromLiteral432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:ActualA0LiteralNativeCenteredExplicitWeightedCover432 S step):
    ActualA0OriginalNativeCenteredRootHitSummability432 S step:=by
  obtain ⟨η,C,hη,hC,hB⟩:=h
  refine ⟨η,C,hη,hC,?_⟩
  intro N q
  exact actualA0OriginalNativeCenteredRootHitSummable432 step S η C hη hC
    (fun x i j=>(hB N.val x i j).1) q

theorem actualFlagshipBareA0OriginalNativeCenteredRootHit432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0OriginalNativeCenteredRootHitSummability432 (actualOrdinaryBareDiagonalHistory432 steps) step:=
  actualA0OriginalNativeCenteredRootHitFromLiteral432 _ step
    (actualFlagshipBareA0LiteralNativeCenteredExplicitWeightedCover432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

theorem actualHardTwoA0OriginalNativeCenteredRootHit432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0OriginalNativeCenteredRootHitSummability432 (actualDiagonalHistory steps) step:=
  actualA0OriginalNativeCenteredRootHitFromLiteral432 _ step
    (actualHardTwoA0LiteralNativeCenteredExplicitWeightedCover432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRouteReadIndexInj432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRouteResidue432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRootHitCard432

#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRootHitMassPrice432

#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRootHitSummable432

#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0OriginalNativeCenteredRootHit432
#print axioms Step17Source.Occupied.Marked.actualHardTwoA0OriginalNativeCenteredRootHit432

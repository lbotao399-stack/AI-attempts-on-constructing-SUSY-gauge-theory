import Step05ActualBareFixedRootedStrikeSeries432
import Mathlib.Tactic

/-! Summation of the actual fixed (n,r) rooted strike sequence
majorant, including exact original current-region selected conductance
as the link budget. Fixed stage and physical admissible rate, no
claim about native derivative/selector or complete hIso. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N:ℕ+}{k:ℕ}

theorem actualBareRootConductanceFixedMajorSummable432
    (H q T dH dD dT B ε:ℝ)(r:ℕ)(hq:0<q)(hq1:q<1):
    Summable (fun n:ℕ=>actualBareRootConductanceFixedMajor432 H q T dH dD dT B ε n r):=by
  have hg:Summable (fun n:ℕ=>q^n):=
    summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hq.le] using hq1)
  have hd:=actualBareStruckDCountSummable432 q hq hq1
  have he:∀n:ℕ,actualBareRootConductanceFixedMajor432 H q T dH dD dT B ε n r=
      ((2*B/32)*ε)*((dH*T^r)*q^n+(H*dD*T^r)*((n:ℝ)*q^(n-1))+
        (H*dT*(r:ℝ)*T^(r-1))*q^n):=by
    intro n;unfold actualBareRootConductanceFixedMajor432;ring
  simpa only [he] using
    (((hg.mul_left (dH*T^r)).add (hd.mul_left (H*dD*T^r))).add
      (hg.mul_left (H*dT*(r:ℝ)*T^(r-1)))).mul_left ((2*B/32)*ε)

theorem actualBareRootedPositionPriceNonneg432
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
    (F:ActualBareRootFactor432)(l r:List ActualBareRootFactor432)
    (stride:ℕ)(a:ℝ)(ha:a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength):
    0≤actualBareRootedPositionPrice432 V e g F l r stride a:=by
  have hRoute (V:Paper.GaugeField N)(l:List ActualBareRootFactor432):
      ∀i j,0≤actualBarePositiveRoute432 ((actualBareRootFactorList432 l V stride a).map Prod.fst) i j:=by
    have hh:∀p∈actualBareRootFactorList432 l V stride a,actualBarePositiveKernelBound432 p.1 p.2:=by
      intro p hp
      rcases List.mem_map.mp hp with ⟨F,hF,he⟩
      rw [←he];exact actualBareRootFactorKernelBound432 F V stride a ha
    exact (actualBarePositiveRouteBound432 _ hh).2.1
  unfold actualBareRootedPositionPrice432 actualBareStruckAllSequencePrice432
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun i _=>hRoute _ l i x))
    (by unfold actualBareSingleMIDStruckKernel432 actualBareHullWeight432;positivity))
    (Finset.sum_nonneg (fun j _=>hRoute _ r y j))

theorem actualBareRootedFixedStrikeWeightedNonneg432
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)(stride:ℕ)(a:ℝ)
    (n:ℕ)(r:Fin actualBareSignBlockLength)
    (ha:a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength):
    0≤actualBareRootedFixedStrikeWeighted432 V e g stride a n r:=by
  unfold actualBareRootedFixedStrikeWeighted432 actualBareRootedFixedStrikePrice432
  have h (F:ActualBareRootFactor432)(l r:List ActualBareRootFactor432):
      0≤actualBareRootedPositionPrice432 V e g F l r stride a:=
    actualBareRootedPositionPriceNonneg432 V e g F l r stride a ha
  exact mul_nonneg (mul_nonneg (by norm_num) (YM.CF.SignScalar.c_nn _))
    (add_nonneg (add_nonneg (h _ _ _) (Finset.sum_nonneg (fun j _=>h _ _ _)))
      (Finset.sum_nonneg (fun j _=>h _ _ _)))

def actualBareRootedConductanceConstant432 (C:ActualBareRootFactor432→ℝ)(stride:ℕ)(a:ℝ):ℝ:=
  let H:=actualBareRootFactorCap432 .H stride a
  let q:=actualBareRootFactorCap432 .D stride a
  let T:=actualBareRootFactorCap432 .T stride a
  let dH:=actualBareRootedStrikeConst432 C .H stride a
  let dD:=actualBareRootedStrikeConst432 C .D stride a
  let dT:=actualBareRootedStrikeConst432 C .T stride a
  (2*actualBareRootedMaxAnchor432/32)*
    ∑r:Fin actualBareSignBlockLength,
      (dH*T^r.val/(1-q)+H*dD*T^r.val/(1-q)^2+
        H*dT*(r.val:ℝ)*T^(r.val-1)/(1-q))

def actualBareRootedSingleMIDConductancePrice432
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
    (stride:ℕ)(a:ℝ):ℝ:=
  ∑r:Fin actualBareSignBlockLength,∑'n:ℕ,actualBareRootedFixedStrikeWeighted432 V e g stride a n r

theorem actualBareRootedSingleMIDConductancePriceCap432:
    ∃ C:ActualBareRootFactor432→ℝ,(∀F,0≤C F) ∧
    ∀ (N:ℕ+)(V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)(stride:ℕ)(a:ℝ),
      a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength→
      (∀r:Fin actualBareSignBlockLength,
        Summable (fun n=>actualBareRootedFixedStrikeWeighted432 V e g stride a n r)) ∧
      actualBareRootedSingleMIDConductancePrice432 V e g stride a≤
        actualBareRootedConductanceConstant432 C stride a*actualAdjointConductance432 g (V e):=by
  obtain ⟨C,hC,hcap⟩:=actualBareRootedFixedStrikeCap432
  refine ⟨C,hC,?_⟩
  intro N V e g stride a ha
  let H:=actualBareRootFactorCap432 .H stride a
  let q:=actualBareRootFactorCap432 .D stride a
  let T:=actualBareRootFactorCap432 .T stride a
  let dH:=actualBareRootedStrikeConst432 C .H stride a
  let dD:=actualBareRootedStrikeConst432 C .D stride a
  let dT:=actualBareRootedStrikeConst432 C .T stride a
  let B:=actualBareRootedMaxAnchor432
  let ε:=actualAdjointConductance432 g (V e)
  have hq:0<q:=by unfold q actualBareRootFactorCap432;norm_num
  have hq1:q<1:=by unfold q actualBareRootFactorCap432;norm_num
  have hsum (r:Fin actualBareSignBlockLength):
      Summable (fun n=>actualBareRootConductanceFixedMajor432 H q T dH dD dT B ε n r.val):=
    actualBareRootConductanceFixedMajorSummable432 H q T dH dD dT B ε r.val hq hq1
  have hb (r:Fin actualBareSignBlockLength)(n:ℕ):
      actualBareRootedFixedStrikeWeighted432 V e g stride a n r≤
      actualBareRootConductanceFixedMajor432 H q T dH dD dT B ε n r.val:=
    hcap N V e g stride a n r ha
  have hp (r:Fin actualBareSignBlockLength):
      Summable (fun n=>actualBareRootedFixedStrikeWeighted432 V e g stride a n r):=
    Summable.of_nonneg_of_le
      (fun n=>actualBareRootedFixedStrikeWeightedNonneg432 V e g stride a n r ha)
      (hb r) (hsum r)
  refine ⟨hp,?_⟩
  unfold actualBareRootedSingleMIDConductancePrice432 actualBareRootedConductanceConstant432
  calc
    _≤∑r:Fin actualBareSignBlockLength,
      ∑'n:ℕ,actualBareRootConductanceFixedMajor432 H q T dH dD dT B ε n r.val:=
      Finset.sum_le_sum (fun r _=>(hp r).tsum_le_tsum (hb r) (hsum r))
    _=_:=by
      simp_rw [actualBareRootConductanceFixedMajorTsum432 H q T dH dD dT B ε _ hq hq1]
      rw [←Finset.mul_sum];dsimp [H,q,T,dH,dD,dT,B,ε];ring

/-- For the original actual region C_j, a numerical inner telescope
may supply different actual intermediate base fields at different e.
Each still has its true unswitched value X(e), changed to Vs(e).
This sums their true positive conductance majorants without creating
another physical region, priority order or gauge measure. -/
theorem actualBareRootedOriginalRegionConductancePriceCap432:
    ∃ C:ActualBareRootFactor432→ℝ,(∀F,0≤C F) ∧
    ∀ {N:ℕ+}{k:ℕ}(X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
      (S:Finset (ActualMidStoredLink432 N))
      (order:(actualMidChangedRegionGraph432 S).ConnectedComponent≃Fin k)(j:Fin k)
      (base:ActualMidStoredLink432 N→Paper.GaugeField N)(stride:ℕ)(a:ℝ),
      a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength→
      (∀e∈S,actualMidRegionOf432 S order e=some j→base e e=X e)→
      (∑e∈S,if actualMidRegionOf432 S order e=some j then
         actualBareRootedSingleMIDConductancePrice432 (base e) e (Paper.fermionLinks UfineStar e) stride a
       else 0)≤actualBareRootedConductanceConstant432 C stride a*
          actualSelectedRegionConductance432 X UfineStar S order j:=by
  obtain ⟨C,hC,h⟩:=actualBareRootedSingleMIDConductancePriceCap432
  refine ⟨C,hC,?_⟩
  intro N k X UfineStar S order j base stride a ha hbase
  unfold actualSelectedRegionConductance432
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  by_cases hr:actualMidRegionOf432 S order e=some j
  · rw [if_pos hr,if_pos hr]
    have hp:actualAdjointConductance432 (Paper.fermionLinks UfineStar e) (base e e)=
        actualSelectedMIDConductance432 X UfineStar e:=by
      rw [hbase e he hr]
      unfold actualSelectedMIDConductance432 actualAdjointConductance432
      exact norm_sub_rev _ _
    rw [←hp]
    exact (h N (base e) e (Paper.fermionLinks UfineStar e) stride a ha).2
  · simp [hr]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareRootedOriginalRegionConductancePriceCap432

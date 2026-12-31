import Step05ActualBareTrueFactorSequenceRootDelta432
import Step05ActualBareConductanceGeometricTsum432
import Mathlib.Tactic

/-! Actual H,D^n,T^r struck-position finite root price.
Each listed factor is the literal original grouped bare factor.
The inner numerical single-link telescope is evaluated on the
actual same physical link e; prefix uses plus and suffix minus.
This is its positive rooted sequence majorant before the outer
summation, not signed matrix cancellation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N:ℕ+}

def actualBareRootedPositionPrice432 (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)
    (g:Paper.SU2)(F:ActualBareRootFactor432)(l r:List ActualBareRootFactor432)
    (stride:ℕ)(a:ℝ):ℝ:=
  actualBareStruckAllSequencePrice432
    (actualBarePositiveRoute432 ((actualBareRootFactorList432 l (actualNumericalSingleMIDReplace432 V e g) stride a).map Prod.fst))
    (actualBareSingleMIDStruckKernel432 (actualBareRootFactorMatrix432 F) (actualBareRootFactorRad432 F) V e g stride a)
    (actualBarePositiveRoute432 ((actualBareRootFactorList432 r V stride a).map Prod.fst))

def actualBareRootedFixedStrikePrice432 (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)
    (g:Paper.SU2)(stride:ℕ)(a:ℝ)(n r:ℕ):ℝ:=
    actualBareRootedPositionPrice432 V e g .H [] (List.replicate n .D++List.replicate r .T) stride a+
    (∑j:Fin n,actualBareRootedPositionPrice432 V e g .D
      (.H::List.replicate j.val .D) (List.replicate (n-j.val-1) .D++List.replicate r .T) stride a)+
    (∑j:Fin r,actualBareRootedPositionPrice432 V e g .T
      (.H::(List.replicate n .D++List.replicate j.val .T)) (List.replicate (r-j.val-1) .T) stride a)

def actualBareRootedFixedStrikeWeighted432 (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)
    (g:Paper.SU2)(stride:ℕ)(a:ℝ)(n:ℕ)(r:Fin actualBareSignBlockLength):ℝ:=
    (1/32:ℝ)*(YM.CF.SignScalar.c (n*actualBareSignBlockLength+r.val))*
      actualBareRootedFixedStrikePrice432 V e g stride a n r.val

def actualBareRootedStrikeConst432 (C:ActualBareRootFactor432→ℝ)(F:ActualBareRootFactor432)(stride:ℕ)(a:ℝ):ℝ:=
  let rad:=actualBareRootFactorRad432 F
  actualBareHullWeight432 rad stride a*(12*((2*rad+1:ℕ):ℝ)^4*C F)

def actualBareRootedMaxAnchor432:ℝ:=4*((4*actualBareSignBlockLength+5:ℕ):ℝ)^4

private theorem actualBareRootedRadiusAnchorLe432 (F:ActualBareRootFactor432):
    4*((2*actualBareRootFactorRad432 F+5:ℕ):ℝ)^4≤actualBareRootedMaxAnchor432:=by
  cases F <;> unfold actualBareRootedMaxAnchor432 actualBareRootFactorRad432 actualBareSignBlockLength <;> norm_num

theorem actualBareRootedFixedStrikeCap432:
    ∃ C:ActualBareRootFactor432→ℝ,(∀F,0≤C F) ∧
      ∀ (N:ℕ+)(V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
      (stride:ℕ)(a:ℝ)(n:ℕ)(r:Fin actualBareSignBlockLength),
      a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength→
      actualBareRootedFixedStrikeWeighted432 V e g stride a n r≤
      actualBareRootConductanceFixedMajor432
        (actualBareRootFactorCap432 .H stride a) (actualBareRootFactorCap432 .D stride a)
        (actualBareRootFactorCap432 .T stride a)
        (actualBareRootedStrikeConst432 C .H stride a)
        (actualBareRootedStrikeConst432 C .D stride a)
        (actualBareRootedStrikeConst432 C .T stride a)
        actualBareRootedMaxAnchor432 (actualAdjointConductance432 g (V e)) n r.val :=by
  obtain ⟨C,hC,hseq⟩:=actualBareTrueFactorSequenceRootDelta432
  refine ⟨C,hC,?_⟩
  intro N V e g stride a n r ha
  let H:=actualBareRootFactorCap432 .H stride a
  let q:=actualBareRootFactorCap432 .D stride a
  let T:=actualBareRootFactorCap432 .T stride a
  let dH:=actualBareRootedStrikeConst432 C .H stride a
  let dD:=actualBareRootedStrikeConst432 C .D stride a
  let dT:=actualBareRootedStrikeConst432 C .T stride a
  let B:=actualBareRootedMaxAnchor432
  let ε:=actualAdjointConductance432 g (V e)
  have hε:0≤ε:=by unfold ε actualAdjointConductance432;positivity
  have hcap:∀F:ActualBareRootFactor432,0≤actualBareRootFactorCap432 F stride a:=
    fun F=>actualBareRootFactorCapNonneg432 F stride a
  have hconst:∀F:ActualBareRootFactor432,0≤actualBareRootedStrikeConst432 C F stride a:=by
    intro F;unfold actualBareRootedStrikeConst432 actualBareHullWeight432;positivity
  have hpos (F:ActualBareRootFactor432)(l r:List ActualBareRootFactor432):
      actualBareRootedPositionPrice432 V e g F l r stride a≤
       2*B*((l.map fun F=>actualBareRootFactorCap432 F stride a).prod)*
         (actualBareRootedStrikeConst432 C F stride a*ε)*
       ((r.map fun F=>actualBareRootFactorCap432 F stride a).prod):=by
    have h0:=hseq N V e g F l r stride a ha
    unfold actualBareRootedPositionPrice432
    apply h0.trans
    have hB:=actualBareRootedRadiusAnchorLe432 F
    unfold actualBareRootedStrikeConst432 ε
    gcongr
    linarith
  have hH:actualBareRootedPositionPrice432 V e g .H []
      (List.replicate n .D++List.replicate r.val .T) stride a≤2*B*ε*(dH*q^n*T^r.val):=by
    calc
      _≤_:=hpos .H [] (List.replicate n .D++List.replicate r.val .T)
      _=_:=by simp [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,H,q,T,dH];ring
  have hD:∀j:Fin n,actualBareRootedPositionPrice432 V e g .D
      (.H::List.replicate j.val .D) (List.replicate (n-j.val-1) .D++List.replicate r.val .T) stride a
      ≤2*B*ε*(H*dD*q^(n-1)*T^r.val):=by
    intro j
    calc
      _≤_:=hpos .D (.H::List.replicate j.val .D)
        (List.replicate (n-j.val-1) .D++List.replicate r.val .T)
      _=_:=by
        simp [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,H,q,T,dD]
        rw [show n-1=j.val+(n-j.val-1) by omega,pow_add]
        ring
  have hT:∀j:Fin r.val,actualBareRootedPositionPrice432 V e g .T
      (.H::(List.replicate n .D++List.replicate j.val .T)) (List.replicate (r.val-j.val-1) .T) stride a
      ≤2*B*ε*(H*dT*q^n*T^(r.val-1)):=by
    intro j
    calc
      _≤_:=hpos .T (.H::(List.replicate n .D++List.replicate j.val .T))
        (List.replicate (r.val-j.val-1) .T)
      _=_:=by
        simp [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,H,q,T,dT]
        rw [show r.val-1=j.val+(r.val-j.val-1) by omega,pow_add]
        ring
  have hRoute (V:Paper.GaugeField N)(l:List ActualBareRootFactor432):
      ∀i j,0≤actualBarePositiveRoute432 ((actualBareRootFactorList432 l V stride a).map Prod.fst) i j:=by
    have hh:∀p∈actualBareRootFactorList432 l V stride a,actualBarePositiveKernelBound432 p.1 p.2:=by
      intro p hp
      rcases List.mem_map.mp hp with ⟨F,hF,he⟩
      rw [←he];exact actualBareRootFactorKernelBound432 F V stride a ha
    exact (actualBarePositiveRouteBound432 _ hh).2.1
  have hpos0 (F:ActualBareRootFactor432)(l r:List ActualBareRootFactor432):
      0≤actualBareRootedPositionPrice432 V e g F l r stride a:=by
    unfold actualBareRootedPositionPrice432 actualBareStruckAllSequencePrice432
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun i _=>hRoute _ l i x))
      (by unfold actualBareSingleMIDStruckKernel432 actualBareHullWeight432;positivity))
      (Finset.sum_nonneg (fun j _=>hRoute _ r y j))
  have hz:0≤actualBareRootedFixedStrikePrice432 V e g stride a n r.val:=by
    unfold actualBareRootedFixedStrikePrice432
    exact add_nonneg (add_nonneg (hpos0 _ _ _) (Finset.sum_nonneg (fun j _=>hpos0 _ _ _)))
      (Finset.sum_nonneg (fun j _=>hpos0 _ _ _))
  unfold actualBareRootedFixedStrikeWeighted432
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (YM.CF.SignScalar.c_le (n*actualBareSignBlockLength+r.val))
      (by norm_num:(0:ℝ)≤1/32)) hz).trans
  rw [mul_one]
  unfold actualBareRootedFixedStrikePrice432
  have hd:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin n)))=>hD j)
  have ht:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin r.val)))=>hT j)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hH hd) ht)
    (by norm_num:(0:ℝ)≤1/32)).trans_eq
  simp [actualBareRootConductanceFixedMajor432,H,q,T,dH,dD,dT,B,ε]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareRootedFixedStrikeCap432

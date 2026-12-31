import Step05ActualBareSingleMIDRootedFiniteSequence432
import Mathlib.Tactic

/-! Actual H/D/T tags instantiate the finite rooted strike bound.
Prefix uses the true numerical plus inner hybrid, suffix the same
minus hybrid. Genuine full cap q and finite original H/T bounds.
No invented route factor, root or physical mixed gauge integral. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeAdjointPathLipschitz851
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

inductive ActualBareRootFactor432
  | H
  | D
  | T
deriving DecidableEq

def actualBareRootFactorRad432 :ActualBareRootFactor432→ℕ
  | .H=>1
  | .D=>2*actualBareSignBlockLength
  | .T=>2

def actualBareRootFactorMatrix432 (F:ActualBareRootFactor432)(V:Paper.GaugeField N):Paper.FieldOp N:=
  match F with
  | .H=>actualBareMIDH V
  | .D=>actualBareMIDCappedPower actualBareSignBlockLength V
  | .T=>actualBareMIDSlack V

theorem actualBareRootFactorStrict432 (F:ActualBareRootFactor432):
    YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareRootFactorMatrix432 F V)
      (actualBareRootFactorRad432 F):=by
  cases F
  · exact actualBareMIDHStrict432 N
  · simpa [actualBareRootFactorRad432,actualBareRootFactorMatrix432,mul_comm] using
      actualBareMIDCappedPowerStrict N actualBareSignBlockLength
  · exact actualBareMIDSlackStrict N

def actualBareRootFactorKernel432 (F:ActualBareRootFactor432)(V:Paper.GaugeField N)
    (stride:ℕ)(a:ℝ):ActualBarePositiveKernel432 N:=
  fun i j=>actualBareHullWeight432 (actualBareRootFactorRad432 F) stride a*
    ‖actualBareEncoderSpinBlock432 (actualBareRootFactorMatrix432 F V) i j‖

def actualBareRootFactorCap432 (F:ActualBareRootFactor432)(stride:ℕ)(a:ℝ):ℝ:=
  match F with
  | .H=>actualBareHullWeight432 1 stride a*(12*(3:ℝ)^4*13)
  | .D=>1/4
  | .T=>actualBareHullWeight432 2 stride a*(12*(5:ℝ)^4*2)

theorem actualBareRootFactorCapNonneg432 (F:ActualBareRootFactor432)(stride:ℕ)(a:ℝ):
    0≤actualBareRootFactorCap432 F stride a:=by cases F <;> unfold actualBareRootFactorCap432 actualBareHullWeight432 <;> positivity

private theorem actualBareEncoderBaseCol432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (F:ActualBareRootFactor432)(ha:a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength)
    (j:SpinSite N):
    ∑i:SpinSite N,actualBareRootFactorKernel432 F V stride a i j≤actualBareRootFactorCap432 F stride a:=by
  cases F with
  | H=>
    unfold actualBareRootFactorKernel432 actualBareRootFactorCap432 actualBareRootFactorRad432 actualBareRootFactorMatrix432
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (actualBareEncoderStrictBlockCol432 actualBareMIDH 1 (actualBareMIDHStrict432 N)
        V 13 (by norm_num) (fun p q=>(matrixEntryL2Bound _ p q).trans (actualBareMIDHNorm V)) j)
      (by unfold actualBareHullWeight432;positivity)
  | T=>
    unfold actualBareRootFactorKernel432 actualBareRootFactorCap432 actualBareRootFactorRad432 actualBareRootFactorMatrix432
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (actualBareEncoderStrictBlockCol432 actualBareMIDSlack 2 (actualBareMIDSlackStrict N)
        V 2 (by norm_num) (fun p q=>(matrixEntryL2Bound _ p q).trans (actualBareMIDSlackNormAll V)) j)
      (by unfold actualBareHullWeight432;positivity)
  | D=>
    let k:=actualBareSignBlockLength
    have hs:YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareMIDCappedPower k V) (2*k):=by
      simpa [mul_comm] using actualBareMIDCappedPowerStrict N k
    have h0:=actualBareEncoderStrictBlockCol432 _ _ hs V (8*actualBareSignRho^k)
      (by unfold actualBareSignRho;positivity) (actualBareCappedEntryBound k V) j
    have hb:∑i:SpinSite N,‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower k V) i j‖≤actualBareRowBudget k:=by
      apply h0.trans_eq;unfold actualBareRowBudget;push_cast;ring
    have he:actualBareHullWeight432 (2*k) stride a≤2:=by
      unfold actualBareHullWeight432
      have hEq:((32*(2*(2*k)+5:ℕ)^4:ℕ):ℝ)=(actualBareBlockHull k:ℝ):=by
        unfold actualBareBlockHull;congr 3;omega
      rw [hEq,←Real.exp_log (by norm_num:(0:ℝ)<2)]
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq
        (by unfold actualBareBlockRate;field_simp;unfold actualBareBlockHull;positivity)
    unfold actualBareRootFactorKernel432 actualBareRootFactorCap432 actualBareRootFactorRad432 actualBareRootFactorMatrix432
    rw [←Finset.mul_sum]
    exact (mul_le_mul he hb (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (by norm_num)).trans
      ((mul_lt_mul_of_pos_left actualBareGroupRowSmall (by norm_num)).trans_eq (by norm_num)).le

theorem actualBareRootFactorKernelBound432 (F:ActualBareRootFactor432)(V:Paper.GaugeField N)
    (stride:ℕ)(a:ℝ)(ha:a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength):
    actualBarePositiveKernelBound432 (actualBareRootFactorKernel432 F V stride a)
      (actualBareRootFactorCap432 F stride a):=by
    refine ⟨actualBareRootFactorCapNonneg432 F stride a,?_,?_,actualBareEncoderBaseCol432 V stride a F ha⟩
    · intro i j;unfold actualBareRootFactorKernel432 actualBareHullWeight432;positivity
    · cases F
      · exact actualBareEncoderHRow432 V stride a
      · intro i;exact (actualBareEncoderDBaseRow432 V stride a ha i).le
      · exact actualBareEncoderTRow432 V stride a

theorem actualBareRootFactorEntryDelta432:
    ∃ C:ActualBareRootFactor432→ℝ,(∀F,0≤C F) ∧
    ∀ (N:ℕ+)(V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
      (F:ActualBareRootFactor432)(p q:Paper.Component N),
      ‖actualBareRootFactorMatrix432 F (actualNumericalSingleMIDReplace432 V e g) p q-
        actualBareRootFactorMatrix432 F V p q‖≤C F*actualAdjointConductance432 g (V e):=by
  obtain ⟨C,hC,hE⟩:=actualSingleMIDCappedEntryDelta432
  let K:=actualBareSignBlockLength
  let C':ActualBareRootFactor432→ℝ
    | .H=>24
    | .T=>26*24/256
    | .D=>C*((K:ℝ)*2^K*(26*24/256:ℝ))
  refine ⟨C',fun F=>by cases F <;> dsimp [C'] <;> positivity,?_⟩
  intro N V e g F p q
  cases F
  · exact (matrixEntryL2Bound (actualBareMIDH (actualNumericalSingleMIDReplace432 V e g)-actualBareMIDH V) p q).trans
      (actualSingleMIDHDelta432 V e g)
  · exact (hE N V e g K p q).trans_eq (by dsimp [C'];ring)
  · exact (matrixEntryL2Bound (actualBareMIDSlack (actualNumericalSingleMIDReplace432 V e g)-actualBareMIDSlack V) p q).trans
      (actualSingleMIDTDelta432 V e g)

def actualBareRootFactorList432 (l:List ActualBareRootFactor432)(V:Paper.GaugeField N)
    (stride:ℕ)(a:ℝ):List (ActualBarePositiveKernel432 N×ℝ):=
  l.map (fun F=>(actualBareRootFactorKernel432 F V stride a,actualBareRootFactorCap432 F stride a))

theorem actualBareTrueFactorSequenceRootDelta432:
    ∃ C:ActualBareRootFactor432→ℝ,(∀F,0≤C F) ∧
      ∀ (N:ℕ+)(V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
      (F:ActualBareRootFactor432)(l r:List ActualBareRootFactor432)(stride:ℕ)(a:ℝ),
      a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength→
      let rad:=actualBareRootFactorRad432 F
      let d:=actualBareHullWeight432 rad stride a*
        (12*((2*rad+1:ℕ):ℝ)^4*C F*actualAdjointConductance432 g (V e))
      actualBareStruckAllSequencePrice432
        (actualBarePositiveRoute432 ((actualBareRootFactorList432 l (actualNumericalSingleMIDReplace432 V e g) stride a).map Prod.fst))
        (actualBareSingleMIDStruckKernel432 (actualBareRootFactorMatrix432 F) rad V e g stride a)
        (actualBarePositiveRoute432 ((actualBareRootFactorList432 r V stride a).map Prod.fst))≤
        8*((2*rad+5:ℕ):ℝ)^4*
        ((l.map (fun G=>actualBareRootFactorCap432 G stride a)).prod)*d*
          ((r.map (fun G=>actualBareRootFactorCap432 G stride a)).prod):=by
  obtain ⟨C,hC,hE⟩:=actualBareRootFactorEntryDelta432
  refine ⟨C,hC,?_⟩
  intro N V e g F l r stride a ha rad d
  let L:=actualBareRootFactorList432 l (actualNumericalSingleMIDReplace432 V e g) stride a
  let R:=actualBareRootFactorList432 r V stride a
  have hL:∀p∈L,actualBarePositiveKernelBound432 p.1 p.2:=by
    intro p hp
    rcases List.mem_map.mp hp with ⟨F,hF,he⟩
    rw [←he]
    exact actualBareRootFactorKernelBound432 F _ stride a ha
  have hR:∀p∈R,actualBarePositiveKernelBound432 p.1 p.2:=by
    intro p hp
    rcases List.mem_map.mp hp with ⟨F,hF,he⟩
    rw [←he]
    exact actualBareRootFactorKernelBound432 F V stride a ha
  simpa [L,R,actualBareRootFactorList432,List.map_map] using
    actualBareSingleMIDRootedFiniteSequenceBound432 (actualBareRootFactorMatrix432 F) rad
      (actualBareRootFactorStrict432 F) V e g (C F) (hC F) (hE N V e g F)
      stride a L R hL hR

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareTrueFactorSequenceRootDelta432

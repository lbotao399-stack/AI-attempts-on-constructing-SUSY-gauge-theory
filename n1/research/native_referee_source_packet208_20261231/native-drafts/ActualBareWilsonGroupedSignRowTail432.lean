import ActualBareWilsonGroupedSign432
import OriginalActualNativeFaceSelectorBall851
import YM.CF.Support.Toll

/-! Actual global bare grouped block row/column estimate and convergent
operator tail, even on off-cap arbitrary MID gauge arrays. Physical
full block hull is charged by a fixed connected support reserve.
No general smooth-kernel oracle. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix YM.CF
open XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

theorem actualMIDSeparationInBall (b:ℕ)(x y:Paper.Lattice N)
    (h:YM.Lattice.separation x y≤b):y∈actualSiteBall b x:=by
  let z:=YM.Lattice.lift (y-x)
  have hyx:YM.Lattice.separation y x≤b:=by simpa [YM.Lattice.separation_comm y x] using h
  have hz:∀i:Fin 4,|z i|≤(b:ℤ):=by
    intro i
    rw [←Int.natCast_natAbs]
    exact_mod_cast (YM.Lattice.component_le (y-x) i).trans hyx
  have he:torusShift x z=y:=by
    funext i
    have hw:=congrFun (YM.Lattice.wrap_lift (y-x)) i
    change x i+(z i:ZMod N.val)=y i
    rw [show (z i:ZMod N.val)=y i-x i from hw]
    ring
  exact he ▸ shiftInBall b x z hz

/-- Each physical scalar block entry is priced by its complete HS
cap. The chosen rational 8 safely bounds 2√12 without irrational
numeric approximations. -/
theorem actualBareCappedEntryBound (k:ℕ)(V:Paper.GaugeField N)(p q:Paper.Component N):
    ‖actualBareMIDCappedPower k V p q‖≤8*actualBareSignRho^k:=by
  classical
  let A:=actualBareMIDCappedPower k V
  have h0:‖A p q‖^2≤actualSiteBlockHSsq A p.1 q.1:=by
    unfold actualSiteBlockHSsq
    exact (Finset.single_le_sum (fun b _=>sq_nonneg (‖A p (q.1,b.1,b.2)‖)) (Finset.mem_univ (q.2.1,q.2.2))).trans
      (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>sq_nonneg (‖A (p.1,a.1,a.2) (q.1,b.1,b.2)‖)))
        (Finset.mem_univ (p.2.1,p.2.2)))
  have hcap:=actualCappedMatrixBlockCap k ((actualBareMIDSlack V)^k) p.1 q.1
  have hb:‖A p q‖^2≤(8*actualBareSignRho^k)^2:=by
    calc
      _≤4*actualBareBlockScale k:=h0.trans hcap
      _≤_:=by
        unfold actualBareBlockScale
        rw [show 2*k=k*2 by omega,pow_mul]
        nlinarith [sq_nonneg (actualBareSignRho^k)]
  simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hb (by positivity)

def actualBareRowBudget (k:ℕ):ℝ:=8*12*((4*k+1:ℕ):ℝ)^4*actualBareSignRho^k

/-- Whole scalar row ℓ1: actual site count times 12 spin-color
columns, no full volume. Periodic wraps may coalesce and only reduce
the box count. -/
theorem actualBareCappedRowBudget (k:ℕ)(V:Paper.GaugeField N)(p:Paper.Component N):
    ∑q:Paper.Component N,‖actualBareMIDCappedPower k V p q‖≤actualBareRowBudget k:=by
  classical
  let ball:=actualSiteBall (2*k) p.1
  have hs:=actualBareMIDCappedPowerStrict N k
  let cap:=8*actualBareSignRho^k
  have hp:∀q:Paper.Component N,‖actualBareMIDCappedPower k V p q‖≤
      if q.1∈ball then cap else 0:=by
    intro q
    by_cases h:q.1∈ball
    · rw [if_pos h]
      exact actualBareCappedEntryBound k V p q
    · rw [if_neg h]
      have hd:k*2<YM.Lattice.separation p.1 q.1:=by
        by_contra! hn
        exact h (actualMIDSeparationInBall _ _ _ (by omega))
      rw [hs.stops V p q hd,norm_zero]
  calc
    _≤∑q:Paper.Component N,if q.1∈ball then cap else 0:=
      Finset.sum_le_sum (fun q _=>hp q)
    _=12*(ball.card:ℝ)*cap:=by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_mem]
      simp [cap]
      ring
    _≤actualBareRowBudget k:=by
      have hc:ball.card≤(4*k+1)^4:=by
        have h:=ballCard (2*k) p.1
        exact h.trans_eq (by congr 1;omega)
      unfold actualBareRowBudget
      dsimp [cap]
      gcongr

theorem actualBareCappedColBudget (k:ℕ)(V:Paper.GaugeField N)(q:Paper.Component N):
    ∑p:Paper.Component N,‖actualBareMIDCappedPower k V p q‖≤actualBareRowBudget k:=by
  classical
  let ball:=actualSiteBall (2*k) q.1
  have hs:=actualBareMIDCappedPowerStrict N k
  let cap:=8*actualBareSignRho^k
  have hp:∀p:Paper.Component N,‖actualBareMIDCappedPower k V p q‖≤
      if p.1∈ball then cap else 0:=by
    intro p
    by_cases h:p.1∈ball
    · rw [if_pos h]
      exact actualBareCappedEntryBound k V p q
    · rw [if_neg h]
      have hd:k*2<YM.Lattice.separation p.1 q.1:=by
        by_contra! hn
        exact h (actualMIDSeparationInBall _ _ _ (by rw [YM.Lattice.separation_comm];omega))
      rw [hs.stops V p q hd,norm_zero]
  calc
    _≤∑p:Paper.Component N,if p.1∈ball then cap else 0:=Finset.sum_le_sum (fun p _=>hp p)
    _=12*(ball.card:ℝ)*cap:=by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_mem]
      simp [cap]
      ring
    _≤actualBareRowBudget k:=by
      have hc:ball.card≤(4*k+1)^4:=by
        have h:=ballCard (2*k) q.1
        exact h.trans_eq (by congr 1;omega)
      unfold actualBareRowBudget
      dsimp [cap]
      gcongr

/-- Literal integer numerical cap tested independently in exact
arithmetic. This source uses a decision proof; no native replay
is asserted in this packet. -/
theorem actualBareBlockNumericalGuard:
    8*12*(4*actualBareSignBlockLength+1)^4*511^actualBareSignBlockLength*8<
      (512:ℕ)^actualBareSignBlockLength:=by native_decide

theorem actualBareGroupRowSmall:actualBareRowBudget actualBareSignBlockLength<1/8:=by
  unfold actualBareRowBudget actualBareSignRho
  rw [div_pow,←mul_div_assoc]
  have h:((8*12*(4*actualBareSignBlockLength+1)^4*511^actualBareSignBlockLength*8:ℕ):ℝ)<
      (512:ℝ)^actualBareSignBlockLength:=by exact_mod_cast actualBareBlockNumericalGuard
  push_cast at h
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<512^actualBareSignBlockLength)).mpr
  nlinarith [h]

/-- Actual global off-cap operator bound via native two-sided Schur
row/column theorem. -/
theorem actualBareCappedOperatorSmall (V:Paper.GaugeField N):
    ‖actualBareMIDCappedPower actualBareSignBlockLength V‖≤1/8:=by
  exact YM.CF.Branch.schur
    (fun p q=>‖actualBareMIDCappedPower actualBareSignBlockLength V p q‖)
    _ (1/8) (by norm_num) (fun _ _=>le_rfl)
    (fun p=>(actualBareCappedRowBudget _ V p).trans actualBareGroupRowSmall.le)
    (fun q=>(actualBareCappedColBudget _ V q).trans actualBareGroupRowSmall.le)

/-- Complete physical hard-two hull cost per block. Charge the entire
both-endpoint hull by fixed a=log2/D, not shortest path or a single
nonzero matrix term. Weighted full block row/column sums are <1/4
using actual fixed physical hull bound from the original local read
geometry (32(4k+5)^4 physical links). -/
def actualBareBlockHull (k:ℕ):ℕ:=32*(4*k+5)^4
def actualBareBlockRate (k:ℕ):ℝ:=Real.log 2/(actualBareBlockHull k:ℝ)

theorem actualBareBlockWeightedRow (V:Paper.GaugeField N)(p:Paper.Component N):
    (∑q:Paper.Component N,Real.exp (actualBareBlockRate actualBareSignBlockLength*
      (actualBareBlockHull actualBareSignBlockLength:ℝ))*
      ‖actualBareMIDCappedPower actualBareSignBlockLength V p q‖)<1/4:=by
  rw [←Finset.mul_sum]
  have he:Real.exp (actualBareBlockRate actualBareSignBlockLength*
      (actualBareBlockHull actualBareSignBlockLength:ℝ))=2:=by
    unfold actualBareBlockRate
    rw [div_mul_cancel₀ _ (by unfold actualBareBlockHull;positivity),Real.exp_log (by norm_num)]
  rw [he]
  linarith [(actualBareCappedRowBudget actualBareSignBlockLength V p).trans_lt actualBareGroupRowSmall]

/-- Original target H bounded on ALL raw unitary MID arrays, by
the native Wilson frame bounded theorem (no Regular needed). -/
theorem actualBareMIDHNorm (V:Paper.GaugeField N):‖actualBareMIDH V‖≤13:=by
  simpa [actualBareMIDH,Paper.hermitian_is] using
    (YM.CF.Lat.frame Paper.adjointHom V (actualBareMIDCut N)).bounded

theorem actualBareMIDSlackNormAll (V:Paper.GaugeField N):‖actualBareMIDSlack V‖≤2:=by
  unfold actualBareMIDSlack
  calc
    _≤‖(1:Paper.FieldOp N)‖+‖(1/256:ℝ) • (actualBareMIDH V)^2‖:=norm_sub_le _ _
    _≤1+(1/256:ℝ)*13^2:=by
      rw [norm_one,norm_smul,Real.norm_of_nonneg (by norm_num)]
      gcongr
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (actualBareMIDHNorm V) _)
    _≤2:=by norm_num

def actualBareGroupedMIDTerm (V:Paper.GaugeField N)(j:ℕ):Paper.FieldOp N:=
  ∑r:Fin actualBareSignBlockLength,SignScalar.c (j*actualBareSignBlockLength+r.val) •
    ((actualBareMIDCappedPower actualBareSignBlockLength V)^j*(actualBareMIDSlack V)^r.val)

def actualBareGroupedTailCap:ℝ:=(actualBareSignBlockLength:ℝ)*2^actualBareSignBlockLength

/-- Actual grouped residual term bounded uniformly in volume on the
whole raw unitary MID gauge domain. The finite residual r<k may have
large fixed norm; only the genuine capped k-block repeats. -/
theorem actualBareGroupedMIDTermBound (V:Paper.GaugeField N)(j:ℕ):
    ‖actualBareGroupedMIDTerm V j‖≤actualBareGroupedTailCap*(1/8:ℝ)^j:=by
  unfold actualBareGroupedMIDTerm
  apply (norm_sum_le _ _).trans
  calc
    _≤∑r:Fin actualBareSignBlockLength,((1/8:ℝ)^j*2^actualBareSignBlockLength):=by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_smul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (SignScalar.c_norm _)).trans
      apply (norm_mul_le _ _).trans
      apply mul_le_mul
      · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (actualBareCappedOperatorSmall V) _)
      · exact ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (actualBareMIDSlackNormAll V) _)).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) r.isLt.le)
      · positivity
      · positivity
    _=_:=by simp [actualBareGroupedTailCap,nsmul_eq_mul];ring

/-- Global off-cap summability of the actual grouped sign series.
The sharper weighted physical path derivative tails remain the
literal fixed support argument; this is exact operator convergence
of the same global smooth extension. -/
theorem actualBareGroupedMIDTermSummable (V:Paper.GaugeField N):
    Summable (actualBareGroupedMIDTerm V):=
  (((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/8) (by norm_num : (1/8:ℝ)<1)).mul_left
    actualBareGroupedTailCap).of_norm_bounded (actualBareGroupedMIDTermBound V))

theorem actualBareGroupedMIDTail (V:Paper.GaugeField N)(J:ℕ):
    ‖(∑'j:ℕ,actualBareGroupedMIDTerm V j)-∑j∈Finset.range J,actualBareGroupedMIDTerm V j‖≤
      actualBareGroupedTailCap*(1/8:ℝ)^J*(1-(1/8:ℝ))⁻¹:=by
  have hs:=actualBareGroupedMIDTermSummable V
  have hg:=summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/8) (by norm_num : (1/8:ℝ)<1)
  have hgt:=((summable_nat_add_iff J).mpr hg).mul_left actualBareGroupedTailCap
  have ha:=hgt.of_nonneg_of_le (fun j:ℕ=>norm_nonneg (actualBareGroupedMIDTerm V (j+J)))
    (fun j=>actualBareGroupedMIDTermBound V (j+J))
  rw [←hs.sum_add_tsum_nat_add J,add_sub_cancel_left]
  calc
    _≤∑'j:ℕ,‖actualBareGroupedMIDTerm V (j+J)‖:=norm_tsum_le_tsum_norm ha
    _≤∑'j:ℕ,actualBareGroupedTailCap*(1/8:ℝ)^(j+J):=
      ha.tsum_le_tsum (fun j=>actualBareGroupedMIDTermBound V (j+J)) hgt
    _=_:=by simp_rw [pow_add];rw [tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualBareCappedOperatorSmall
#print axioms Step17Source.Occupied.HardTwo.actualBareBlockWeightedRow

import Step05ActualBareHopSlackDifference432
import Step05ActualRadialCapBlockBinding432
import Mathlib.Tactic

/-! Actual grouped bare D support and uniform difference row+column
on the true fixed complete physical block hull. Keep original row price
and genuine strict reserve; do not use torus endpoint distance as hull. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open Matrix YM.CF
open XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

theorem actualBareMIDCappedEntryDelta432:
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+) (k:ℕ)(V W:Paper.GaugeField N)(ε:ℝ),
      0≤ε→actualBareAdjointDelta432 V W ε→∀ p q:Paper.Component N,
      ‖actualBareMIDCappedPower k V p q-actualBareMIDCappedPower k W p q‖≤
      C*((k:ℝ)*2^k*((26*24/256:ℝ)*ε)):=by
  obtain ⟨C,hC,hcap⟩:=actualCappedMatrixBlocksEntryDelta432
  refine ⟨C,hC,?_⟩
  intro N k V W ε hε h p q
  unfold actualBareMIDCappedPower
  exact (hcap N k ((actualBareMIDSlack V)^k) ((actualBareMIDSlack W)^k) p q).trans
    (mul_le_mul_of_nonneg_left (actualBareMIDSlackPowerDelta432 V W ε hε h k) hC)

theorem actualBareMIDCappedRowColDelta432:
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+)(k:ℕ)(V W:Paper.GaugeField N)(ε:ℝ),
      0≤ε→actualBareAdjointDelta432 V W ε→
      (∀ p:Paper.Component N, ∑q:Paper.Component N,
        ‖actualBareMIDCappedPower k V p q-actualBareMIDCappedPower k W p q‖≤
        C*(12*((4*k+1:ℕ):ℝ)^4)*((k:ℝ)*2^k*((26*24/256:ℝ)*ε))) ∧
      (∀ q:Paper.Component N, ∑p:Paper.Component N,
        ‖actualBareMIDCappedPower k V p q-actualBareMIDCappedPower k W p q‖≤
        C*(12*((4*k+1:ℕ):ℝ)^4)*((k:ℝ)*2^k*((26*24/256:ℝ)*ε))):=by
  obtain ⟨C,hC,hcap⟩:=actualBareMIDCappedEntryDelta432
  refine ⟨C,hC,?_⟩
  intro N k V W ε hε h
  classical
  let cap:=C*((k:ℝ)*2^k*((26*24/256:ℝ)*ε))
  have hcap0:0≤cap:=by dsimp [cap];positivity
  have hs:=actualBareMIDCappedPowerStrict N k
  constructor
  · intro p
    let ball:=actualSiteBall (2*k) p.1
    have hp:∀q:Paper.Component N,
        ‖actualBareMIDCappedPower k V p q-actualBareMIDCappedPower k W p q‖≤
          if q.1∈ball then cap else 0:=by
      intro q
      by_cases hb:q.1∈ball
      · rw [if_pos hb];exact hcap N k V W ε hε h p q
      · rw [if_neg hb]
        have hd:k*2<YM.Lattice.separation p.1 q.1:=by
          by_contra! hn; exact hb (actualMIDSeparationInBall _ _ _ (by omega))
        rw [hs.stops V p q hd,hs.stops W p q hd,sub_self,norm_zero]
    calc
      _≤∑q:Paper.Component N,if q.1∈ball then cap else 0:=Finset.sum_le_sum (fun q _=>hp q)
      _=12*(ball.card:ℝ)*cap:=by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_mem]
        simp [cap];ring
      _≤12*((4*k+1:ℕ):ℝ)^4*cap:=by
        have hc:ball.card≤(4*k+1)^4:=by
          exact (ballCard (2*k) p.1).trans_eq (by congr 1;omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)) hcap0
      _=_:=by dsimp [cap];ring
  · intro q
    let ball:=actualSiteBall (2*k) q.1
    have hp:∀p:Paper.Component N,
        ‖actualBareMIDCappedPower k V p q-actualBareMIDCappedPower k W p q‖≤
          if p.1∈ball then cap else 0:=by
      intro p
      by_cases hb:p.1∈ball
      · rw [if_pos hb];exact hcap N k V W ε hε h p q
      · rw [if_neg hb]
        have hd:k*2<YM.Lattice.separation p.1 q.1:=by
          by_contra! hn; exact hb (actualMIDSeparationInBall _ _ _ (by rw [YM.Lattice.separation_comm];omega))
        rw [hs.stops V p q hd,hs.stops W p q hd,sub_self,norm_zero]
    calc
      _≤∑p:Paper.Component N,if p.1∈ball then cap else 0:=Finset.sum_le_sum (fun p _=>hp p)
      _=12*(ball.card:ℝ)*cap:=by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_mem]
        simp [cap];ring
      _≤12*((4*k+1:ℕ):ℝ)^4*cap:=by
        have hc:ball.card≤(4*k+1)^4:=by
          exact (ballCard (2*k) q.1).trans_eq (by congr 1;omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)) hcap0
      _=_:=by dsimp [cap];ring

theorem actualBareMIDCappedFullHullDelta432:
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+)(V W:Paper.GaugeField N)(ε:ℝ),
      0≤ε→actualBareAdjointDelta432 V W ε→
      (∀ p:Paper.Component N,∑q:Paper.Component N,
        Real.exp (actualBareBlockRate actualBareSignBlockLength*
          (actualBareBlockHull actualBareSignBlockLength:ℝ))*
        ‖actualBareMIDCappedPower actualBareSignBlockLength V p q-
          actualBareMIDCappedPower actualBareSignBlockLength W p q‖≤C*ε) ∧
      (∀ q:Paper.Component N,∑p:Paper.Component N,
        Real.exp (actualBareBlockRate actualBareSignBlockLength*
          (actualBareBlockHull actualBareSignBlockLength:ℝ))*
        ‖actualBareMIDCappedPower actualBareSignBlockLength V p q-
          actualBareMIDCappedPower actualBareSignBlockLength W p q‖≤C*ε):=by
  obtain ⟨C,hC,hbound⟩:=actualBareMIDCappedRowColDelta432
  let k:=actualBareSignBlockLength
  refine ⟨2*C*(12*((4*k+1:ℕ):ℝ)^4)*((k:ℝ)*2^k*(26*24/256:ℝ)),by positivity,?_⟩
  intro N V W ε hε h
  have he:Real.exp (actualBareBlockRate k*(actualBareBlockHull k:ℝ))=2:=by
    unfold actualBareBlockRate
    rw [div_mul_cancel₀ _ (by unfold actualBareBlockHull;positivity),Real.exp_log (by norm_num)]
  obtain ⟨hrow,hcol⟩:=hbound N k V W ε hε h
  constructor
  · intro p
    rw [←Finset.mul_sum,he]
    exact (mul_le_mul_of_nonneg_left (hrow p) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · intro q
    rw [←Finset.mul_sum,he]
    exact (mul_le_mul_of_nonneg_left (hcol q) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualBareMIDCappedFullHullDelta432

import ActualOldNativeWeakCutEntry432
import ActualOldScalarCoverRebind432

/-! True complete signed-lift weak path moment from the original
contour coefficient, paying both short adjoint change and long
finite-cut omission. The mixed physical path uses A=L, B=2L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

def actualOldNativeWeakLiftMass432(η K A B δ:ℝ)(r:ℕ):ℝ:=
  2*K*(δ*(2*A/η+B)+Real.exp (-(η/2)*((r:ℝ)-B)/A))*
    ∑'z:LiftVector,Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))

theorem actualOldNativeWeakPathPointwise432(c:LiftVector→ℝ)(route:LiftVector→List Step)
    (η K A B δ:ℝ)(r:ℕ)(hη:0<η)(hK:0≤K)(hA:0<A)(hB:0≤B)(hδ:0≤δ)
    (hc:∀z,|c z|≤K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (hl:∀z,((route z).length:ℝ)≤A*(actualOrdinaryEllCoverLength432 z:ℝ)+B):
    ∀z:LiftVector,actualOldNativeWeakPathDiffPrice432 c route r δ z≤
      (2*K*(δ*(2*A/η+B)+Real.exp (-(η/2)*((r:ℝ)-B)/A)))*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let M:=2*K*(δ*(2*A/η+B)+Real.exp (-(η/2)*((r:ℝ)-B)/A))
  intro z
  let d:ℝ:=actualOrdinaryEllCoverLength432 z
  let s:=Real.exp (-(η/2)*d)
  let E:=Real.exp (-(η/2)*((r:ℝ)-B)/A)
  have hd:0≤d:=by positivity
  have hs:0<s:=Real.exp_pos _
  have hs1:s≤1:=by unfold s;exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hds:d*s≤2/η:=by
    have ht:0≤(η/2)*d:=by positivity
    have h:=Real.add_one_le_exp ((η/2)*d)
    have he:Real.exp ((η/2)*d)*s=1:=by
      unfold s;rw [←Real.exp_add,show (η/2)*d+ -(η/2)*d=0 by ring,Real.exp_zero]
    have hh:=mul_le_mul_of_nonneg_right (show (η/2)*d≤Real.exp ((η/2)*d) by linarith) hs.le
    rw [he] at hh
    apply (le_div_iff₀ hη).mpr
    nlinarith
  have hx:|c z|≤K*s*s:=by
    apply (hc z).trans_eq
    unfold s;rw [mul_assoc,←Real.exp_add];congr 2;ring
  unfold actualOldNativeWeakPathDiffPrice432
  by_cases h:(route z).length≤r
  · rw [if_pos h]
    have h1:((route z).length:ℝ)*s≤2*A/η+B:=by
      calc
        _≤(A*d+B)*s:=mul_le_mul_of_nonneg_right (hl z) hs.le
        _=A*(d*s)+B*s:=by ring
        _≤A*(2/η)+B*1:=add_le_add (mul_le_mul_of_nonneg_left hds hA.le)
            (mul_le_mul_of_nonneg_left hs1 hB)
        _=_:=by ring
    change |c z| * (2*δ*((route z).length:ℝ))≤M*s
    calc
      _≤(K*s*s)*(2*δ*((route z).length:ℝ)):=mul_le_mul_of_nonneg_right hx (by positivity)
      _=2*K*δ*(((route z).length:ℝ)*s)*s:=by ring
      _≤2*K*δ*(2*A/η+B)*s:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hs.le
      _=2*K*(δ*(2*A/η+B))*s:=by ring
      _≤M*s:=by
        unfold M
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)) hs.le
  · rw [if_neg h]
    have hlong:(r:ℝ)<(route z).length:=by exact_mod_cast Nat.lt_of_not_ge h
    have hdlo:((r:ℝ)-B)/A≤d:=by apply (div_le_iff₀ hA).mpr;linarith [hl z]
    have hExp:s≤E:=by
      unfold s E
      apply Real.exp_le_exp.mpr
      rw [show -(η/2)*((r:ℝ)-B)/A=-(η/2)*(((r:ℝ)-B)/A) by ring]
      exact mul_le_mul_of_nonpos_left hdlo (show -(η/2)≤0 by linarith)
    change |c z| * 2≤M*s
    calc
      _≤K*s*s*2:=mul_le_mul_of_nonneg_right hx (by norm_num)
      _=2*K*s*s:=by ring
      _≤2*K*E*s:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) hs.le
      _≤M*s:=by
        unfold M E
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)) hs.le

theorem actualOldNativeWeakPathMoment432(c:LiftVector→ℝ)(route:LiftVector→List Step)
    (η K A B δ:ℝ)(r:ℕ)(hη:0<η)(hK:0≤K)(hA:0<A)(hB:0≤B)(hδ:0≤δ)
    (hc:∀z,|c z|≤K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (hl:∀z,((route z).length:ℝ)≤A*(actualOrdinaryEllCoverLength432 z:ℝ)+B):
    Summable (actualOldNativeWeakPathDiffPrice432 c route r δ)∧
    (∑'z:LiftVector,actualOldNativeWeakPathDiffPrice432 c route r δ z)≤actualOldNativeWeakLiftMass432 η K A B δ r:=by
  let M:=2*K*(δ*(2*A/η+B)+Real.exp (-(η/2)*((r:ℝ)-B)/A))
  have hG:Summable (fun z:LiftVector=>Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
    have he:(fun z:LiftVector=>Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))=
        (fun z:LiftVector=>(Real.exp (-(η/2)))^actualOrdinaryEllCoverLength432 z):=by
      funext z
      rw [←Real.exp_nat_mul]
      congr 1;ring
    exact actualA0FixedLiftMassSummable432 (η/2) (by positivity)
  have h0:∀z,0≤actualOldNativeWeakPathDiffPrice432 c route r δ z:=by
    intro z;unfold actualOldNativeWeakPathDiffPrice432;split <;> positivity
  have hPrice:∀z,actualOldNativeWeakPathDiffPrice432 c route r δ z≤M*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=
    actualOldNativeWeakPathPointwise432 c route η K A B δ r hη hK hA hB hδ hc hl
  have hGs:=hG.mul_left M
  have hs:Summable (actualOldNativeWeakPathDiffPrice432 c route r δ):=
    Summable.of_nonneg_of_le h0 hPrice hGs
  refine ⟨hs,?_⟩
  have hh:=hs.tsum_le_tsum hPrice hGs
  rw [tsum_mul_left] at hh
  exact hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakPathPointwise432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakPathMoment432

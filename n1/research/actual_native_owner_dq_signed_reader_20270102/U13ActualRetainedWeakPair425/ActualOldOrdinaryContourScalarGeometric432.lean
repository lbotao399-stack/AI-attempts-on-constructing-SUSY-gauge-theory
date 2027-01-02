import ActualOldOrdinaryEndShellMoment432
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Exact geometric sum on the actual four-integer Fourier
lift space. Negative integers retain their separate signed
labels (negative successors begin at -1, not duplicate 0).
Source-only real/ENNReal conversion and Tonelli. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section

def actualOldLiftNormOne432(z:LiftVector):ℕ:=∑i:Fin 4,(z i).natAbs

def actualOldLiftFourCoordinates432:LiftVector≃(ℤ×ℤ×ℤ×ℤ) where
  toFun z:=(z 0,z 1,z 2,z 3)
  invFun p:=![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv z:=by funext i;fin_cases i<;>rfl
  right_inv p:=by rcases p with ⟨a,b,c,d⟩;rfl

/-! Real summation of the same signed integer geometric roster.
Use the already checked actual four-axis summability rather than
an ENNReal conversion dependent on old library names. -/
theorem actualOldIntAbsGeometricRealSum432(q:ℝ)(hq:0≤q)(h1:q<1):
    (∑'z:ℤ,q^z.natAbs)=(1+q)/(1-q):=by
  have h:=summable_geometric_of_lt_one hq h1
  rw [←Equiv.intEquivNatSumNat.symm.tsum_eq]
  change (∑'x:ℕ⊕ℕ,q^((Sum.elim Int.ofNat Int.negSucc x).natAbs))=_
  let f:ℕ⊕ℕ→ℝ:=fun x=>q^((Sum.elim Int.ofNat Int.negSucc x).natAbs)
  have hL:Summable (f ∘ Sum.inl):=by simpa [f,Function.comp_def] using h
  have hR:Summable (f ∘ Sum.inr):=by simpa [f,Function.comp_def,pow_succ] using h.mul_right q
  change (∑'n,f n)=_
  rw [Summable.tsum_sum hL hR]
  change (∑'i:ℕ,q^i)+(∑'i:ℕ,q^(i+1))=_
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq h1]
  ring
theorem actualOldLiftRealGeometricSummable432(q:ℝ)(hq:0≤q)(h1:q<1):
    Summable (fun z:LiftVector=>q^actualOldLiftNormOne432 z):=
  actualOrdinaryEllCoverGeomSummable432 q hq h1
theorem actualOldLiftRealGeometricSum432(q:ℝ)(hq:0≤q)(h1:q<1):
    (∑'z:LiftVector,q^actualOldLiftNormOne432 z)=((1+q)/(1-q))^4:=by
  let f:ℤ→ℝ:=fun n=>q^n.natAbs
  have hf:Summable f:=actualSummableSignedGeom432 q hq h1
  have h0:0≤f:=fun n=>pow_nonneg hq _
  let g:ℤ×ℤ→ℝ:=fun p=>f p.1*f p.2
  let k:ℤ×ℤ×ℤ→ℝ:=fun p=>f p.1*g p.2
  let p4:ℤ×ℤ×ℤ×ℤ→ℝ:=fun p=>f p.1*k p.2
  have hg:Summable g:=actualSummableNonnegativeProduct432 f f hf hf h0 h0
  have hg0:0≤g:=fun p=>mul_nonneg (h0 _) (h0 _)
  have hk:Summable k:=actualSummableNonnegativeProduct432 f g hf hg h0 hg0
  have hk0:0≤k:=fun p=>mul_nonneg (h0 _) (hg0 _)
  have hp:Summable p4:=actualSummableNonnegativeProduct432 f k hf hk h0 hk0
  have hs:∑'p:ℤ×ℤ×ℤ×ℤ,p4 p=(∑'n,f n)^4:=by
    have hgs:∑'p:ℤ×ℤ,g p=(∑'n,f n)^2:=by
      rw [hg.tsum_prod' (fun a=>hf.mul_left (f a))]
      change (∑'a:ℤ,∑'b:ℤ,f a*f b)=_
      simp_rw [tsum_mul_left,tsum_mul_right,pow_two]
    have hks:∑'p:ℤ×ℤ×ℤ,k p=(∑'n,f n)^3:=by
      rw [hk.tsum_prod' (fun a=>hg.mul_left (f a))]
      change (∑'a:ℤ,∑'b:ℤ×ℤ,f a*g b)=_
      simp_rw [tsum_mul_left,tsum_mul_right,hgs]
      ring
    rw [hp.tsum_prod' (fun a=>hk.mul_left (f a))]
    change (∑'a:ℤ,∑'b:ℤ×ℤ×ℤ,f a*k b)=_
    simp_rw [tsum_mul_left,tsum_mul_right,hks]
    ring
  rw [←actualOldLiftFourCoordinates432.symm.tsum_eq]
  have he:∀p:ℤ×ℤ×ℤ×ℤ,q^actualOldLiftNormOne432 (actualOldLiftFourCoordinates432.symm p)=p4 p:=by
    intro p
    simp [actualOldLiftNormOne432,actualOldLiftFourCoordinates432,Fin.sum_univ_four,pow_add,p4,k,g,f,mul_assoc]
  simp_rw [he]
  rw [hs,actualOldIntAbsGeometricRealSum432 q hq h1]
theorem actualOldLiftExpGeometricSummable432(δ:ℝ)(hδ:0<δ):
    Summable (fun z:LiftVector=>Real.exp (-δ*(actualOldLiftNormOne432 z:ℝ))):=by
  have h:=actualOldLiftRealGeometricSummable432 (Real.exp (-δ)) (Real.exp_nonneg _) (by
    rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hδ))
  simpa only [←Real.exp_nat_mul,←neg_mul,mul_comm] using h

theorem actualOldLiftExpGeometricSum432(δ:ℝ)(hδ:0<δ):
    (∑'z:LiftVector,Real.exp (-δ*(actualOldLiftNormOne432 z:ℝ)))=
      ((1+Real.exp (-δ))/(1-Real.exp (-δ)))^4:=by
  have h:=actualOldLiftRealGeometricSum432 (Real.exp (-δ)) (Real.exp_nonneg _) (by
    rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hδ))
  simpa only [←Real.exp_nat_mul,←neg_mul,mul_comm] using h

end
end Step17Source.Occupied.Marked

/-! Explicit real exponential Fourier moment supplier for
actual free corrector and free ends. Only scalar strip
amplitude and positive gap are inputs, not a separate
Summable/path budget assumption. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

def actualOldLiftWeightedExponential432(C σ w b:ℝ)(z:LiftVector):ℝ:=
  C*Real.exp (-σ*(actualOldLiftNormOne432 z:ℝ))*
    Real.exp (w*((actualOldLiftNormOne432 z:ℝ)+b))

theorem actualOldLiftWeightedExponentialEq432(C σ w b:ℝ)(z:LiftVector):
    actualOldLiftWeightedExponential432 C σ w b z=
      (C*Real.exp (w*b))*Real.exp (-(σ-w)*(actualOldLiftNormOne432 z:ℝ)):=by
  unfold actualOldLiftWeightedExponential432
  rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
  congr 1
  ring

theorem actualOldLiftWeightedExponentialSummable432(C σ w b:ℝ)(hσ:0<σ-w):
    Summable (actualOldLiftWeightedExponential432 C σ w b):=by
  change Summable (fun z:LiftVector=>actualOldLiftWeightedExponential432 C σ w b z)
  simp_rw [actualOldLiftWeightedExponentialEq432]
  exact (actualOldLiftExpGeometricSummable432 (σ-w) hσ).mul_left _

theorem actualOldLiftWeightedExponentialSum432(C σ w b:ℝ)(hσ:0<σ-w):
    (∑'z:LiftVector,actualOldLiftWeightedExponential432 C σ w b z)=
      C*Real.exp (w*b)*
        ((1+Real.exp (-(σ-w)))/(1-Real.exp (-(σ-w))))^4:=by
  simp_rw [actualOldLiftWeightedExponentialEq432]
  rw [tsum_mul_left,actualOldLiftExpGeometricSum432 (σ-w) hσ]

theorem actualOldOneMinusExpNegLower432(t:ℝ)(ht:0≤t):
    t/Real.exp t≤1-Real.exp (-t):=by
  rw [Real.exp_neg]
  have h:=Real.add_one_le_exp t
  have hp:=Real.exp_pos t
  apply (div_le_iff₀ hp).2
  rw [sub_mul,one_mul,inv_mul_cancel₀ hp.ne']
  linarith

theorem actualOldScaledExpRatioBound432(c L:ℝ)(hc:0<c)(hL:1≤L):
    (1+Real.exp (-(c/L^2)))/(1-Real.exp (-(c/L^2)))≤
      (2*Real.exp c/c)*L^2:=by
  have hL0:0<L:=by linarith
  let t:=c/L^2
  have ht:0<t:=by positivity
  have htC:t≤c:=by
    apply (div_le_iff₀ (sq_pos_of_pos hL0)).2
    exact le_mul_of_one_le_right hc.le (by nlinarith)
  have hlow:=actualOldOneMinusExpNegLower432 t ht.le
  have hden:0<1-Real.exp (-t):=by
    have hh:Real.exp (-t)<1:=by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
    linarith
  have hsmall:Real.exp (-t)≤1:=by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (neg_nonpos.mpr ht.le)
  have ht':Real.exp t≤Real.exp c:=Real.exp_le_exp.mpr htC
  have hdiv: t/Real.exp c≤1-Real.exp (-t):=
    (div_le_div_of_nonneg_left ht.le (Real.exp_pos _) ht').trans hlow
  calc
    _≤2/(1-Real.exp (-t)):=div_le_div_of_nonneg_right (by linarith) hden.le
    _≤2/(t/Real.exp c):=div_le_div_of_nonneg_left (by norm_num) (by positivity) hdiv
    _=_:=by dsimp [t];field_simp [hc.ne',hL0.ne',Real.exp_ne_zero] <;> ring

theorem actualOldScaledExpLiftSumBound432(c L:ℝ)(hc:0<c)(hL:1≤L):
    (∑'z:LiftVector,Real.exp (-(c/L^2)*(actualOldLiftNormOne432 z:ℝ)))≤
      (2*Real.exp c/c)^4*L^8:=by
  have hδ:0<c/L^2:=by positivity
  rw [actualOldLiftExpGeometricSum432 _ hδ]
  have h:=actualOldScaledExpRatioBound432 c L hc hL
  have h0:0≤(1+Real.exp (-(c/L^2)))/(1-Real.exp (-(c/L^2))):=by
    have hh:Real.exp (-(c/L^2))<1:=by
      rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hδ)
    positivity
  exact (pow_le_pow_left₀ h0 h 4).trans_eq (by ring)

end
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
theorem actualOldOrdinaryContourLiftNormEq432(d:LiftVector):
  actualOldLiftNormOne432 d=actualOrdinaryEllCoverLength432 d:=rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLiftRealGeometricSum432
#print axioms Step17Source.Occupied.Marked.actualOldLiftRealGeometricSummable432
#print axioms Step17Source.Occupied.Marked.actualOldLiftExpGeometricSummable432
#print axioms Step17Source.Occupied.Marked.actualOldLiftExpGeometricSum432
#print axioms Step17Source.Occupied.Marked.actualOldScaledExpLiftSumBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryContourLiftNormEq432

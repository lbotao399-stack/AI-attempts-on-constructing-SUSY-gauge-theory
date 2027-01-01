import OriginalActualNativeSelectorCut851
import OriginalActualPhysicalRowPriceBinding851

/-! Actual old ordinary original relaxed selector dependency
roster. The relevant face test list is NOT the numerical
ell/M path support and NOT the final output-only flag halo.
Each true positive or negative selector test is retained,
up to the exact chord<=2 automatic-far exclusion. This is
the literal old single-grid physical Input.eval mask. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSelectorCut851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
noncomputable section

variable {P:Type}[Fintype P][DecidableEq P]

def actualOldRelevantSelectorFaces432 (t rsel:ℝ)(d:P→P→ℝ)(p:P):Finset P:=
  Finset.univ.filter (fun q=>t*Real.exp(d p q/rsel)<2)

/-- Exact old original predicate restricted ONLY by a uniform
physical compact chord bound. Does not discard a test based
on its observed branch/result. -/
theorem actualOldRetainedRelevant_iff432
    (t rsel:ℝ)(d:P→P→ℝ)(v:P→ℝ)(hv:∀q,v q≤2)(p:P):
    retained t rsel d v p=true↔
      ∀q∈actualOldRelevantSelectorFaces432 t rsel d p,
        v q≤t*Real.exp(d p q/rsel):=by
  rw [retained_iff]
  constructor
  · intro h q _
    exact h q
  · intro h q
    by_cases hq:q∈actualOldRelevantSelectorFaces432 t rsel d p
    · exact h q hq
    · have h2:2≤t*Real.exp(d p q/rsel):=by
        simpa [actualOldRelevantSelectorFaces432,not_lt] using hq
      exact (hv q).trans h2

theorem actualOldRelevantSelectorFar432
    (t rsel:ℝ)(ht:0<t)(hr:0<rsel)(d:P→P→ℝ)(p q:P)
    (hfar:rsel*Real.log (2/t)≤d p q):
    q∉actualOldRelevantSelectorFaces432 t rsel d p:=by
  have hlog:Real.log (2/t)≤d p q/rsel:=
    (le_div_iff₀ hr).2 (by simpa [mul_comm] using hfar)
  have hExp:2/t≤Real.exp (d p q/rsel):=by
    rw [←Real.exp_log (by positivity:0<(2/t))]
    exact Real.exp_le_exp.mpr hlog
  have htwo:2≤t*Real.exp(d p q/rsel):=by
    simpa [mul_comm] using (div_le_iff₀ ht).mp hExp
  simp [actualOldRelevantSelectorFaces432,not_lt_of_ge htwo]

variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable (R:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))

def actualOldFineSelectorReadLinks432(p:F):Finset (Link n):=
  (actualOldRelevantSelectorFaces432 R.t R.rsel R.df p).biUnion (fun q=>
    {(R.fx q,R.fμ q),(advance (R.fx q) (R.fμ q),R.fν q),
     (advance (R.fx q) (R.fν q),R.fμ q),(R.fx q,R.fν q)})

def actualOldCoarseSelectorReadLinks432(p:C):Finset (Link m):=
  (actualOldRelevantSelectorFaces432 R.tc R.rsel R.dc p).biUnion (fun q=>
    {(R.cx q,R.cμ q),(advance (R.cx q) (R.cμ q),R.cν q),
     (advance (R.cx q) (R.cν q),R.cμ q),(R.cx q,R.cν q)})

/-- Exact current original fine row mask on the TRUE physical
chord of every potentially relevant face, including a face
outside numerical path support. -/
theorem actualOldFineSelectorMaskRead432 (p:F):
    R.eval.mask p=true↔∀q∈actualOldRelevantSelectorFaces432 R.t R.rsel R.df p,
      chord (R.fineGroup q)≤R.t*Real.exp(R.df p q/R.rsel):=
  actualOldRetainedRelevant_iff432 _ _ _ _ (fun q=>actualCompactChordBound _) p

theorem actualOldCoarseSelectorMaskRead432 (p:C):
    R.eval.maskc p=true↔∀q∈actualOldRelevantSelectorFaces432 R.tc R.rsel R.dc p,
      chord (R.coarseGroup q)≤R.tc*Real.exp(R.dc p q/R.rsel):=
  actualOldRetainedRelevant_iff432 _ _ _ _ (fun q=>actualCompactChordBound _) p

/-- Changing unqueried raw fine arguments changes no actual
relaxed fine selector result. This is a local completion
check, not a different history or gauge fit. -/
theorem actualOldFineSelectorMask_local432(p:F)(U':Config n)
    (hU:∀e∈actualOldFineSelectorReadLinks432 R p,U' e=R.U e):
    ({R with U:=U'}:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K)).eval.mask p=
      R.eval.mask p:=by
  let R':Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K):={R with U:=U'}
  have hg:∀q∈actualOldRelevantSelectorFaces432 R.t R.rsel R.df p,
      R'.fineGroup q=R.fineGroup q:=by
    intro q hq
    have hr:∀e∈{(R.fx q,R.fμ q),(advance (R.fx q) (R.fμ q),R.fν q),
        (advance (R.fx q) (R.fν q),R.fμ q),(R.fx q,R.fν q)},
        U' e=R.U e:=by
      intro e he
      exact hU e (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)
    unfold Input.fineGroup plaquetteGroup
    change U' (R.fx q,R.fμ q)*U' (advance (R.fx q) (R.fμ q),R.fν q)*
      (U' (advance (R.fx q) (R.fν q),R.fμ q))⁻¹*(U' (R.fx q,R.fν q))⁻¹=_
    rw [hr _ (by simp),hr _ (by simp),hr _ (by simp),hr _ (by simp)]
  have he:R'.eval.mask p=true↔R.eval.mask p=true:=by
    rw [actualOldFineSelectorMaskRead432,actualOldFineSelectorMaskRead432]
    constructor <;> intro h q hq <;> specialize h q hq <;>
      simpa [R',hg q hq] using h
  exact Bool.eq_iff_iff_true.mpr he

theorem actualOldCoarseSelectorMask_local432(p:C)(V':Config m)
    (hV:∀e∈actualOldCoarseSelectorReadLinks432 R p,V' e=R.V e):
    ({R with V:=V'}:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K)).eval.maskc p=
      R.eval.maskc p:=by
  let R':Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K):={R with V:=V'}
  have hg:∀q∈actualOldRelevantSelectorFaces432 R.tc R.rsel R.dc p,
      R'.coarseGroup q=R.coarseGroup q:=by
    intro q hq
    have hr:∀e∈{(R.cx q,R.cμ q),(advance (R.cx q) (R.cμ q),R.cν q),
        (advance (R.cx q) (R.cν q),R.cμ q),(R.cx q,R.cν q)},
        V' e=R.V e:=by
      intro e he
      exact hV e (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)
    unfold Input.coarseGroup plaquetteGroup
    change V' (R.cx q,R.cμ q)*V' (advance (R.cx q) (R.cμ q),R.cν q)*
      (V' (advance (R.cx q) (R.cν q),R.cμ q))⁻¹*(V' (R.cx q,R.cν q))⁻¹=_
    rw [hr _ (by simp),hr _ (by simp),hr _ (by simp),hr _ (by simp)]
  have he:R'.eval.maskc p=true↔R.eval.maskc p=true:=by
    rw [actualOldCoarseSelectorMaskRead432,actualOldCoarseSelectorMaskRead432]
    constructor <;> intro h q hq <;> specialize h q hq <;>
      simpa [R',hg q hq] using h
  exact Bool.eq_iff_iff_true.mpr he

/-- Literal physical direct coarse carry clamp is constant on
the protected branch including the identity chord r=0.
No derivative of sqrt or Boolean gate. -/
theorem actualOldProtectedClamp_eq432 (q:C)(h:chord (R.coarseGroup q)≤R.tc):
    clamp R.tc (chord (R.coarseGroup q))=1:=by
  have h0:0≤chord (R.coarseGroup q):=Real.sqrt_nonneg _
  unfold clamp
  by_cases hz:chord (R.coarseGroup q)=0
  · simp [hz]
  · rw [if_neg hz,min_eq_left]
    exact (le_div_iff₀ (lt_of_le_of_ne h0 (Ne.symm hz))).2 (by simpa using h)

end
end Step17Source.Occupied.Marked

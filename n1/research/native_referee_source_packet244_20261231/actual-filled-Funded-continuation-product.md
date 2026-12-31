# Exact Funded continuation splice for concrete physical rooted source

Companion B1-ActualConcreteFilledOddSixteenWord-SourceAccount-Funded-dec31. Native #1766 original Funded (FilledTree18fa5af…). This is existing Funded constructors only, not a new abstract estimate. It permits composing sibling subtrees in actual positive route tree and inserting a remaining fixed-hit continuation into every leaf, without assuming D.bound or g,q estimates. Source candidate no replay.

```lean
import XuGap.FilledTree
noncomputable section
namespace XuGap.Filled

variable {Λ:Type} {D:Sheet Λ} {r:ℝ} {E:D.root→Set D.index}

theorem Funded.zeroReceipt (k:ℕ) {c:ℝ}(hc:0≤c):Funded D r E k c 0:=by
  simpa using (Funded.split (D:=D) (r:=r) (E:=E) (k:=k)
    (∅:Finset Unit) (fun _=>0) (fun _=>0)
    (by simpa using hc) (fun i hi=>False.elim (by simpa using hi)))

theorem Funded.inflateReceipt {k:ℕ}{c C x:ℝ}
    (h:Funded D r E k c x)(hc:c≤C):Funded D r E k C x:=by
  simpa using (Funded.split (D:=D)(r:=r)(E:=E)(k:=k)
    ({()}:Finset Unit) (fun _=>c) (fun _=>x)
    (by simpa using hc) (fun _ _=>h))

/-- Exact positive rescaling of the existing witness. -/
theorem Funded.scaleReceipt {k:ℕ}{c x t:ℝ}
    (h:Funded D r E k c x)(ht:0≤t):Funded D r E k (t*c) (t*x):=by
  induction h with
  | leaf hx=>exact Funded.leaf (mul_le_mul_of_nonneg_left hx ht)
  | shrink _ hy ih=>exact Funded.shrink ih (mul_le_mul_of_nonneg_left hy ht)
  | @split J k s a b c cap sub ih=>
    have hc:∑i∈s,t*a i≤t*c:=by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left cap ht
    rw [Finset.mul_sum]
    exact Funded.split s (fun i=>t*a i) (fun i=>t*b i) hc ih
  | @hit k c hc z u s a hs ha f g left right ih₁ ih₂=>
    rw [mul_add,Finset.mul_sum,Finset.mul_sum]
    simp_rw [mul_left_comm t]
    exact Funded.hit (mul_nonneg ht hc) z u s a hs ha
      (fun i=>t*f i) (fun i=>t*g i) ih₁ ih₂

/-- No marked hits: the old allowance bounds the actual leaf value,
independent of any global Sheet.bound. -/
theorem Funded.zeroDegreePrice {k:ℕ}{c x:ℝ}
    (h:Funded D r E k c x)(hk:k=0):x≤c:=by
  induction h with
  | leaf hx=>exact hx
  | shrink _ hy ih=>exact hy.trans (ih hk)
  | @split J k s a b c cap sub ih=>
    exact (Finset.sum_le_sum (fun i hi=>ih i hi hk)).trans cap
  | @hit k c hc z u s a hs ha f g left right ih₁ ih₂=>omega

/-- Every positive-degree Funded witness has a nonnegative allowance,
even though the numerical value may be shrunk below zero. -/
theorem Funded.capNonneg_of_posDegree {k:ℕ}{c x:ℝ}
    (h:Funded D r E k c x)(hk:0<k):0≤c:=by
  induction h with
  | leaf hx=>omega
  | shrink _ hy ih=>exact ih hk
  | @split J k s a b c cap sub ih=>
    exact (Finset.sum_nonneg (fun i hi=>ih i hi hk)).trans cap
  | @hit k c hc z u s a hs ha f g left right ih₁ ih₂=>exact hc

/-- A zero-hit scalar factor can weight a continuation; negative
scalar values (not needed in actual positive path sum) shrink from
zero. No need to assume all internal caps of an arbitrary witness. -/
theorem Funded.zeroDegree_times {l:ℕ}{c x d y:ℝ}
    (hx:x≤c)(hc:0≤c)(hd:0≤d)(hy:0≤y)
    (g:Funded D r E l d y):Funded D r E l (c*d) (x*y):=by
  by_cases h0:0≤x
  · exact (g.scaleReceipt h0).inflateReceipt (mul_le_mul_of_nonneg_right hx hd)
  · exact (Funded.zeroReceipt (D:=D)(r:=r)(E:=E) l (mul_nonneg hc hd)).shrink
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0) hy)

/-- Exact product/continuation splice. The second continuation is
substituted below every first-side marked selection. This preserves
adaptive complete-entry choices and degree k+l; no order or physics
commutation is asserted, only the positive numerical witness. -/
theorem Funded.spliceReceipt {k l:ℕ}{c x d y:ℝ}
    (h:Funded D r E k c x)(g:Funded D r E l d y)
    (hc:0≤c)(hd:0≤d)(hy:0≤y):Funded D r E (k+l) (c*d) (x*y):=by
  induction h with
  | leaf hx=>simpa using (Funded.zeroDegree_times hx hc hd hy g)
  | shrink _ hx ih=>
    exact (ih hc).shrink (mul_le_mul_of_nonneg_right hx hy)
  | @split J k s a b c cap sub ih=>
    by_cases hk:k=0
    · have hx:(∑i∈s,b i)≤c:=
        (Finset.sum_le_sum (fun i hi=>(sub i hi).zeroDegreePrice hk)).trans cap
      subst k
      simpa using (Funded.zeroDegree_times hx hc hd hy g)
    · have hk':0<k:=Nat.pos_of_ne_zero hk
      have hcap:∑i∈s,a i*d≤c*d:=by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right cap hd
      rw [Finset.sum_mul]
      exact Funded.split s (fun i=>a i*d) (fun i=>b i*y) hcap (fun i hi=>
        ih i hi ((sub i hi).capNonneg_of_posDegree hk'))
  | @hit k c hc' z u s a hs ha f q left right ih₁ ih₂=>
    rw [show k+1+l=k+l+1 by omega,add_mul,Finset.sum_mul,Finset.sum_mul]
    simp_rw [mul_assoc]
    exact Funded.hit (mul_nonneg hc' hd) z u s a hs ha
      (fun i=>f i*y) (fun i=>q i*y) (fun i hi=>ih₁ i hi hc') (fun i hi=>ih₂ i hi hc')

end XuGap.Filled
```

Proofreading notes on untested Lean source: induction case `hit` binder order from exact original FilledTree: k c hc z u s t hs ht a b left right ih₁ ih₂. Above names a,ha,f,g or q correspond to t,ht and a,b; all usages positional. If scaleReceipt's `simp_rw [mul_left_comm t]` rewrites an undesired product, explicitly show term t * (price * f) = price * (t*f) by ring, then use Finset.sum_congr. In scale split case `rw [Finset.mul_sum]` at goal converts t*(Σ b) to Σ t*b. In spliceReceipt IH may retain hc as generalized premise as written; if Lean's induction generalizes other fixed g/hd/hy, pass named arguments. These are tactic issues; mathematical proof covers negative internal zero-degree caps by collapsing zero-degree prefix directly and positive-degree split subcaps via actual nonnegative theorem. No new positive witness datatype.

Actual source usage: at any full entered actual original decorated record, offspring tree continuations depend on that entire record and support/path; per-child budget uniform from independent root-anchor and child factorial spares. After choosing one actual record, construct sibling Funded receipts and splice them via this theorem (their coefficient/allowance products are the **positive absolute** tree weights, not a factorization of physical gauge law). Marked hit adds one degree, unmarked selection only split, actual closed branch scalar at zero remaining hits leaf. No global g,q used. Root-weighted hit helper in concrete note composes roots. Source fixed odd sixteen has at most16 genuine marked occurrences, but splice is general native arithmetic. Finite strict-cap approximation from original Cold2 note now uses scaleReceipt + inflateReceipt + shrink or zeroReceipt exactly. No replay/full physical producer/score.
## Strict finite witness completion without a Sheet.bound

The actual full signed/integrated output finite query has nonnegative cost X; its positive (already signed-grouped for the sharp LINEAR part) complete route/tree majorant Y may use a countable series, with X≤Y. For each ε>0 monotone finite subseries provides a finite actual positive Funded witness at strict cap c' and cost y≥X−ε. This hypothesis is from actual fixed selected route bank and absolute series, not a hypothetical arbitrary cap on X. The following lemma upgrades to a **finite** Funded witness at larger cap c; it does not invoke `Funded.sum`, `D.bound` or any estimated g,q. Negative y is harmless since ε is chosen small.

```lean
namespace XuGap.Filled
variable {Λ:Type} {D:Sheet Λ} {r:ℝ} {E:D.root→Set D.index}

theorem Funded.strictFiniteApprox {k:ℕ}{c' c x:ℝ}
    (hsmall:0≤c')(hstrict:c'<c)(hx:0≤x)
    (hApprox:∀ε:ℝ,0<ε→∃y:ℝ,Funded D r E k c' y ∧ x≤y+ε):
    Funded D r E k c x:=by
  by_cases hzero:x=0
  · subst x
    exact Funded.zeroReceipt k (hsmall.trans hstrict.le)
  have hx':0<x:=lt_of_le_of_ne hx (Ne.symm hzero)
  let t:ℝ:=1+(c-c')/(2*(c'+1))
  have hden:0<2*(c'+1):=by positivity
  have ht':1<t:=by
    dsimp [t]
    linarith [div_pos (sub_pos.mpr hstrict) hden]
  have ht:0<t:=lt_trans zero_lt_one ht'
  have hcap:t*c'≤c:=by
    dsimp [t]
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    have htcap:((c-c')*c')/(2*(c'+1))≤c-c':=by
      apply (div_le_iff₀ hden).2
      have hm:=mul_nonneg (sub_nonneg.mpr hstrict.le) (show 0≤c'+2 by linarith)
      nlinarith
    linarith
  have he:0<x-x/t:=sub_pos.mpr ((div_lt_iff₀ ht).2 (by nlinarith [mul_pos hx' (sub_pos.mpr ht')]))
  obtain ⟨y,hy,hxy⟩:=hApprox _ he
  have hxy':x/t≤y:=by linarith
  have hscaled:x≤t*y:=by
    have hh: x≤y*t:=(div_le_iff₀ ht).1 hxy'
    simpa [mul_comm] using hh
  exact ((hy.scaleReceipt ht.le).inflateReceipt hcap).shrink hscaled

end XuGap.Filled
```

Syntax guard: `rw [div_mul_eq_mul_div]` may require `div_mul_eq_mul_div₀` or explicit ring conversion; alternatively establish `(c-c')/(2*(c'+1))*c' ≤ c-c'` by multiplying inequality by positive denominator and `field_simp`. The mathematical t chosen safely >1 with t*c'≤c also if c'=0, because (c-c')c'≤(c-c')·2(c'+1). `hzero` orientation uses hx:0≤x, Ne.symm hzero:0≠x. `hscaled` is exact. For generated concrete one linear receipt use c'=T_l', c=T_l; nonlinear q use c'=(P_l')^(q−1), c=P_l^(q−1), positive strict as q≥2. Finite output selection query s can have finitely many q but countably many internal routes; choose each finite witness independently. Retain extra witness records only as dependency receipts, not signed terminal sum. This closes the positivity completion at actual fixed l once true path/owner/grouped signed bound and actual old Sheet record membership are supplied. No replay.

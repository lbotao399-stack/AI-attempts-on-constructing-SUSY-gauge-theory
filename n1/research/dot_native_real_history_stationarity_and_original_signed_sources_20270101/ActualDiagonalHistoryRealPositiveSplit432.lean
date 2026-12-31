import ActualDiagonalHistoryAnalyticRealCube432

/-! Exact real value signs for literal cumulative physical covariance
factors. Signed analytic reversal specializes to complex conjugation
on REAL momentum only. Nonprincipal meromorphic summands are
nonnegative because actual s is positive at their true aliases.
No arbitrary positive input matrix or generic covariance. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def ActualHistNonnegative432 (z:ℂ):Prop:=∃a:ℝ,0≤a ∧ z=(a:ℂ)
def ActualHistPositive432 (z:ℂ):Prop:=∃a:ℝ,0<a ∧ z=(a:ℂ)

theorem actualHistPosToNonneg432 {z:ℂ}(h:ActualHistPositive432 z):
    ActualHistNonnegative432 z:=by
  obtain ⟨a,ha,rfl⟩:=h
  exact ⟨a,ha.le,rfl⟩

theorem actualHistNonnegOfNonzero432 {z:ℂ}(h:ActualHistNonnegative432 z)
    (hz:z≠0):ActualHistPositive432 z:=by
  obtain ⟨a,ha,rfl⟩:=h
  refine ⟨a,lt_of_le_of_ne ha ?_,rfl⟩
  intro h0
  apply hz
  simp [←h0]

theorem actualHistPosNonzero432 {z:ℂ}(h:ActualHistPositive432 z):z≠0:=by
  obtain ⟨a,ha,rfl⟩:=h
  exact_mod_cast ha.ne'

theorem actualHistNNadd432 {a b:ℂ}(ha:ActualHistNonnegative432 a)
    (hb:ActualHistNonnegative432 b):ActualHistNonnegative432 (a+b):=by
  obtain ⟨x,hx,rfl⟩:=ha
  obtain ⟨y,hy,rfl⟩:=hb
  exact ⟨x+y,add_nonneg hx hy,by push_cast; rfl⟩

theorem actualHistPPaddNN432 {a b:ℂ}(ha:ActualHistPositive432 a)
    (hb:ActualHistNonnegative432 b):ActualHistPositive432 (a+b):=by
  obtain ⟨x,hx,rfl⟩:=ha
  obtain ⟨y,hy,rfl⟩:=hb
  exact ⟨x+y,add_pos_of_pos_of_nonneg hx hy,by push_cast; rfl⟩

theorem actualHistNNmul432 {a b:ℂ}(ha:ActualHistNonnegative432 a)
    (hb:ActualHistNonnegative432 b):ActualHistNonnegative432 (a*b):=by
  obtain ⟨x,hx,rfl⟩:=ha
  obtain ⟨y,hy,rfl⟩:=hb
  exact ⟨x*y,mul_nonneg hx hy,by push_cast; rfl⟩

theorem actualHistPPmul432 {a b:ℂ}(ha:ActualHistPositive432 a)
    (hb:ActualHistPositive432 b):ActualHistPositive432 (a*b):=by
  obtain ⟨x,hx,rfl⟩:=ha
  obtain ⟨y,hy,rfl⟩:=hb
  exact ⟨x*y,mul_pos hx hy,by push_cast; rfl⟩

theorem actualHistNNdiv432 {a b:ℂ}(ha:ActualHistNonnegative432 a)
    (hb:ActualHistPositive432 b):ActualHistNonnegative432 (a/b):=by
  obtain ⟨x,hx,rfl⟩:=ha
  obtain ⟨y,hy,rfl⟩:=hb
  exact ⟨x/y,div_nonneg hx hy.le,by push_cast; rfl⟩

theorem actualHistPPdiv432 {a b:ℂ}(ha:ActualHistPositive432 a)
    (hb:ActualHistPositive432 b):ActualHistPositive432 (a/b):=by
  obtain ⟨x,hx,rfl⟩:=ha
  obtain ⟨y,hy,rfl⟩:=hb
  exact ⟨x/y,div_pos hx hy,by push_cast; rfl⟩

theorem actualHistNNSum432 {I:Type}(s:Finset I)(a:I→ℂ)
    (h:∀i∈s,ActualHistNonnegative432 (a i)):
    ActualHistNonnegative432 (∑i∈s,a i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi]
    exact actualHistNNadd432 (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem actualHistNormSqNN432 (z:ℂ):ActualHistNonnegative432 (z*star z):=
  ⟨Complex.normSq z,Complex.normSq_nonneg z,Complex.mul_conj z⟩

theorem actualHistNormSqPP432 (z:ℂ)(hz:z≠0):ActualHistPositive432 (z*star z):=
  ⟨Complex.normSq z,Complex.normSq_pos.mpr hz,Complex.mul_conj z⟩

theorem actualHistDeltaNN432 (p:HistMomentum)(hp:∀i,(p i).im=0):
    ActualHistNonnegative432 (histDelta p):=by
  unfold histDelta
  apply actualHistNNSum432
  intro i _
  rw [actualHistQStarReal432 p hp i]
  exact actualHistNormSqNN432 _

theorem actualHistLineConj432 (L:ℕ)(p:HistMomentum)(hp:∀i,(p i).im=0)
    (i:Fin 4):histLine L (-p) i=star (histLine L p i):=by
  have hc:(starRingEnd ℂ) (p i)=p i:=by apply Complex.ext <;> simp [hp i]
  change (∑j:Fin L,Complex.exp (Complex.I*(j.val:ℂ)*(-p i))) =
    (starRingEnd ℂ) (∑j:Fin L,Complex.exp (Complex.I*(j.val:ℂ)*p i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.exp_conj]
  simp only [map_mul,Complex.conj_I,Complex.conj_natCast,hc]
  congr 1
  ring

theorem actualHistBoxConj432 (L:ℕ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    histBox L (-p)=star (histBox L p):=by
  change (∏i:Fin 4,(∑j:Fin L,Complex.exp
    (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*(-p i)))/(L:ℂ)) =
    (starRingEnd ℂ) (∏i:Fin 4,(∑j:Fin L,Complex.exp
    (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*p i))/(L:ℂ))
  simp only [map_prod,map_div₀,map_sum,Complex.conj_natCast]
  apply Finset.prod_congr rfl
  intro i _
  have hc:(starRingEnd ℂ) (p i)=p i:=by apply Complex.ext <;> simp [hp i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.exp_conj]
  simp only [map_mul,map_sub,Complex.conj_I,Complex.conj_natCast,hc,Pi.neg_apply]
  congr 1
  ring

theorem actualHistFilterConj432 (L J:ℕ)(p:HistMomentum)(hp:∀i,(p i).im=0)
    (i:Fin 4):histFilterStar L J p i=star (histFilter L J p i):=by
  unfold histFilterStar histFilter
  rw [actualHistBoxConj432 L p hp,actualHistLineConj432 L p hp]
  simp

structure ActualHistoryRealPositiveSplit432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):Prop where
  s:ActualHistNonnegative432 (S.s p)
  a:∀i,ActualHistPositive432 (S.a p i)
  rem:∀i,ActualHistNonnegative432 (S.rem p i)

theorem actualHistoryGhatPositive432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (h:ActualHistoryRealPositiveSplit432 S p)(i:Fin 4):
    ActualHistPositive432 (S.Ghat p i):=
  actualHistPPaddNN432 (h.a i) (actualHistNNmul432 h.s (h.rem i))

theorem actualHistoryGmerPositive432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (h:ActualHistoryRealPositiveSplit432 S p)(hs:S.s p≠0)(i:Fin 4):
    ActualHistPositive432 (S.Gmer p i):=
  actualHistPPdiv432 (actualHistoryGhatPositive432 S p h i)
    (actualHistNonnegOfNonzero432 h.s hs)

def ActualHistoryPositiveSplitRealCube432 (S:ActualDiagonalPoleSplit):Prop:=
  ∀p,ActualHistoryRealCube432 p→ActualHistoryRealPositiveSplit432 S p

theorem actualHardHistoryPositiveSplit432:
    ActualHistoryPositiveSplitRealCube432 actualHardTwoPoleSplit:=by
  intro p hp
  let k:=histScale 2 p
  have hk:=actualHistoryRealCubeScale432 2 (by decide) p hp
  have hr:∀i,(k i).im=0:=fun i=>(hk i).1
  constructor
  · exact actualHistNNmul432 ⟨4,by norm_num,by norm_num⟩ (actualHistDeltaNN432 k hr)
  · intro i
    change ActualHistPositive432 (histLine 2 k i*histLine 2 (-k) i/4)
    rw [actualHistLineConj432 2 k hr]
    exact actualHistPPdiv432
      (actualHistNormSqPP432 _ (actualHistLinePrincipalNonzero432 2 (by decide) p hp i))
      ⟨4,by norm_num,by norm_num⟩
  · intro i
    change ActualHistNonnegative432 ((∑l∈Finset.univ.erase
      (histPrincipalAlias 2 (by decide)),_)/16)
    apply actualHistNNdiv432 _ ⟨16,by norm_num,by norm_num⟩
    apply actualHistNNSum432
    intro l hl
    let q:=histAliasMomentum 2 p l
    have hq:=actualHistoryNonprincipalRealPuncture432 2 (by decide) p hp l
      (Finset.mem_erase.mp hl).1
    change ActualHistNonnegative432 (histLine 2 q i*histLine 2 (-q) i/histDelta q)
    rw [actualHistLineConj432 2 q hq.1]
    exact actualHistNNdiv432 (actualHistNormSqNN432 _)
      (actualHistNonnegOfNonzero432 (actualHistDeltaNN432 q hq.1)
        (actualHistoryDeltaNonzero432 q hq))

theorem actualOrdinaryHistoryPositiveSplit432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hκ:0<step.κ)
    (hS:ActualHistoryRealPoleSafe432 S)(hPos:ActualHistoryPositiveSplitRealCube432 S):
    ActualHistoryPositiveSplitRealCube432 (actualOrdinaryPoleStep S step):=by
  intro p hp
  let k:=histScale step.L p
  have hk:=actualHistoryRealCubeScale432 step.L step.hL p hp
  have hr:∀i,(k i).im=0:=fun i=>(hk i).1
  have hpos:=hPos k hk
  have hL:(0:ℝ)<step.L:=by exact_mod_cast step.hL
  have hpow (r:ℕ):ActualHistPositive432 ((step.L:ℂ)^r):=
    ⟨(step.L:ℝ)^r,pow_pos hL _,by push_cast; rfl⟩
  constructor
  · exact actualHistNNmul432 (actualHistPosToNonneg432 (hpow 2)) hpos.s
  · intro i
    change ActualHistPositive432 (histFilter step.L step.J k i*
      histFilterStar step.L step.J k i*S.a k i/(step.L:ℂ)^2)
    rw [actualHistFilterConj432 step.L step.J k hr]
    have hf:histFilter step.L step.J k i≠0:=mul_ne_zero
      (pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp))
      (actualHistLinePrincipalNonzero432 step.L step.hL p hp i)
    exact actualHistPPdiv432
      (actualHistPPmul432 (actualHistNormSqPP432 _ hf) (hpos.a i)) (hpow 2)
  · intro i
    change ActualHistNonnegative432 ((histFilter step.L step.J k i*
      histFilterStar step.L step.J k i*S.rem k i+
      (∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),_))/
      (step.L:ℂ)^4+(step.κ:ℂ)⁻¹)
    apply actualHistNNadd432
    · apply actualHistNNdiv432 _ (hpow 4)
      apply actualHistNNadd432
      · rw [actualHistFilterConj432 step.L step.J k hr]
        exact actualHistNNmul432 (actualHistNormSqNN432 _) (hpos.rem i)
      · apply actualHistNNSum432
        intro l hl
        let q:=histAliasMomentum step.L p l
        have hq:=actualHistoryNonprincipalRealPuncture432 step.L step.hL p hp l
          (Finset.mem_erase.mp hl).1
        have hqc:=actualHistoryAliasRealCube432 step.L step.hL p hp l
        change ActualHistNonnegative432 (histFilter step.L step.J q i*
          histFilterStar step.L step.J q i*S.Gmer q i)
        rw [actualHistFilterConj432 step.L step.J q hq.1]
        exact actualHistNNmul432 (actualHistNormSqNN432 _)
          (actualHistPosToNonneg432 (actualHistoryGmerPositive432 S q
            (hPos q hqc) (hS q hq) i))
    · exact ⟨step.κ⁻¹,inv_nonneg.mpr hκ.le,by push_cast; rfl⟩

theorem actualHistoryFoldPositiveSplit432
    (steps:List ActualOrdinaryHistoryStep)(S:ActualDiagonalPoleSplit)
    (hS:ActualHistoryRealPoleSafe432 S)(hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hκ:∀step∈steps,0<step.κ):
    ActualHistoryPositiveSplitRealCube432 (steps.foldl actualOrdinaryPoleStep S):=by
  induction steps generalizing S with
  | nil=>exact hPos
  | cons step tail ih=>
    rw [List.foldl_cons]
    apply ih
    · exact actualOrdinaryHistoryRealPoleSafe432 S step hS
    · exact actualOrdinaryHistoryPositiveSplit432 S step (hκ step (by simp)) hS hPos
    · intro t ht
      exact hκ t (by simp [ht])

theorem actualDiagonalHistoryPositiveSplit432 (steps:List ActualOrdinaryHistoryStep)
    (hκ:∀step∈steps,0<step.κ):
    ActualHistoryPositiveSplitRealCube432 (actualDiagonalHistory steps):=
  actualHistoryFoldPositiveSplit432 steps actualHardTwoPoleSplit
    actualHardHistoryRealPoleSafe432 actualHardHistoryPositiveSplit432 hκ

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryPositiveSplit432

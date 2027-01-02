import ActualOldOrdinaryOriginalAFAGMass432
/-! True original KT with one corrected inverse and exact row/column
mass of its rectangular branches. The grouped residual half premise
is explicit, not inferred from ungrouped absolute product bounds. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

def actualOldOrdinaryPathMassCap432{I J:Type}(A:ActualCountableColorPath I J Read)(b:ℝ≥0∞):Prop:=
  (∀i c,A.positiveRowMass i c≤b) ∧ (∀j d,A.positiveColumnMass j d≤b)
theorem actualOldOrdinaryPathMassCapMul432{I J K:Type}(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (a b:ℝ≥0∞)(ha:actualOldOrdinaryPathMassCap432 A a)(hb:actualOldOrdinaryPathMassCap432 B b):
    actualOldOrdinaryPathMassCap432 (A.mul B) (a*b):=by
  constructor
  · intro i c;exact (ActualCountableColorPath.positiveRowMass_mul_le A B i c b hb.1).trans (mul_le_mul_right' (ha.1 i c) _)
  · intro j d;exact (ActualCountableColorPath.positiveColumnMass_mul_le A B j d a ha.2).trans (mul_le_mul_left' (hb.2 j d) _)
theorem actualOldOrdinaryPathMassCapAdj432{I J:Type}(A:ActualCountableColorPath I J Read)(a:ℝ≥0∞)
    (ha:actualOldOrdinaryPathMassCap432 A a):actualOldOrdinaryPathMassCap432 A.adj a:=by
  exact ⟨fun j d=>by simpa only [ActualCountableColorPath.positiveRowMass_adj] using ha.2 j d,
    fun i c=>by simpa only [ActualCountableColorPath.positiveColumnMass_adj] using ha.1 i c⟩
theorem actualOldOrdinaryPathMassCapOneSub432{I:Type}[Fintype I][DecidableEq I](A:ActualCountableColorPath I I Read)(a:ℝ≥0∞)
    (ha:actualOldOrdinaryPathMassCap432 A a):actualOldOrdinaryPathMassCap432 (ActualCountableColorPath.one.add (A.scale (-1))) (1+a):=by
  constructor
  · intro i c;rw [ActualCountableColorPath.positiveRowMass_add,ActualCountableColorPath.positiveRowMass_one,ActualCountableColorPath.positiveRowMass_scale];simp only [norm_neg,norm_one,ENNReal.ofReal_one,one_mul];exact add_le_add_right (ha.1 i c) _
  · intro j d;rw [ActualCountableColorPath.positiveColumnMass_add,ActualCountableColorPath.positiveColumnMass_one,ActualCountableColorPath.positiveColumnMass_scale];simp only [norm_neg,norm_one,ENNReal.ofReal_one,one_mul];exact add_le_add_right (ha.2 j d) _
theorem actualOldOrdinaryPathMassCapRow432{I J K:Type}(A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read)
    (a b:ℝ≥0∞)(ha:actualOldOrdinaryPathMassCap432 A a)(hb:actualOldOrdinaryPathMassCap432 B b):
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalPathRow432 A B) (a+b):=by
  constructor
  · intro i c;cases i with
    | inl i=>exact (ha.1 i c).trans le_self_add
    | inr j=>exact (hb.1 j c).trans le_add_self
  · intro k d
    unfold ActualCountableColorPath.positiveColumnMass
    have he:(∑'i:I⊕J,∑'c:Fin 3,(actualOldOrdinaryOriginalPathRow432 A B).positiveEntryMass i k c d)=
      A.positiveColumnMass k d+B.positiveColumnMass k d:=ENNReal.summable.tsum_sum ENNReal.summable
    rw [he]
    exact add_le_add (ha.2 k d) (hb.2 k d)

theorem actualOldOrdinaryOriginalCompressionInverseMass432
    (A E:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)
    (a:ℝ≥0∞)(hA:actualOldOrdinaryPathMassCap432 A a)(hE:actualOldOrdinaryPathMassCap432 E (2:ℝ≥0∞)⁻¹):
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalCompressionInverse432 A E) (a*2):=by
  unfold actualOldOrdinaryOriginalCompressionInverse432
  apply actualOldOrdinaryPathMassCapMul432 _ _ a 2 hA
  constructor
  · exact ActualCountableColorPath.positiveRowMass_powerSeries_half E (fun _=>1) (by simp) hE.1
  · exact ActualCountableColorPath.positiveColumnMass_powerSeries_half E (fun _=>1) (by simp) hE.2

theorem actualOldOrdinaryOriginalKTMass432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (P Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(H:ActualOldOrdinaryOriginalFineBank432 M Read)
    (A E:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)
    (z:ℂ)(s p g h a:ℝ≥0∞)
    (hS:actualOldOrdinaryPathMassCap432 S s)(hP:actualOldOrdinaryPathMassCap432 P p)
    (hG:actualOldOrdinaryPathMassCap432 Gin g)(hH:actualOldOrdinaryPathMassCap432 H h)
    (hA:actualOldOrdinaryPathMassCap432 A a)(hE:actualOldOrdinaryPathMassCap432 E (2:ℝ≥0∞)⁻¹):
    let B:=actualOldOrdinaryOriginalColorStationaryB432 Gin P
    let b:=1+(1+p)*g*p
    let f:=1+ENNReal.ofReal ‖Complex.exp (star z/2)‖*s
    let K:=actualOldOrdinaryOriginalColorKT432 S P B H (actualOldOrdinaryOriginalCompressionInverse432 A E) z
    actualOldOrdinaryPathMassCap432 K ((p*(f*b))*(a*2)+((1+h)*f)*(a*2)):=by
  let B:=actualOldOrdinaryOriginalColorStationaryB432 Gin P
  let b:ℝ≥0∞:=1+(1+p)*g*p
  let f:ℝ≥0∞:=1+ENNReal.ofReal ‖Complex.exp (star z/2)‖*s
  let AF:=actualOldOrdinaryOriginalColorAF432 S (star z)
  let AG:=actualOldOrdinaryOriginalColorAG432 S (star z)
  let R:=actualOldOrdinaryOriginalCompressionInverse432 A E
  have hB:actualOldOrdinaryPathMassCap432 B b:=by
    constructor
    · intro x c;exact (actualOldOrdinaryOriginalStationaryMass432 Gin P g p hG.1 hG.2 hP.1 hP.2 x c).2.2.1
    · intro x c;exact (actualOldOrdinaryOriginalStationaryMass432 Gin P g p hG.1 hG.2 hP.1 hP.2 x c).2.2.2
  have hAF:actualOldOrdinaryPathMassCap432 AF f:=by
    constructor
    · intro i c;exact (actualOldOrdinaryOriginalColorAFMass432 S (star z) s hS.1 hS.2 i (0,0) c 0).1
    · intro j d;exact (actualOldOrdinaryOriginalColorAFMass432 S (star z) s hS.1 hS.2 (.inl ⟨(0,0),by change (0:ℕ)<2; omega⟩) j 0 d).2
  have hAG:actualOldOrdinaryPathMassCap432 AG f:=by
    constructor
    · intro i c;exact (actualOldOrdinaryOriginalColorAGMass432 S (star z) s hS.1 hS.2 i (0,0) c 0).1
    · intro j d;exact (actualOldOrdinaryOriginalColorAGMass432 S (star z) s hS.1 hS.2 (.inl ⟨(0,0),by change (0:ℕ)<2; omega⟩) j 0 d).2
  have hR:=actualOldOrdinaryOriginalCompressionInverseMass432 A E a hA hE
  apply actualOldOrdinaryPathMassCapRow432
  · apply actualOldOrdinaryPathMassCapMul432 _ _ _ _ _ hR
    apply actualOldOrdinaryPathMassCapMul432 _ _ _ _ hP
    exact actualOldOrdinaryPathMassCapAdj432 _ _ (actualOldOrdinaryPathMassCapMul432 AF B f b hAF hB)
  · apply actualOldOrdinaryPathMassCapMul432 _ _ _ _ _ hR
    apply actualOldOrdinaryPathMassCapMul432
    · exact actualOldOrdinaryPathMassCapOneSub432 H h hH
    · exact actualOldOrdinaryPathMassCapAdj432 AG f hAG
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathMassCapMul432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathMassCapAdj432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathMassCapOneSub432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPathMassCapRow432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionInverseMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalKTMass432

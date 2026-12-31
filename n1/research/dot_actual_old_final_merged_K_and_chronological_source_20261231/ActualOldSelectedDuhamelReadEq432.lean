import ActualOldSameBareDuhamelPath432
import ActualFinitePhysicalPathReadAgreement432

/-! Exact per-chosen original numerical Duhamel read agreement.
Map the actual same path labels of two held charts, preserving
all old slots, CAR branch, ad degree, and ordered simplex.
Actual newest/older same-label alignment is part of the fixed
hybrid geometry (literal identity in the actual constructor).
No equality of collapsed P matrices or of different regions. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F]{agree:Read→Prop}
variable {A B:PathMatrix F F}
variable {r:ActualPathReadRegistry432 A Read}{s:ActualPathReadRegistry432 B Read}
variable (h:ActualFinitePathReadAgreement432 r s agree)

def actualOldSameQuadChart432(q:ActualOldSameBareQuadPath432 A):ActualOldSameBareQuadPath432 B:=
  ⟨q.term,q.mid,h.shape _ _ q.path⟩

theorem actualOldSameQuadChartReads432(q:ActualOldSameBareQuadPath432 A):
    actualOldSameBareQuadReads432 r q=
      actualOldSameBareQuadReads432 s (actualOldSameQuadChart432 h q):=
  h.reads _ _ q.path

theorem actualOldSameQuadChartCoeff432(J:Matrix F F ℂ)(q:ActualOldSameBareQuadPath432 A)
    (hr:∀e∈actualOldSameBareQuadReads432 r q,agree e):
    actualOldSameBareQuadCoeff432 J q=
      actualOldSameBareQuadCoeff432 J (actualOldSameQuadChart432 h q):=by
  unfold actualOldSameBareQuadCoeff432 actualOldSameQuadChart432
  rw [h.coeff _ _ q.path hr]

def actualOldSameAdStepChart432(q:ActualOldSameBareAdStep432 A):ActualOldSameBareAdStep432 B:=
  ⟨actualOldSameQuadChart432 h q.quad,q.rightBranch⟩

theorem actualOldSameAdStepChartCoeff432(J:Matrix F F ℂ)(out input:SignedSlot F)
    (q:ActualOldSameBareAdStep432 A)
    (hr:∀e∈actualOldSameBareQuadReads432 r q.quad,agree e):
    actualOldSameBareAdStepCoeff432 J out input q=
      actualOldSameBareAdStepCoeff432 J out input (actualOldSameAdStepChart432 h q):=by
  unfold actualOldSameBareAdStepCoeff432 actualOldSameAdStepChart432
  rw [actualOldSameQuadChartCoeff432 h J q.quad hr]
  rfl

def actualOldSameAdExpChart432(p:ActualOldSameBareAdExpPath432 A):
    ActualOldSameBareAdExpPath432 B:=
  ⟨p.degree,p.slots,fun i=>actualOldSameAdStepChart432 h (p.steps i)⟩

theorem actualOldSameAdExpChartReads432(p:ActualOldSameBareAdExpPath432 A):
    actualOldSameBareAdExpReads432 r p=
      actualOldSameBareAdExpReads432 s (actualOldSameAdExpChart432 h p):=by
  unfold actualOldSameBareAdExpReads432 actualOldSameAdExpChart432
  congr 2
  funext i
  exact actualOldSameQuadChartReads432 h (p.steps i).quad

theorem actualOldSameAdExpChartCoeff432(J:Matrix F F ℂ)(out input:SignedSlot F)
    (p:ActualOldSameBareAdExpPath432 A)(t:ℝ)
    (hr:∀e∈actualOldSameBareAdExpReads432 r p,agree e):
    actualOldSameBareAdExpCoeff432 J out input p t=
      actualOldSameBareAdExpCoeff432 J out input (actualOldSameAdExpChart432 h p) t:=by
  unfold actualOldSameBareAdExpCoeff432 actualOldSameAdExpChart432
  split_ifs with hp
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact actualOldSameAdStepChartCoeff432 h J _ _ (p.steps i)
      (fun e he=>hr e (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,he⟩))
  · rfl

variable {A0 B0:PathMatrix F F}
variable {r0:ActualPathReadRegistry432 A0 Read}{s0:ActualPathReadRegistry432 B0 Read}
variable (h0:ActualFinitePathReadAgreement432 r0 s0 agree)
variable (shape:∀i j,A.Path i j≃A0.Path i j)(shape':∀i j,B.Path i j≃B0.Path i j)

/-- Actual commuting common-label square of oldest/newest
hybrid source and the second chart. For actual fixed
variable-order bare path shape, every map is identity on
the chosen full structural label. -/
variable (hc:∀i j p,h0.shape i j (shape i j p)=shape' i j (h.shape i j p))

def actualOldSameDuhamelChart432(p:ActualOldSameBareDuhamelPath432 A):
    ActualOldSameBareDuhamelPath432 B:=
  ⟨actualOldSameQuadChart432 h p.delta,p.outL,p.outR,
    actualOldSameAdExpChart432 h p.adL,actualOldSameAdExpChart432 h p.adR⟩

theorem actualOldSameDuhamelChartCoeff432(J:Matrix F F ℂ)
    (p:ActualOldSameBareDuhamelPath432 A)(t:ℝ)
    (hr:∀e∈actualOldSameBareDuhamelReads432 A A0 r r0 shape p,agree e):
    actualOldSameBareDuhamelCoeff432 A A0 shape J p t=
      actualOldSameBareDuhamelCoeff432 B B0 shape' J (actualOldSameDuhamelChart432 h p) t:=by
  have hd1:=actualOldSameQuadChartCoeff432 h J p.delta (fun e he=>
    hr e (by simp [actualOldSameBareDuhamelReads432,he]))
  have hd0:=actualOldSameQuadChartCoeff432 h0 J
    (actualOldSameBareQuadRelabel432 A A0 shape p.delta) (fun e he=>
    hr e (by simp [actualOldSameBareDuhamelReads432,he]))
  have hmap:actualOldSameQuadChart432 h0 (actualOldSameBareQuadRelabel432 A A0 shape p.delta)=
    actualOldSameBareQuadRelabel432 B B0 shape' (actualOldSameQuadChart432 h p.delta):=by
    unfold actualOldSameQuadChart432 actualOldSameBareQuadRelabel432
    congr 1
    exact hc _ _ p.delta.path
  have hL:=actualOldSameAdExpChartCoeff432 h J p.outL
    (actualOldSameBareQuadSlots432 p.delta).1 p.adL t (fun e he=>
      hr e (by simp [actualOldSameBareDuhamelReads432,he]))
  have hR:=actualOldSameAdExpChartCoeff432 h J p.outR
    (actualOldSameBareQuadSlots432 p.delta).2 p.adR t (fun e he=>
      hr e (by simp [actualOldSameBareDuhamelReads432,he]))
  unfold actualOldSameBareDuhamelCoeff432 actualOldSameBareQuadDelta432 actualOldSameDuhamelChart432
  rw [hd1,hd0,hmap,hL,hR]
  rfl

/-- Ordered simplex is unchanged for the entire actual chosen
region word. Equality uses the pointwise same integrand, no
cyclic trace and no independent time or chart selection. -/
theorem actualOldSameDuhamelTermChartReadEq432(J:Matrix F F ℂ)
    (p:List (ActualOldSameBareDuhamelPath432 A))
    (hr:∀q∈p,∀e∈actualOldSameBareDuhamelReads432 A A0 r r0 shape q,agree e):
    actualOldSameBareDuhamelTerm432 A A0 shape J p=
      actualOldSameBareDuhamelTerm432 B B0 shape' J (p.map (actualOldSameDuhamelChart432 h)):=by
  have hw:(p.map (actualOldSameDuhamelChart432 h)).flatMap (fun q=>[q.outL,q.outR])=
      p.flatMap (fun q=>[q.outL,q.outR]):=by
    induction p with
    | nil=>rfl
    | cons q p ih=>simp [actualOldSameDuhamelChart432,ih]
  have hf:p.map (actualOldSameBareDuhamelCoeff432 A A0 shape J)=
      (p.map (actualOldSameDuhamelChart432 h)).map (actualOldSameBareDuhamelCoeff432 B B0 shape' J):=by
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    funext t
    exact actualOldSameDuhamelChartCoeff432 h h0 shape shape' hc J q t (hr q hq)
  unfold actualOldSameBareDuhamelTerm432
  rw [hw,←hf]

end
end Step17Source.Occupied.Marked

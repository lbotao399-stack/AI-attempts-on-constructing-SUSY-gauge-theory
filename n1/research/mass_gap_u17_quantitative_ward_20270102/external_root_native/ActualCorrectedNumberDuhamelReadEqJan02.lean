import ActualOldSelectedDuhamelReadEq432
import ActualOldCumulativeDressedDuhamelWords432

/-! Numeric read agreement for the actual graph-number-preserving
Duhamel tail and the conjugation of every selected bare raw leg.
Ordered simplex, signs, all dependent slots, and exact reads
are unchanged. Source-only pending native replay. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Matrix
open scoped BigOperators
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]{agree:Read→Prop}
variable {A B:PathMatrix F F}
variable {r:ActualPathReadRegistry432 A Read}{s:ActualPathReadRegistry432 B Read}
variable (h:ActualFinitePathReadAgreement432 r s agree)

def actualNumberQuadChartJan02 (q:ActualOldNumberQuadPath432 A):ActualOldNumberQuadPath432 B :=
  actualOldNumberQuadPull432 h.shape q

theorem actualNumberQuadChartCoeffJan02 (q:ActualOldNumberQuadPath432 A)
    (hr:∀e∈actualOldNumberQuadReads432 r q,agree e):
    actualOldNumberQuadCoeff432 q=actualOldNumberQuadCoeff432 (actualNumberQuadChartJan02 h q):=
  h.coeff q.create q.remove q.path hr

def actualNumberAdStepChartJan02 (q:ActualOldNumberAdStep432 A):ActualOldNumberAdStep432 B :=
  ⟨actualNumberQuadChartJan02 h q.quad,q.rightBranch⟩

theorem actualNumberAdStepChartCoeffJan02(out input:SignedSlot F)(q:ActualOldNumberAdStep432 A)
    (hr:∀e∈actualOldNumberQuadReads432 r q.quad,agree e):
    actualOldNumberAdStepCoeff432 out input q=
      actualOldNumberAdStepCoeff432 out input (actualNumberAdStepChartJan02 h q):=by
  unfold actualOldNumberAdStepCoeff432 actualNumberAdStepChartJan02
  rw [actualNumberQuadChartCoeffJan02 h q.quad hr]
  rfl

def actualNumberAdExpChartJan02 (p:ActualOldNumberAdExpPath432 A):ActualOldNumberAdExpPath432 B :=
  ⟨p.degree,p.slots,fun i=>actualNumberAdStepChartJan02 h (p.steps i)⟩

theorem actualNumberAdExpChartCoeffJan02(out input:SignedSlot F)(p:ActualOldNumberAdExpPath432 A)(t:ℝ)
    (hr:∀e∈actualOldNumberAdExpReads432 r p,agree e):
    actualOldNumberAdExpCoeff432 out input p t=
      actualOldNumberAdExpCoeff432 out input (actualNumberAdExpChartJan02 h p) t:=by
  unfold actualOldNumberAdExpCoeff432 actualNumberAdExpChartJan02
  split_ifs with hp
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact actualNumberAdStepChartCoeffJan02 h _ _ (p.steps i)
      (fun e he=>hr e (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,he⟩))
  · rfl

variable {A0 B0:PathMatrix F F}
variable {r0:ActualPathReadRegistry432 A0 Read}{s0:ActualPathReadRegistry432 B0 Read}
variable (h0:ActualFinitePathReadAgreement432 r0 s0 agree)
variable (shape:∀i j,A.Path i j≃A0.Path i j)(shape':∀i j,B.Path i j≃B0.Path i j)
variable (hc:∀i j p,h0.shape i j (shape i j p)=shape' i j (h.shape i j p))

def actualNumberDuhamelChartJan02(p:ActualOldNumberDuhamelPath432 A):
    ActualOldNumberDuhamelPath432 B:=
  ⟨actualNumberQuadChartJan02 h p.delta,p.outL,p.outR,
    actualNumberAdExpChartJan02 h p.adL,actualNumberAdExpChartJan02 h p.adR⟩

theorem actualNumberDuhamelChartCoeffJan02(p:ActualOldNumberDuhamelPath432 A)(t:ℝ)
    (hr:∀e∈actualOldNumberDuhamelReads432 shape r r0 p,agree e):
    actualOldNumberDuhamelCoeff432 shape p t=
      actualOldNumberDuhamelCoeff432 shape' (actualNumberDuhamelChartJan02 h p) t:=by
  have hd1:=actualNumberQuadChartCoeffJan02 h p.delta (fun e he=>
    hr e (by simp [actualOldNumberDuhamelReads432,he]))
  have hd0:=actualNumberQuadChartCoeffJan02 h0
    (actualOldNumberQuadPull432 shape p.delta) (fun e he=>
      hr e (by simp [actualOldNumberDuhamelReads432,he]))
  have hmap:actualNumberQuadChartJan02 h0 (actualOldNumberQuadPull432 shape p.delta)=
    actualOldNumberQuadPull432 shape' (actualNumberQuadChartJan02 h p.delta):=by
    unfold actualNumberQuadChartJan02 actualOldNumberQuadPull432
    congr 1
    exact hc _ _ p.delta.path
  have hL:=actualNumberAdExpChartCoeffJan02 h p.outL p.delta.slots.1 p.adL t
    (fun e he=>hr e (by simp [actualOldNumberDuhamelReads432,he]))
  have hR:=actualNumberAdExpChartCoeffJan02 h p.outR p.delta.slots.2 p.adR t
    (fun e he=>hr e (by simp [actualOldNumberDuhamelReads432,he]))
  unfold actualOldNumberDuhamelCoeff432 actualNumberDuhamelChartJan02
  rw [hd1,hd0,hmap,hL,hR]
  rfl

theorem actualNumberDuhamelWordChartCoeffJan02(p:List (ActualOldNumberDuhamelPath432 A))
    (hr:∀q∈p,∀e∈actualOldNumberDuhamelReads432 shape r r0 q,agree e):
    (actualOldNumberDuhamelWord432 shape r r0 p).term=
      (actualOldNumberDuhamelWord432 shape' s s0 (p.map (actualNumberDuhamelChartJan02 h))).term:=by
  have hw:(p.map (actualNumberDuhamelChartJan02 h)).flatMap (fun q=>[q.outL,q.outR])=
      p.flatMap (fun q=>[q.outL,q.outR]):=by
    induction p with
    | nil=>rfl
    | cons q p ih=>simp [actualNumberDuhamelChartJan02,ih]
  have hf:p.map (actualOldNumberDuhamelCoeff432 shape)=
      (p.map (actualNumberDuhamelChartJan02 h)).map (actualOldNumberDuhamelCoeff432 shape'):=by
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    funext t
    exact actualNumberDuhamelChartCoeffJan02 h h0 shape shape' hc q t (hr q hq)
  unfold actualOldNumberDuhamelWord432
  rw [hw,←hf]

/-- One number-ad path per actual original bare raw input
letter, including raw inputs whose final CAR product later
cancels. Exact scalar and raw word order preserved. -/
def actualNumberConjugationChartJan02
    (u u':ActualOldDuhamelReadWord432 F Read)(hu:u.term=u'.term)
    (p:Fin u.term.2.length→SignedSlot F×ActualOldNumberAdExpPath432 A):
    Fin u'.term.2.length→SignedSlot F×ActualOldNumberAdExpPath432 B :=
  fun i=>let j:Fin u.term.2.length:=⟨i.val,by rw [hu];exact i.isLt⟩
    ((p j).1,actualNumberAdExpChartJan02 h (p j).2)

theorem actualNumberConjugationChartCoeffJan02
    (u u':ActualOldDuhamelReadWord432 F Read)(hu:u.term=u'.term)
    (p:Fin u.term.2.length→SignedSlot F×ActualOldNumberAdExpPath432 A)
    (hr:∀i,∀e∈actualOldNumberAdExpReads432 r (p i).2,agree e):
    (actualOldConjugatedRotationWord432 r u p).term=
      (actualOldConjugatedRotationWord432 s u'
        (actualNumberConjugationChartJan02 h u u' hu p)).term:=by
  -- Eliminate the actual raw-word equality FIRST so dependent
  -- finite argument indices have literally the same type.
  rcases u with ⟨t,reads⟩
  rcases u' with ⟨t',reads'⟩
  change t=t' at hu
  subst t'
  apply Prod.ext
  · change t.1*(∏i:Fin t.2.length,
      actualOldNumberAdExpCoeff432 (p i).1 (t.2.get i) (p i).2 1)=
      t.1*(∏i:Fin t.2.length,
      actualOldNumberAdExpCoeff432 (p i).1 (t.2.get i)
        (actualNumberAdExpChartJan02 h (p i).2) 1)
    congr 1
    exact Finset.prod_congr rfl (fun i _=>actualNumberAdExpChartCoeffJan02 h
      (p i).1 (t.2.get i) (p i).2 1 (hr i))
  · rfl

end
end Step17Source.Occupied.Marked

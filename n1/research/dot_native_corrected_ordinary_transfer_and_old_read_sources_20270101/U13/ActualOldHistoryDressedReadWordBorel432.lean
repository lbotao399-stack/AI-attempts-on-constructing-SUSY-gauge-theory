import ActualOldDuhamelMonomialSimplexBorel432

/-! Literal fixed chosen raw rotation and number-Duhamel region
coefficient Borel. The projected rotation uses its complete
whole-word charge; number tail stays right, all original
path labels retained. No CAR exteriorization here. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {F Z:Type}[Fintype F][DecidableEq F][LinearOrder F][MeasurableSpace Z]
variable (A B:PathMatrix F F)
variable (a:Z→∀i j,A.Path i j→ℂ)(b:Z→∀i j,B.Path i j→ℂ)
variable (ha:∀i j p,Measurable(fun z=>a z i j p))(hb:∀i j p,Measurable(fun z=>b z i j p))
variable (shape:∀i j,A.Path i j≃B.Path i j)
local notation "A1" z=>actualOldBorelDuhamelPathAt432 A a z
local notation "A0" z=>actualOldBorelDuhamelPathAt432 B b z

theorem actualOldBorelRotationWordMeasurable432(J:Matrix F F ℂ)
    (ps:List (ActualOldSameBareDuhamelPath432 A)):
    Measurable(fun z=>(actualOldSameBareDuhamelTerm432 (A1 z) (A0 z) shape J ps).1):=by
  let k:Fin ps.length→ℕ:=fun i=>actualOldRotationDuhamelDegree432 (ps.get i)
  let c:Fin ps.length→Z→ℂ:=fun i z=>actualOldSameBareDuhamelCoeff432 (A1 z) (A0 z) shape J (ps.get i) 1
  have hc:∀i,Measurable(c i):=fun i=>actualOldBorelRotationDuhamelMeasurable432 A a ha B b hb shape J (ps.get i)
  have he:∀z:Z,
      ps.map(actualOldSameBareDuhamelCoeff432 (A1 z) (A0 z) shape J)=
      List.ofFn(fun i:Fin ps.length=>fun t=>c i z*(t:ℂ)^k i):=by
    intro z
    apply List.ext_get
    · simp
    · intro n hn hn'
      funext t
      simp [c,k,actualOldRotationDuhamelDegree432,actualOldRotationDuhamelMonomial432,mul_comm]
  unfold actualOldSameBareDuhamelTerm432
  by_cases h:actualRotationProjectedWord (ps.flatMap(fun p=>[p.outL,p.outR]))
  · simp only [h,if_true]
    simp_rw [he]
    exact actualOldDuhamelMonomialSimplex_measurable432 ps.length k c hc
  · simp only [h,if_false]
    exact measurable_const

theorem actualOldBorelNumberWordMeasurable432(ps:List (ActualOldNumberDuhamelPath432 A)):
    Measurable(fun z=>actualRotationSimplex
      (ps.map(actualOldNumberDuhamelCoeff432 (A1:=A1 z) (A0:=A0 z) shape)) 1):=by
  let k:Fin ps.length→ℕ:=fun i=>actualOldNumberDuhamelDegree432 (ps.get i)
  let c:Fin ps.length→Z→ℂ:=fun i z=>actualOldNumberDuhamelCoeff432
    (A1:=A1 z)(A0:=A0 z) shape (ps.get i) 1
  have hc:∀i,Measurable(c i):=fun i=>actualOldBorelNumberDuhamelMeasurable432 A a ha B b hb shape (ps.get i)
  have he:∀z:Z,
      ps.map(actualOldNumberDuhamelCoeff432 (A1:=A1 z)(A0:=A0 z) shape)=
      List.ofFn(fun i:Fin ps.length=>fun t=>c i z*(t:ℂ)^k i):=by
    intro z
    apply List.ext_get
    · simp
    · intro n hn hn'
      funext t
      simp [c,k,actualOldNumberDuhamelDegree432,actualOldNumberDuhamelMonomial432,mul_comm]
  simp_rw [he]
  exact actualOldDuhamelMonomialSimplex_measurable432 ps.length k c hc

section Dressed
variable (G H:PathMatrix F F)
variable (g:Z→∀i j,G.Path i j→ℂ)(h:Z→∀i j,H.Path i j→ℂ)
variable (hg:∀i j p,Measurable(fun z=>g z i j p))(hh:∀i j p,Measurable(fun z=>h z i j p))
variable (shapeG:∀i j,G.Path i j≃H.Path i j)

/-- Literal selected dressed scalar, conjugated true raw
rotation on LEFT and actual number-tail on RIGHT. -/
theorem actualOldBorelDressedReadWordCoeffMeasurable432
    (J:Matrix F F ℂ)(ps:List (ActualOldSameBareDuhamelPath432 A))
    (ads:Fin (ps.flatMap(fun p=>[p.outL,p.outR])).length→
      SignedSlot F×ActualOldNumberAdExpPath432 G)
    (tail:List (ActualOldNumberDuhamelPath432 G)):
    Measurable(fun z=>
      (actualOldSameBareDuhamelTerm432 (A1 z) (A0 z) shape J ps).1*
      (∏i:Fin (ps.flatMap(fun p=>[p.outL,p.outR])).length,
        actualOldNumberAdExpCoeff432 (A:=actualOldBorelDuhamelPathAt432 G g z)
          (ads i).1 ((ps.flatMap(fun p=>[p.outL,p.outR])).get i) (ads i).2 1)*
      actualRotationSimplex (tail.map(actualOldNumberDuhamelCoeff432
        (A1:=actualOldBorelDuhamelPathAt432 G g z)
        (A0:=actualOldBorelDuhamelPathAt432 H h z) shapeG)) 1):=
  ((actualOldBorelRotationWordMeasurable432 A B a b ha hb shape J ps).mul
    (Finset.measurable_prod _ (fun i _=>actualOldBorelNumberAdExpMeasurable432
      G g hg _ _ (ads i).2))).mul
    (actualOldBorelNumberWordMeasurable432 G H g h hg hh shapeG tail)

end Dressed
end
end Step17Source.Occupied.Marked

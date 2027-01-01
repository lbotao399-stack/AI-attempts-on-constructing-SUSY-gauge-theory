import ActualHalfDisjoinedCompletedSlab432
import ActualHalfDisjoinedCompletedMotion432

/-! Physical time-shift identity behind original Operators(21), on
the actual broad carrier. Since target time is the negative of old
Euclidean time, the left heat LOSES σ and the right gains σ.
No point row is assumed here. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex TargetReconstruction.Periodic
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def actualHalfReadWord (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (w : Word V) : H := by
  classical
  exact if h : HalfDisjoined w then read (.single ⟨w,h⟩ 1) else 0

theorem actualHalfReadWord_eq (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (w : HalfDisjoinedWord (V:=V)) :
    actualHalfReadWord read w.val=read (.single w 1) := by
  classical
  simp [actualHalfReadWord,w.2]

theorem actualHalfDenseRowsEq (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (dense : DenseRange read) (A B : H→L[ℂ] H)
    (h : ∀ w : HalfDisjoinedWord (V:=V),
      A (read (.single w 1))=B (read (.single w 1))) : A=B := by
  have hlin : A.toLinearMap.comp read=B.toLinearMap.comp read := by
    apply Finsupp.lhom_ext
    intro w c
    simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
    rw [←Finsupp.smul_single_one,map_smul,map_smul,map_smul,h w]
  ext x
  have hfun : (A : H→H)=B := dense.equalizer A.continuous B.continuous (by
    funext f
    exact LinearMap.congr_fun hlin f)
  exact congrFun hfun x

/-- Exact physical shifted word, not an analytic continuation.
The center shift is σ and the total tail displacement is unchanged. -/
theorem actualCenteredSlabShiftWord (v : V) (g : Test)
    (a c σ : Space) (w : Word V) :
    Point.move a ((v,shift σ g)::Point.move c (Point.move a w))=
      Point.move (a+σ) ((v,g)::Point.move (c-σ) (Point.move a w)) := by
  change (v,shift a (shift σ g))::Point.move a (Point.move c (Point.move a w))=
    (v,shift (a+σ) g)::Point.move (a+σ) (Point.move (c-σ) (Point.move a w))
  rw [←actualMoveAdd a c,←actualMoveAdd (a+σ) (c-σ)]
  have h : a+σ+(c-σ)=a+c := by abel
  rw [h]
  congr 1
  exact Prod.ext rfl (SchwartzMap.ext fun x=>by simp [shift_apply,sub_sub])

/-- The generic-looking vector read here is the literal actual
half-word read, including its validity predicate. Both row actions
must be the physical shifted append reads. This equality is obtained
on every such word, then on the actual completed dense carrier. -/
theorem actualCenteredSlabShiftOperator
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (dense : DenseRange read)
    (A B : H→L[ℂ] H) (v : V) (g : Test) (a c σ : Space)
    (hA : ∀ w : HalfDisjoinedWord (V:=V),
      A (read (.single w 1))=actualHalfReadWord read
        (Point.move a ((v,shift σ g)::Point.move c (Point.move a w.val))))
    (hB : ∀ w : HalfDisjoinedWord (V:=V),
      B (read (.single w 1))=actualHalfReadWord read
        (Point.move (a+σ) ((v,g)::Point.move (c-σ) (Point.move a w.val)))) : A=B := by
  apply actualHalfDenseRowsEq read dense A B
  intro w
  rw [hA,hB,actualCenteredSlabShiftWord]

/-- Literal physical composition of the narrow slab with the
two genuine completed positive heat factors, on every broad
word. The normalizing density and sign are those of the same read. -/
theorem actualHalfHeatSlabSandwichRead
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (T : ℝ≥0→H→L[ℂ] H) (B : H→L[ℂ] H) (row : V×Test) (c : Space)
    (admit : ∀ w,HalfDisjoined w→HalfDisjoined (row::Point.move c w))
    (hT : ∀ (t : ℝ≥0) (w : HalfDisjoinedWord (V:=V)),
      T t (read (.single w 1))=
        read (.single ⟨Point.move (actualEarlierVector t) w.val,
          actualHalfMove _ (actualEarlierVectorHalf t) w.2⟩ 1))
    (hB : ∀ w : HalfDisjoinedWord (V:=V), B (read (.single w 1))=
      read (.single ⟨row::Point.move c w.val,admit _ w.2⟩ 1))
    (s t : ℝ≥0) (w : HalfDisjoinedWord (V:=V)) :
    (T s*B*T t) (read (.single w 1))=
      actualHalfReadWord read (Point.move (actualEarlierVector s)
        (row::Point.move c (Point.move (actualEarlierVector t) w.val))) := by
  let wt : HalfDisjoinedWord (V:=V) :=
    ⟨Point.move (actualEarlierVector t) w.val,
      actualHalfMove _ (actualEarlierVectorHalf t) w.2⟩
  let wb : HalfDisjoinedWord (V:=V) := ⟨row::Point.move c wt.val,admit _ wt.2⟩
  let ws : HalfDisjoinedWord (V:=V) := ⟨Point.move (actualEarlierVector s) wb.val,
    actualHalfMove _ (actualEarlierVectorHalf s) wb.2⟩
  simp only [ContinuousLinearMap.mul_apply]
  rw [hT t w]
  change T s (B (read (.single wt 1)))=actualHalfReadWord read ws.val
  rw [hB wt]
  change T s (read (.single wb 1))=actualHalfReadWord read ws.val
  rw [hT s wb,actualHalfReadWord_eq read ws]


/-- Exact (21) on the target frame. Both B rows have already
been produced by the actual local narrow-slab theorem. The result
uses their true broad word read and the true completed heat; it
does not require a point-row or commutator hypothesis. -/
theorem actualTargetCenteredTimeShift
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (dense : DenseRange read) (T : ℝ≥0→H→L[ℂ] H) (B Bs : H→L[ℂ] H)
    (v : V) (g : Test) (e : ℝ≥0) (σ : ℝ) (hm : 0≤(e:ℝ)-σ)
    (hp : 0≤(e:ℝ)+σ)
    (hT : ∀ (t : ℝ≥0) (w : HalfDisjoinedWord (V:=V)),
      T t (read (.single w 1))=
        read (.single ⟨Point.move (actualEarlierVector t) w.val,
          actualHalfMove _ (actualEarlierVectorHalf t) w.2⟩ 1))
    (admit : ∀ w,HalfDisjoined w→HalfDisjoined
      (narrowSlabRow e v g::back (2*(e:ℝ)) w))
    (admits : ∀ w,HalfDisjoined w→HalfDisjoined
      (narrowSlabRow e v (shift (σ • e₃) g)::back (2*(e:ℝ)) w))
    (hB : ∀ w : HalfDisjoinedWord (V:=V), B (read (.single w 1))=
      read (.single ⟨narrowSlabRow e v g::back (2*(e:ℝ)) w.val,admit _ w.2⟩ 1))
    (hBs : ∀ w : HalfDisjoinedWord (V:=V), Bs (read (.single w 1))=
      read (.single ⟨narrowSlabRow e v (shift (σ • e₃) g)::back (2*(e:ℝ)) w.val,admits _ w.2⟩ 1)) :
    T e*Bs*T e=T ⟨(e:ℝ)-σ,hm⟩*B*T ⟨(e:ℝ)+σ,hp⟩ := by
  apply actualHalfDenseRowsEq read dense
  intro w
  let a : Space := -(e:ℝ) • e₃
  let c : Space := -(2*(e:ℝ)) • e₃
  have hs := actualHalfHeatSlabSandwichRead read T Bs
    (narrowSlabRow e v (shift (σ • e₃) g)) c admits hT hBs e e w
  have h := actualHalfHeatSlabSandwichRead read T B
    (narrowSlabRow e v g) c admit hT hB ⟨(e:ℝ)-σ,hm⟩ ⟨(e:ℝ)+σ,hp⟩ w
  rw [hs,h]
  congr 1
  change (v,shift a (shift a (shift (σ • e₃) g)))::Point.move a (Point.move c (Point.move a w.val))=
    (v,shift (-((e:ℝ)-σ) • e₃) (shift a g))::
      Point.move (-((e:ℝ)-σ) • e₃) (Point.move c (Point.move (-((e:ℝ)+σ) • e₃) w.val))
  rw [←actualMoveAdd a c,←actualMoveAdd (a+c) a,
    ←actualMoveAdd (-((e:ℝ)-σ) • e₃) c,
    ←actualMoveAdd (-((e:ℝ)-σ) • e₃+c) (-((e:ℝ)+σ) • e₃)]
  have htail : a+c+a=(-((e:ℝ)-σ) • e₃)+c+(-((e:ℝ)+σ) • e₃) := by
    simp only [a,c,←add_smul]
    congr 1 <;> ring
  rw [htail]
  congr 1
  apply Prod.ext rfl
  ext x
  simp only [shift_apply]
  congr 1
  dsimp [a]
  module


/-- Exact compatibility of different centered slab widths,
at a common actual profile. The width-e row is padded on BOTH
ends by 2(f-e) because its sharp row has heat distance 2e.
This identity precedes the continuous density uniqueness step. -/
theorem actualTargetDifferentSlabWidths
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (dense : DenseRange read) (T : ℝ≥0→H→L[ℂ] H)
    (addT : ∀ s t,T (s+t)=T s*T t)
    (Be Bf : H→L[ℂ] H) (v : V) (g : Test) (e f : ℝ≥0) (hef : e≤f)
    (hT : ∀ (t : ℝ≥0) (w : HalfDisjoinedWord (V:=V)),
      T t (read (.single w 1))=
        read (.single ⟨Point.move (actualEarlierVector t) w.val,
          actualHalfMove _ (actualEarlierVectorHalf t) w.2⟩ 1))
    (admit : ∀ w,HalfDisjoined w→HalfDisjoined
      (narrowSlabRow e v g::back (2*(e:ℝ)) w))
    (admitf : ∀ w,HalfDisjoined w→HalfDisjoined
      (narrowSlabRow f v g::back (2*(f:ℝ)) w))
    (hBe : ∀ w : HalfDisjoinedWord (V:=V), Be (read (.single w 1))=
      read (.single ⟨narrowSlabRow e v g::back (2*(e:ℝ)) w.val,admit _ w.2⟩ 1))
    (hBf : ∀ w : HalfDisjoinedWord (V:=V), Bf (read (.single w 1))=
      read (.single ⟨narrowSlabRow f v g::back (2*(f:ℝ)) w.val,admitf _ w.2⟩ 1)) :
    T (2*(f-e))*(T e*Be*T e)*T (2*(f-e))=T f*Bf*T f := by
  let p : ℝ≥0 := 2*(f-e)+e
  have hp : (p:ℝ)=2*(f:ℝ)-(e:ℝ) := by
    dsimp [p]
    rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub hef]
    norm_num
    <;> ring
  have hpad : T (2*(f-e))*(T e*Be*T e)*T (2*(f-e))=T p*Be*T p := by
    dsimp [p]
    rw [addT,add_comm (2*(f-e)) e,addT]
    simp only [mul_assoc]
  rw [hpad]
  apply actualHalfDenseRowsEq read dense
  intro w
  have he := actualHalfHeatSlabSandwichRead read T Be
    (narrowSlabRow e v g) (-(2*(e:ℝ)) • e₃) admit hT hBe p p w
  have hf := actualHalfHeatSlabSandwichRead read T Bf
    (narrowSlabRow f v g) (-(2*(f:ℝ)) • e₃) admitf hT hBf f f w
  rw [he,hf]
  congr 1
  change (v,shift (-(p:ℝ) • e₃) (shift (-(e:ℝ) • e₃) g))::
    Point.move (-(p:ℝ) • e₃) (Point.move (-(2*(e:ℝ)) • e₃) (Point.move (-(p:ℝ) • e₃) w.val))=
    (v,shift (-(f:ℝ) • e₃) (shift (-(f:ℝ) • e₃) g))::
    Point.move (-(f:ℝ) • e₃) (Point.move (-(2*(f:ℝ)) • e₃) (Point.move (-(f:ℝ) • e₃) w.val))
  rw [←actualMoveAdd,←actualMoveAdd,←actualMoveAdd,←actualMoveAdd]
  have ht : -(p:ℝ) • e₃+(-(2*(e:ℝ)) • e₃)+(-(p:ℝ) • e₃)=
      -(f:ℝ) • e₃+(-(2*(f:ℝ)) • e₃)+(-(f:ℝ) • e₃) := by
    simp only [←add_smul]
    congr 1
    rw [hp]
    ring
  rw [ht]
  congr 1
  apply Prod.ext rfl
  ext x
  simp only [shift_apply]
  congr 1
  rw [hp]
  module


end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCenteredSlabShiftWord
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCenteredSlabShiftOperator

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfHeatSlabSandwichRead

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTargetCenteredTimeShift

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTargetDifferentSlabWidths

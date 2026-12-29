import XuGap.ActualCommonRNPhysicalPrimitive
noncomputable section
open Set MeasureTheory
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (base:ℕ→H) (B:ℕ→H→L[ℂ]H)

def actualRNPrimitiveWord : List ℕ→ℕ→H
  | [],i=>base i
  | b::l,i=>B b (actualRNPrimitiveWord l i)

def actualRNPrimitiveRoster (n:ℕ):H:=
  match Encodable.decode (α:=List ℕ×ℕ) n with
  | none=>base 0
  | some (l,i)=>actualRNPrimitiveWord base B l i

theorem actualRNPrimitiveRoster_code (l:List ℕ) (i:ℕ):
    actualRNPrimitiveRoster base B (Encodable.encode (l,i))=actualRNPrimitiveWord base B l i:=by
  simp [actualRNPrimitiveRoster,Encodable.encodek]

def actualRNPrimitiveRoster_step (b n:ℕ):ℕ:=
  match Encodable.decode (α:=List ℕ×ℕ) n with
  | none=>Encodable.encode ([b],(0:ℕ))
  | some (l,i)=>Encodable.encode (b::l,i)

theorem actualRNPrimitiveRoster_step_read (b n:ℕ):
    actualRNPrimitiveRoster base B (actualRNPrimitiveRoster_step b n)=
      B b (actualRNPrimitiveRoster base B n):=by
  cases h:Encodable.decode (α:=List ℕ×ℕ) n with
  | none=>
    rw [actualRNPrimitiveRoster_step,h,actualRNPrimitiveRoster_code]
    unfold actualRNPrimitiveRoster
    rw [h]
    rfl
  | some u=>
    obtain ⟨l,i⟩:=u
    rw [actualRNPrimitiveRoster_step,h,actualRNPrimitiveRoster_code]
    unfold actualRNPrimitiveRoster
    rw [h]
    rfl

/-- The original word roster remains total after adjoining the
literal countable primitive images (including cut, point and charge).
No vector from an unrelated fiber is inserted. -/
theorem actualRNPrimitiveRoster_dense
    (hbase:Dense (↑(Submodule.span ℂ (range base)):Set H)):
    Dense (↑(Submodule.span ℂ (range (actualRNPrimitiveRoster base B))):Set H):=by
  apply hbase.mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Encodable.encode (([]:List ℕ),i),by rw [actualRNPrimitiveRoster_code];rfl⟩

#print axioms XuGap.actualRNPrimitiveRoster_step_read
#print axioms XuGap.actualRNPrimitiveRoster_dense
end XuGap

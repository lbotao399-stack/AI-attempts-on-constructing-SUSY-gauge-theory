import XuGap.ActualCommonRNPrimitiveRoster
noncomputable section
namespace XuGap
theorem actualRNPrimitiveRoster_zero {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (base:ℕ→H) (B:ℕ→H→L[ℂ]H):actualRNPrimitiveRoster base B 0=base 0:=by
  have he:Encodable.encode (([]:List ℕ),(0:ℕ))=0:=by rw [Encodable.encode_prod_val,Encodable.encode_list_nil];rfl
  rw [←he,actualRNPrimitiveRoster_code]
  rfl
#print axioms XuGap.actualRNPrimitiveRoster_zero
end XuGap

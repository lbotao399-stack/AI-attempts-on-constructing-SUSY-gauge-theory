import ActualFlagshipBareP3DirectionalDerivative432

/-! Countable prior C3 exact directional polynomial. The four
absolute scalar coefficient series are supplied by the actual
generated prior cover and true finite plaquette reads, not a
separate derivative assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {N:ℕ+}

def actualPriorC3LeadingRecord432
    (r:ActualOrdinaryClassicalC3Record N)(A:FirstStationaryPotential N):ℝ:=
  ∑ c:Fin 3→Fin 3,
    (r.coeff*r.tint c)*actualClassicalC3LinearSlot r A 0 (c 0)*
      actualClassicalC3LinearSlot r A 1 (c 1)*actualClassicalC3LinearSlot r A 2 (c 2)

def actualPriorC3ForceRecord432
    (r:ActualOrdinaryClassicalC3Record N)(A H:FirstStationaryPotential N):ℝ:=
  ∑ c:Fin 3→Fin 3,
    let a0:=actualClassicalC3LinearSlot r A 0 (c 0)
    let a1:=actualClassicalC3LinearSlot r A 1 (c 1)
    let a2:=actualClassicalC3LinearSlot r A 2 (c 2)
    let h0:=actualClassicalC3LinearSlot r H 0 (c 0)
    let h1:=actualClassicalC3LinearSlot r H 1 (c 1)
    let h2:=actualClassicalC3LinearSlot r H 2 (c 2)
    (r.coeff*r.tint c)*(h0*a1*a2+a0*h1*a2+a0*a1*h2)

theorem actualPriorC3RecordPolynomial432
    (r:ActualOrdinaryClassicalC3Record N)(A H:FirstStationaryPotential N)(t:ℝ):
    actualPriorC3LeadingRecord432 r (A+t • H)=
      actualPriorC3LeadingRecord432 r A+t*actualPriorC3ForceRecord432 r A H+
      t^2*actualPriorC3ForceRecord432 r H A+t^3*actualPriorC3LeadingRecord432 r H:=by
  unfold actualPriorC3LeadingRecord432 actualPriorC3ForceRecord432
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [actualOrdinaryClassicalC3Record_expand r A H t c]
  ring

theorem actualPriorC3CompletePolynomial432 {Key:Type}
    (record:Key→ActualOrdinaryClassicalC3Record N)(A H:FirstStationaryPotential N)
    (hA:Summable (fun p=>actualPriorC3LeadingRecord432 (record p) A))
    (hH:Summable (fun p=>actualPriorC3LeadingRecord432 (record p) H))
    (hAH:Summable (fun p=>actualPriorC3ForceRecord432 (record p) A H))
    (hHA:Summable (fun p=>actualPriorC3ForceRecord432 (record p) H A))(t:ℝ):
    actualOrdinaryClassicalC3LeadingComplete432 record (A+t • H)=
      actualOrdinaryClassicalC3LeadingComplete432 record A+
      t*actualOrdinaryClassicalC3ForceComplete record A H+
      t^2*actualOrdinaryClassicalC3ForceComplete record H A+
      t^3*actualOrdinaryClassicalC3LeadingComplete432 record H:=by
  change (∑' p,actualPriorC3LeadingRecord432 (record p) (A+t • H))=
    (∑' p,actualPriorC3LeadingRecord432 (record p) A)+
      t*(∑' p,actualPriorC3ForceRecord432 (record p) A H)+
      t^2*(∑' p,actualPriorC3ForceRecord432 (record p) H A)+
      t^3*(∑' p,actualPriorC3LeadingRecord432 (record p) H)
  simp_rw [actualPriorC3RecordPolynomial432]
  rw [tsum_add ((hA.add (hAH.mul_left t)).add (hHA.mul_left (t^2))) (hH.mul_left (t^3)),
    tsum_add (hA.add (hAH.mul_left t)) (hHA.mul_left (t^2)),
    tsum_add hA (hAH.mul_left t)]
  simp only [tsum_mul_left]

end Step17Source.Occupied.Marked

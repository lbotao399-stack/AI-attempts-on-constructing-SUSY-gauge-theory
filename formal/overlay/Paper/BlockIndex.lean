import Paper.Fluctuation
import Paper.SchurIndex
import Paper.CellContact

/-! # The quadratic output field for the actual signed average

The hypotheses are the regularity of the background and the
fluctuation control of Step 7. The latter gives an invertible K,
even when the overlap itself has a kernel. -/

namespace Paper.Split
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (b : ℕ) (cut : Lattice N) (U : GaugeField N)
variable {S : Set (GaugeField N)} {c A r : ℝ}

private lemma dual (h : Regular U) :
    (gluinoForm b cut U)ᵀ * onSpin chargeConj = onSpin chargeConj * gluinoForm b cut U := by
  rw [gluinoForm,Majorana.transpose,transpose_add,transpose_mul,transpose_transpose,
    add_mul,mul_add,overlap_transpose cut U h,mul_assoc,← Majorana.spin,← mul_assoc,
    ← Majorana.transpose_spin,mul_assoc]

private lemma hermitian (h : Regular U) :
    star (gluinoForm b cut U) * onSpin gammaFive = onSpin gammaFive * gluinoForm b cut U := by
  have a : star (onSpin (N:=N) gammaFive) = onSpin gammaFive := five_hermitian
  have t : star (onSpin gammaFive * overlap cut U)=onSpin gammaFive * overlap cut U := by
    have e : onSpin gammaFive*overlap cut U=onSpin gammaFive-chiralGenerator cut U := by
      rw [chiralGenerator,mul_sub,mul_one,sub_sub_cancel]
    rw [e,star_sub,a]
    exact congrArg (fun X : FieldOp N => onSpin gammaFive-X) (generator_hermitian cut U h)
  rw [star_mul,a] at t
  rw [gluinoForm,star_add,star_mul,star_star,add_mul,mul_add,t,Majorana.transpose,
    mul_assoc,← Majorana.spin,← mul_assoc,← Majorana.transpose_spin,mul_assoc]

/-- The contact in the output Ginsparg–Wilson relation and in the
axial trace is fixed by the signed cell average. -/
theorem identities (h : Regular U) (f : Controlled S (gluinoForm b cut) c A r) (m : U ∈ S) :
    let C := onSpin (N:=N) chargeConj
    let G := onSpin (N:=N) gammaFive
    let Q := gluinoAverage b cut U
    let X := (gluinoForm b cut U)⁻¹*Qᵀ
    let L := 1-Q*X
    Lᵀ*C=C*L ∧ star L*G=G*L ∧
    G*L+L*G=2 • (L*G*(1+Q*Qᵀ)*L) ∧
    trace (G*(1-(1+Q*Qᵀ)*L))=latticeIndex cut U ∧
    (∀ z, overlap cut U *ᵥ z=0 → L *ᵥ (Q *ᵥ z)=0 ∧ X *ᵥ (Q *ᵥ z)=z) ∧
    (∀ y, L *ᵥ y=0 → overlap cut U *ᵥ (X *ᵥ y)=0 ∧ Q *ᵥ (X *ᵥ y)=y) := by
  intro C G Q X L
  let K := gluinoForm b cut U
  have e : K=overlap cut U+Qᵀ*Q := by unfold K gluinoForm Q; rw [Majorana.transpose]
  have v : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp (f.propagator U m).1
  have k := dual b cut U h
  have g : Gᵀ*C=C*G := by unfold G C; rw [spin_transpose,five_transpose,five_comm]
  have q : Q*G=G*Q := (Majorana.spin b cut U gammaFive).symm
  have qt : Qᵀ*G=G*Qᵀ := (Majorana.transpose_spin b cut U gammaFive).symm
  have gw : G*overlap cut U+overlap cut U*G = 2 • (overlap cut U*G*1*overlap cut U) := by
    rw [mul_one]
    exact (step02 cut U h).2.2.2.1
  obtain ⟨l,t⟩ := symmetries Q K C G C G v k (Majorana.spin b cut U chargeConj).symm
    (Majorana.transpose_spin b cut U chargeConj).symm (hermitian b cut U h) q qt
    (Majorana.transpose b cut U)
  refine ⟨l,t,?_,?_,modes _ Q K e v⟩
  · simpa only [mul_one] using chiral _ Q K G 1 G e v q qt gw
  · have z := index C _ G K Q 1 G field_unit v (overlap_transpose cut U h) k g
      (by rw [transpose_one,one_mul,mul_one]) (by rw [one_mul,mul_one]) gw e q
    simpa only [latticeIndex,chiralGenerator,one_mul,mul_one] using z

/-- In the orientation of the target, the fluctuating factor is positive
and the output factor contains every possible zero. -/
theorem integrate (hc : 0<c) (h : Regular U) (f : Controlled S (gluinoForm b cut) c A r)
    (m : U ∈ S) :
    let C := onSpin (N:=N) chargeConj
    let Q := gluinoAverage b cut U
    let K := gluinoForm b cut U
    let L := 1-Q*(K⁻¹*Qᵀ)
    0 < berezin (gaussian (C*K))/massIntegral N ∧
    berezin (gaussian (C*overlap cut U))/massIntegral N =
      (berezin (gaussian (C*K))/massIntegral N)*(berezin (gaussian (C*L))/massIntegral N) ∧
    ∀ O : Grass (Component N), berezinOn (gaussianOn (joint C K C Q) * subst right O) /
      berezinOn (gaussianOn (fromBlocks C 0 0 C)) =
      (berezin (gaussian (C*K))/massIntegral N) * (berezin (gaussian (C*L) * O)/massIntegral N) := by
  intro C Q K L
  have e : K=overlap cut U+Qᵀ*Q := by unfold K gluinoForm Q; rw [Majorana.transpose]
  have v : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp (f.propagator U m).1
  have k := dual b cut U h
  have q : Q*C=C*Q := (Majorana.spin b cut U chargeConj).symm
  refine ⟨?_,factor _ _ _ _ _ field_unit charge_transpose field_unit charge_transpose e k q v,
    observable _ _ _ _ field_unit charge_transpose field_unit charge_transpose k q v⟩
  unfold C
  rw [Majorana.normalize]
  exact (Majorana.fluctuation b cut U hc h (f.gap U m)).2.1

end
end Paper.Split

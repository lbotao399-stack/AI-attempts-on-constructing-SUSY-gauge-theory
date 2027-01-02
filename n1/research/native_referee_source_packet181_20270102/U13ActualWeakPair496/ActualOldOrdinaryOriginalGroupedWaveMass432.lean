import ActualOldOrdinaryOriginalGroupedWave432
import ActualOldOrdinaryOriginalGroupedProductPathMass432
import ActualOldOrdinaryOriginalBlockProductMass432
/-! Exact active wave factor on an original paired path bank,
with same original grouped shape and one true reserve for the
flat canonical path. Complete positive row/column price. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1200000
variable {I J Read:Type}

theorem actualOldOrdinaryOriginalGroupedWavePathMass432(N:ℕ)
    (A F F1:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(z:ℂ)(hz:‖z‖≤1)
    (rF:ActualOldOrdinaryOriginalPathReserve432 a F F1)
    (hFlat:actualOldOrdinaryOriginalFlatPathScalar432 F)(i:I)(j:J)(p:A.Path i j)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N (A.scale (Complex.exp (z/2))) F h.equiv site U readF a
    D.pricedEntry i j p c e≤ENNReal.ofReal (Real.exp (1/2))*G.pricedEntry i j p c e+
      ENNReal.ofReal ‖z‖*actualOldOrdinaryOriginalPricedBlock432 F1 i j (rF.equiv i j (h.equiv i j p)):=by
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a
  let D:=actualOldOrdinaryOriginalGroupedEnd432 N (A.scale (Complex.exp (z/2))) F h.equiv site U readF a
  let Fp:=h.equiv i j p
  obtain ⟨b,hb⟩:=hFlat i j Fp
  let n:=actualOldOrdinaryReserveLiftLength432 (A.lift i j p)
  let w:=A.weight i j p
  let B:=actualOldOrdinaryOriginalBlockNorm432 (F.coeff i j Fp)
  have hw:0≤w:=A.weight_nonneg _ _ _
  have hB:0≤B:=actualOldOrdinaryOriginalBlockNormNonneg432 _
  have hb0:‖b‖≤B:=actualOldOrdinaryOriginalFlatScalarBlockCap432 _ b hb
  have he:=actualOldOrdinaryOriginalGroupedWaveEntry432 N A F h.equiv site U readF a z hz i j p b hb c e
  have hE:‖D.coeff i j p c e‖≤Real.exp (1/2)*‖G.coeff i j p c e‖+‖z‖*B:=
    he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb0 (norm_nonneg _)))
  have hLen:((canonicalRoute (A.lift i j p)).length:ℝ)=n:=by
    unfold n actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
    rw [canonicalRoute_length]
  dsimp only []
  change ENNReal.ofReal (‖D.coeff i j p c e‖*(w*Real.exp (a*(canonicalRoute (A.lift i j p)).length)))≤_
  rw [hLen]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hE (by positivity))).trans ?_
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity),mul_assoc,mul_assoc,
    ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul (norm_nonneg _)]
  have hg:ENNReal.ofReal (‖G.coeff i j p c e‖*(w*Real.exp (a*n)))=G.pricedEntry i j p c e:=by
    unfold ActualCountableColorPath.pricedEntry
    change _=ENNReal.ofReal (‖G.coeff i j p c e‖*(w*Real.exp (a*(canonicalRoute (A.lift i j p)).length)))
    rw [hLen]
  rw [←ENNReal.ofReal_mul (norm_nonneg (G.coeff i j p c e))]
  rw [hg]
  apply add_le_add le_rfl
  rw [ENNReal.ofReal_mul (norm_nonneg z)]
  apply mul_le_mul_left'
  have hF:=actualOldOrdinaryOriginalReserveBlockWeight432 rF i j Fp
  rw [←h.weight_eq,←h.lift_eq] at hF
  exact ENNReal.ofReal_le_ofReal hF

theorem actualOldOrdinaryOriginalGroupedWaveComplete432(N:ℕ)
    (A F F1:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(z:ℂ)(hz:‖z‖≤1)
    (rF:ActualOldOrdinaryOriginalPathReserve432 a F F1)(hFlat:actualOldOrdinaryOriginalFlatPathScalar432 F)
    (x f:ℝ≥0∞)
    (hX:let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a
      (∀i c,G.positiveRowMass i c≤x)∧(∀j e,G.positiveColumnMass j e≤x))
    (hF:(∀i c,F1.positiveRowMass i c≤f)∧(∀j e,F1.positiveColumnMass j e≤f))
    (i:I)(j:J)(c e:Fin 3):
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N (A.scale (Complex.exp (z/2))) F h.equiv site U readF a
    let C:=ENNReal.ofReal (Real.exp (1/2))*x+3*ENNReal.ofReal ‖z‖*(3*f)
    D.positiveRowMass i c≤C ∧ D.positiveColumnMass j e≤C:=by
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a
  let D:=actualOldOrdinaryOriginalGroupedEnd432 N (A.scale (Complex.exp (z/2))) F h.equiv site U readF a
  let C0:=ENNReal.ofReal ‖z‖
  let W:=ENNReal.ofReal (Real.exp (1/2))
  let P i j (p:A.Path i j):=actualOldOrdinaryOriginalPricedBlock432 F1 i j (rF.equiv i j (h.equiv i j p))
  have hR i:∑'j:J,∑'p:A.Path i j,P i j p≤3*f:=actualOldOrdinaryOriginalBlockRowReindex432 A F1 (fun i j=>(h.equiv i j).trans (rF.equiv i j)) f hF.1 i
  have hC j:∑'i:I,∑'p:A.Path i j,P i j p≤3*f:=actualOldOrdinaryOriginalBlockColumnReindex432 A F1 (fun i j=>(h.equiv i j).trans (rF.equiv i j)) f hF.2 j
  have hpoint i j (p:A.Path i j) c e:D.pricedEntry i j p c e≤W*G.pricedEntry i j p c e+C0*P i j p:=
    actualOldOrdinaryOriginalGroupedWavePathMass432 N A F F1 h site U readF a z hz rF hFlat i j p c e
  constructor
  · change (∑'j:J,∑'e:Fin 3,∑'p:A.Path i j,D.pricedEntry i j p c e)≤_
    refine (ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun e=>ENNReal.tsum_le_tsum (fun p=>hpoint i j p c e)))).trans ?_
    simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left]
    change W*G.positiveRowMass i c+C0*(∑'j:J,∑'e:Fin 3,∑'p:A.Path i j,P i j p)≤_
    have hc:C0*(∑'j:J,∑'e:Fin 3,∑'p:A.Path i j,P i j p)=(3*C0)*(∑'j:J,∑'p:A.Path i j,P i j p):=by
      simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,ENNReal.tsum_mul_left,mul_assoc] <;> ac_rfl
    rw [hc]
    exact add_le_add (mul_le_mul_left' (hX.1 i c) W) (mul_le_mul_left' (hR i) _)
  · change (∑'i:I,∑'c:Fin 3,∑'p:A.Path i j,D.pricedEntry i j p c e)≤_
    refine (ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>ENNReal.tsum_le_tsum (fun p=>hpoint i j p c e)))).trans ?_
    simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left]
    change W*G.positiveColumnMass j e+C0*(∑'i:I,∑'c:Fin 3,∑'p:A.Path i j,P i j p)≤_
    have hc:C0*(∑'i:I,∑'c:Fin 3,∑'p:A.Path i j,P i j p)=(3*C0)*(∑'i:I,∑'p:A.Path i j,P i j p):=by
      simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,ENNReal.tsum_mul_left,mul_assoc] <;> ac_rfl
    rw [hc]
    exact add_le_add (mul_le_mul_left' (hX.2 j e) W) (mul_le_mul_left' (hC j) _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedWavePathMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedWaveComplete432

import ActualOldFiniteFourierGeometricMoments432

/-! Actual before-L physical Fourier coefficient cap conversion
to finite physical registered row/column moments. One actual color
count and finite type count; mixed residue count L^4 exactly once.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

def actualOldGeometricRootCap432(η:ℝ):ℝ:=(2/(1-Real.exp (-η)))^4

theorem actualOldSameFourierRowMomentCap432{A B:Type}[Fintype B]
    (F:FlatSymbol A B)(η K:ℝ)(hη:0<η)(hK:0≤K)
    (h:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (R:ℕ)(a:A):
    actualOldSameLevelFourierRowMoment432 F R a≤
      3*(Fintype.card B:ℝ)*K*actualOldGeometricRootCap432 η:=by
  unfold actualOldSameLevelFourierRowMoment432 actualOldGeometricRootCap432
  calc
    _≤3*(∑u:Fin 4→Fin (2*R+1),∑b:B,K*Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun b _=>h _ _ _))) (by norm_num)
    _=3*(Fintype.card B:ℝ)*K*(∑u:Fin 4→Fin (2*R+1),Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=by
      simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left (actualOldFourDimLiftGeom432 R η hη) (by positivity)

theorem actualOldSameFourierColMomentCap432{A B:Type}[Fintype A]
    (F:FlatSymbol A B)(η K:ℝ)(hη:0<η)(hK:0≤K)
    (h:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (R:ℕ)(b:B):
    actualOldSameLevelFourierColMoment432 F R b≤
      3*(Fintype.card A:ℝ)*K*actualOldGeometricRootCap432 η:=by
  unfold actualOldSameLevelFourierColMoment432 actualOldGeometricRootCap432
  calc
    _≤3*(∑u:Fin 4→Fin (2*R+1),∑a:A,K*Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun a _=>h _ _ _))) (by norm_num)
    _=3*(Fintype.card A:ℝ)*K*(∑u:Fin 4→Fin (2*R+1),Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=by
      simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left (actualOldFourDimLiftGeom432 R η hη) (by positivity)

theorem actualOldWeightedEllMomentCap432(F:FlatSymbol HistTwo HistTwo)
    (η K rsel:ℝ)(hη:0<η)(hK:0≤K)(hrsel:0<rsel)(hsmall:rsel⁻¹≤η/2)
    (h:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (R:ℕ)(a:HistTwo):
    3*(∑u:Fin 4→Fin (2*R+1),∑b:HistTwo,
      |actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b|*
        Real.exp (((canonicalRoute (boundedLiftVector R u)).length:ℝ)/rsel))≤
      3*(Fintype.card HistTwo:ℝ)*K*actualOldGeometricRootCap432 (η/2):=by
  have hp:∀z b,|actualPhysicalFourierCoefficient F z a b|*
      Real.exp (((canonicalRoute z).length:ℝ)/rsel)≤
      K*Real.exp (-(η/2)*((canonicalRoute z).length:ℝ)):=by
    intro z b
    calc
      _≤K*Real.exp (-η*((canonicalRoute z).length:ℝ))*
          Real.exp (((canonicalRoute z).length:ℝ)/rsel):=
        mul_le_mul_of_nonneg_right (h z a b) (Real.exp_nonneg _)
      _=K*Real.exp (-η*((canonicalRoute z).length:ℝ)+((canonicalRoute z).length:ℝ)*rsel⁻¹):=by
        rw [mul_assoc,←Real.exp_add,div_eq_mul_inv]
      _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left hsmall (show (0:ℝ)≤(canonicalRoute z).length by positivity)])) hK
  calc
    _≤3*(∑u:Fin 4→Fin (2*R+1),∑b:HistTwo,K*Real.exp (-(η/2)*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun b _=>hp _ _))) (by norm_num)
    _=3*(Fintype.card HistTwo:ℝ)*K*(∑u:Fin 4→Fin (2*R+1),
      Real.exp (-(η/2)*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=by
      simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left (actualOldFourDimLiftGeom432 R (η/2) (by positivity)) (by positivity)

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)

theorem actualOldMixedFourierRowMomentCap432(η K:ℝ)(hη:0<η)(hK:0≤K)
    (h:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (R:ℕ)(a:HistDoubledTwo)(r:MidResidue step.L):
    3*(∑u:Fin 4→Fin (2*R+1),∑b:HistDoubledTwo,
      actualOldMixedCoeffWeight432 S step row r (boundedLiftVector R u) a b)≤
      3*(Fintype.card HistDoubledTwo:ℝ)*K/(step.L:ℝ)^2*actualOldGeometricRootCap432 η:=by
  calc
    _≤3*(∑u:Fin 4→Fin (2*R+1),∑b:HistDoubledTwo,
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun b _=>h _ _ _ _))) (by norm_num)
    _=3*(Fintype.card HistDoubledTwo:ℝ)*K/(step.L:ℝ)^2*
      (∑u:Fin 4→Fin (2*R+1),Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=by
      simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
      ring
    _≤_:=mul_le_mul_of_nonneg_left (actualOldFourDimLiftGeom432 R η hη) (by positivity)

theorem actualOldMixedFourierColMomentCap432(η K:ℝ)(hη:0<η)(hK:0≤K)
    (h:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (R:ℕ)(b:HistDoubledTwo):
    3*(∑u:Fin 4→Fin (2*R+1),∑a:HistDoubledTwo,∑r:MidResidue step.L,
      actualOldMixedCoeffWeight432 S step row r (boundedLiftVector R u) a b)≤
      3*(Fintype.card HistDoubledTwo:ℝ)*K*(step.L:ℝ)^2*actualOldGeometricRootCap432 η:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  calc
    _≤3*(∑u:Fin 4→Fin (2*R+1),∑a:HistDoubledTwo,∑r:MidResidue step.L,
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun a _=>
      Finset.sum_le_sum (fun r _=>h _ _ _ _)))) (by norm_num)
    _=3*(Fintype.card HistDoubledTwo:ℝ)*K*(step.L:ℝ)^2*
      (∑u:Fin 4→Fin (2*R+1),Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))):=by
      simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,MidResidue,Fintype.card_pi]
      field_simp [hL.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left (actualOldFourDimLiftGeom432 R η hη) (by positivity)
end
end Step17Source.Occupied.Marked

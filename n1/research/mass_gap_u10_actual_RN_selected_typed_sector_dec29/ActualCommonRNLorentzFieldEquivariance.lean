import XuGap.ActualCommonRNLorentzGraphBound
import XuGap.ActualCommonRNFieldRegister
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A:LorentzAction S L)
  (C D:ActualRNFullFieldRegister S.resolution)

/-- The original finite-input Lorentz covariance receiver suffices;
actual graph bounds of both fields and the same Lorentz action extend
that identity to all smooth vectors. -/
theorem actualRNFieldRegister_lorentz (g:L)
    (hBand:∀ k (v:H),A.transform g (C.act ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)=
      D.act (A.transform g ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩))
    (v:S.resolution.smooth):A.transform g (C.act v)=D.act (A.transform g v):=by
  obtain ⟨K,hK,hLip⟩:=A.bounded g
  let W:=actualRNLorentzCore A g
  let s:=max (C.M 4+2) (D.M 2+4)
  let cost:=2*(1+K)^2*(2*C.L 4)+2*D.L 2*(2*(1+K)^(D.M 2+2))
  have hCost:0≤cost:=by
    dsimp [cost]
    exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (C.Lnonneg 4)))
      (mul_nonneg (mul_nonneg (by norm_num) (D.Lnonneg 2)) (by positivity))
  have hZero:W*C.act-D.act*W=0:=by
    apply actualRNGraphLaw_zero S.resolution _ s cost hCost
    · intro u
      change S.resolution.pieces.p 2 (W (C.act u)-D.act (W u))≤_
      have h1:=(actualRNLorentzCore_graphBound A g hK hLip 2 (C.act u)).trans
        (mul_le_mul_of_nonneg_left (C.bound 4 u) (by positivity))
      have h2:=(D.bound 2 (W u)).trans (mul_le_mul_of_nonneg_left
        (actualRNLorentzCore_graphBound A g hK hLip (D.M 2+2) u) (mul_nonneg (by norm_num) (D.Lnonneg 2)))
      have mono (r:ℕ) (hr:r≤s):S.resolution.pieces.p r u≤S.resolution.pieces.p s u:=by
        apply S.resolution.pieces.least
        intro k
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (Nat.cast_nonneg k):1≤1+(k:ℝ)) hr) (norm_nonneg _)).trans (S.resolution.pieces.dom s k u)
      refine (map_sub_le_add _ _ _).trans ?_
      have e1:=h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mono (C.M 4+2) (Nat.le_max_left _ _)) (mul_nonneg (by norm_num) (C.Lnonneg 4))) (by positivity))
      have e2:=h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mono (D.M 2+4) (Nat.le_max_right _ _)) (by positivity)) (mul_nonneg (by norm_num) (D.Lnonneg 2)))
      exact (add_le_add e1 e2).trans_eq (by dsimp [cost];ring)
    · intro k x
      change W (C.act ⟨S.resolution.band k x,S.resolution.band_smooth k x⟩)-D.act (W ⟨S.resolution.band k x,S.resolution.band_smooth k x⟩)=0
      exact sub_eq_zero.mpr (hBand k x)
  exact congrArg (fun T:Module.End ℂ S.resolution.smooth=>T v) (sub_eq_zero.mp hZero)

#print axioms XuGap.actualRNFieldRegister_lorentz
end XuGap

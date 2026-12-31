import OriginalActualGeneratedComponentIntegrated851
import OriginalActualChosenRescaledMandatoryRootPrice851
import Mathlib.Tactic

/-! The actual complete physical compulsory roster, same held argument z,
with a single flag reserve charged per original seed label. No separate
Gaussian probability or independent owner normalization is involved. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851
 ActualGeneratedOwnerModulus851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

theorem actualFullMandatoryFlagReserve
    (hr:0≤G.r)(β:ℂ)(hβ:0≤β.re)(c t lam:ℝ)(hlam:0≤lam)
    (wflag:Finset Seed)(hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:Z)
    (hNum:∀owner,GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t):
    letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
    Real.exp (lam*(wflag.card:ℝ))*
      ‖∏owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖
      ≤Real.exp (-(β.re*c*t^2/2-lam)*(Fintype.card Seed:ℝ)):=by
  classical
  let a:=β.re*c*t^2/2
  have hcard : (wflag.card:ℝ)≤(Fintype.card Seed:ℝ):=by
    exact_mod_cast Finset.card_le_univ wflag
  have hp:‖∏owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖
      ≤Real.exp (-a*(Fintype.card Seed:ℝ)):=by
    rw [norm_prod]
    calc
      _≤∏owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)):=by
        apply Finset.prod_le_prod
        · intro owner _; positivity
        · intro owner _
          have h:=(hNum owner).bound hr hβ hw hsum (hNoInner owner)
          calc
            _≤_:=h
            _=_:=by apply congrArg Real.exp; unfold a; ring
      _=Real.exp (-a*(Fintype.card Seed:ℝ)):=actualOwnerProductPrice G.sites G.r a
  calc
    _≤Real.exp (lam*(wflag.card:ℝ))*Real.exp (-a*(Fintype.card Seed:ℝ)):=
      mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
    _≤Real.exp (lam*(Fintype.card Seed:ℝ))*Real.exp (-a*(Fintype.card Seed:ℝ)):=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcard hlam)) (Real.exp_nonneg _)
    _=_:=by rw [←Real.exp_add]; congr 1; dsimp [a]; ring
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullMandatoryFlagReserve

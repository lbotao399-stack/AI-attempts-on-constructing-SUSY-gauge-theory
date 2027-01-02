import ActualOldLocalSelectedAssignmentPreSum432
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualGeneratedMandatorySplit851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
section Count
variable {Y Seed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
variable (sites:Seed→Finset Y)(r:ℝ)
local instance b1LocalCountOwnerEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 sites r))
theorem actualLocalSelectedSeedCount432 :
    (∑owner∈Owners,nativeOwnerCount sites r owner)=
      Fintype.card {s:Seed // originalFullSeedOwner851 sites r s∈Owners}:=by
  classical
  let U:=Finset.univ.filter (fun s:Seed=>originalFullSeedOwner851 sites r s∈Owners)
  have hU:Owners.biUnion (nativeOwnerSeeds sites r)=U:=by
    ext s
    simp only [Finset.mem_biUnion,U,Finset.mem_filter,Finset.mem_univ,true_and,nativeOwnerMembership]
    constructor
    · rintro ⟨o,ho,he⟩; exact he.symm ▸ ho
    · intro hs; exact ⟨originalFullSeedOwner851 sites r s,hs,rfl⟩
  have hd:(↑Owners:Set (originalFullSeedComponent851 sites r)).PairwiseDisjoint (nativeOwnerSeeds sites r):=by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro s hsa hsb
    exact hab (((nativeOwnerMembership sites r a s).mp hsa).symm.trans ((nativeOwnerMembership sites r b s).mp hsb))
  calc
    _=(Owners.biUnion (nativeOwnerSeeds sites r)).card:=(Finset.card_biUnion hd).symm
    _=U.card:=congrArg Finset.card hU
    _=_:=(Fintype.card_subtype _).symm
end Count
variable {Y Seed F B C K A H Fr De Tag Pr ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
local instance b1LocalTiltOwnerEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
theorem actualLocalAssignmentOwnerMagnitudeTilt432
    (hr:0≤G.r)(β:ℂ)(hβ:0≤β.re)(c t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hLamBound:lam≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner∈Owners,0≤M owner)
    (hPacket:packet≤∑owner∈Owners,M owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner∈Owners,∀h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (z:ι→ℝ)
    (hNum:∀owner∈Owners,{N:GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
       (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
       G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t //
       c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤N.E-N.L}):
    Real.exp (lam*packet)*‖actualLocalAssignmentOwnerProduct432 G V Owners β z‖≤
      Real.exp (-(β.re*c*t^2/2)*cnt):=by
  classical
  let a:=β.re*c*t^2/2
  let b:=β.re*μ*t/2
  have hN:∀owner:originalFullSeedComponent851 G.sites G.r,0<nativeOwnerCount G.sites G.r owner:=by
    intro owner
    apply nativeOwnerNonempty G.sites G.r owner
    exact owner.ind (fun s=>⟨s,rfl⟩)
  have hp:‖actualLocalAssignmentOwnerProduct432 G V Owners β z‖≤
      Real.exp (-a*cnt)*Real.exp (-b*(∑owner∈Owners,M owner)):=by
    change ‖∏owner∈Owners,
         actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
            (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
            G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖≤_
    rw [norm_prod]
    calc
      _≤∏owner∈Owners,Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)-b*M owner):=by
        apply Finset.prod_le_prod
        · intro owner _; positivity
        · intro owner ho
          have h:=(hNum owner ho).val.boundMagnitude μ (M owner) hμ (hM owner ho) ht (hN owner) (hNum owner ho).property
            hr hβ hw hsum (hNoInner owner ho)
          refine h.trans_eq ?_
          apply congrArg Real.exp
          unfold a b
          ring
      _=(∏owner∈Owners,Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)))*
          (∏owner∈Owners,Real.exp (-b*M owner)):=by
        rw [←Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro owner _
        rw [←Real.exp_add]
        congr 1
        ring
      _=_:=by
        have hcnt:(∏owner∈Owners,Real.exp (-a*(nativeOwnerCount G.sites G.r owner:ℝ)))=Real.exp (-a*cnt):=by
          rw [←Real.exp_sum,←Finset.mul_sum,←Nat.cast_sum,actualLocalSelectedSeedCount432]
        rw [hcnt,←Real.exp_sum,←Finset.mul_sum]
  have hsumM:0≤∑owner∈Owners,M owner:=Finset.sum_nonneg (fun owner ho=>hM owner ho)
  have hLamBound':lam≤b:=hLamBound
  have hh:lam*packet≤b*(∑owner∈Owners,M owner):=
    (mul_le_mul_of_nonneg_left hPacket hlam).trans (mul_le_mul_of_nonneg_right hLamBound' hsumM)
  change Real.exp (lam*packet)*_≤Real.exp (-a*cnt)
  calc
    _≤Real.exp (lam*packet)*(Real.exp (-a*cnt)*Real.exp (-b*(∑owner∈Owners,M owner))):=
      mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
    _=Real.exp (-a*cnt)*Real.exp (lam*packet-b*(∑owner∈Owners,M owner)):=by
      rw [show lam*packet-b*(∑owner∈Owners,M owner)=lam*packet+(-b*(∑owner∈Owners,M owner)) by ring,
        Real.exp_add]
      ring
    _≤Real.exp (-a*cnt)*1:=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hh)) (Real.exp_nonneg _)
    _=_:=by ring
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedSeedCount432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalAssignmentOwnerMagnitudeTilt432

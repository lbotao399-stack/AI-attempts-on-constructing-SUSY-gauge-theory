import ActualOldReverseUniformOuterReference432
import OriginalActualGeneratedAncillaryQueryCounts851
import OriginalActualRepairMarkComponents851

/-! Original §11.1 item(2) genuine H1 site/bond likelihood
roster in the reverse REQUIRED owner product. Actual single
physical site tag plus four oriented bond tags per native
coarse site. Numeric likelihood reads the moving actual U
and one shared reference tag tuple, not a probability law
after the Used substitution. Exact existing owner count/price
donors receive this actual key/value source. Source-only. -/
namespace XuGap
open scoped BigOperators
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  ActualGeneratedOwnerModulus851 ActualGeneratedAncillaryQueryCounts851
  ActualSeedOwnerCardinality851 NativeSchwartz ActualNativeFaceSelectorBall851
open ActualAncillaryLikelihood851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

/-- Actual physical coarse site decoder, inverse to the
existing native periodic metric coordinate. -/
def actualOldLikelihoodStoredSite432(u:NativeSite m):ActualFiniteSU2OverlapU01.Site m:=
  (⟨(u 0).val,ZMod.val_lt _⟩,⟨(u 1).val,ZMod.val_lt _⟩,
   ⟨(u 2).val,ZMod.val_lt _⟩,⟨(u 3).val,ZMod.val_lt _⟩)

theorem actualOldLikelihoodStoredSite_toNative432(u:NativeSite m):
    toNativeSite (actualOldLikelihoodStoredSite432 u)=u:=by
  funext i
  fin_cases i <;> simp [actualOldLikelihoodStoredSite432,toNativeSite,coord,ZMod.natCast_zmod_val]

theorem actualOldLikelihoodStoredSite_fromNative432(u:ActualFiniteSU2OverlapU01.Site m):
    actualOldLikelihoodStoredSite432 (toNativeSite u)=u:=by
  rcases u with ⟨u0,u1,u2,u3⟩
  simp [actualOldLikelihoodStoredSite432,toNativeSite,coord,ZMod.val_natCast,
    Nat.mod_eq_of_lt u0.isLt,Nat.mod_eq_of_lt u1.isLt,Nat.mod_eq_of_lt u2.isLt,Nat.mod_eq_of_lt u3.isLt]

abbrev ActualOldReverseLikelihoodKey432(m:ℕ):Type:=NativeSite m×Option (Fin 4)

/-- Original H1 anchor set. The actual stored positive bond
has both physical incident endpoints in its location test;
complete frame-patch READ support is registered separately. -/
def actualOldReverseLikelihoodAnchors432
    (l:ActualOldReverseLikelihoodKey432 m):Finset (NativeSite m):=
  match l.2 with
  | none=>{l.1}
  | some μ=>{l.1,toNativeSite (advance (actualOldLikelihoodStoredSite432 l.1) μ)}

variable {S:Type*}{A B Box:Type*}[Fintype A][Nonempty A]
  [Fintype B][Nonempty B][Fintype Box][Nonempty Box]
variable (JN:ℕ)

/-- Actual numeric likelihood for each genuine physical key,
with the selected tag tuple and moving fine U. No duplicate
frame or bond draw. These values multiply within the original
mandatory B, not its reference measure. -/
def actualOldReverseLikelihoodValue432
    (siteOK:S→Config n→ActualFiniteSU2OverlapU01.Site m→Prop)
    (eligible:S→Config n→ActualFiniteSU2OverlapU01.Site m→A→Prop)
    (bondOK:S→Config n→(ActualFiniteSU2OverlapU01.Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:ActualFiniteSU2OverlapU01.Site m→A)(b:Link m→B)
    (l:ActualOldReverseLikelihoodKey432 m):ℝ:=
  let p:=actualOldLikelihoodStoredSite432 l.1
  match l.2 with
  | none=>actualOldSiteRelativeLikelihood432 siteOK eligible x U p (a p)
  | some μ=>actualOldBondRelativeLikelihood432 JN bondOK decode x U a (p,μ) (b (p,μ))

theorem actualOldReverseLikelihoodValue_bound432
    (siteOK:S→Config n→ActualFiniteSU2OverlapU01.Site m→Prop)
    (eligible:S→Config n→ActualFiniteSU2OverlapU01.Site m→A→Prop)
    (bondOK:S→Config n→(ActualFiniteSU2OverlapU01.Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:ActualFiniteSU2OverlapU01.Site m→A)(b:Link m→B)
    (hne:∀p,¬siteOK x U p→∃c,eligible x U p c)
    (l:ActualOldReverseLikelihoodKey432 m):
    0≤actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l∧
    actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l≤
      Real.exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ)):=by
  have he:(Fintype.card A:ℝ)+(Fintype.card B:ℝ)≤
      Real.exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ)):=by
    linarith [Real.add_one_le_exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ))]
  rcases l with ⟨u,axis⟩
  cases axis with
  | none =>
    have h:=actualOldSiteRelativeLikelihood_bound432 siteOK eligible x U
      (actualOldLikelihoodStoredSite432 u) (a (actualOldLikelihoodStoredSite432 u)) (hne _)
    have hc:(Fintype.card A:ℝ)≤Real.exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ)):=
      (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans he
    exact ⟨h.1,h.2.trans hc⟩
  | some μ =>
    have h:=actualOldBondRelativeLikelihood_bound432 JN bondOK decode x U a
      (actualOldLikelihoodStoredSite432 u,μ) (b (actualOldLikelihoodStoredSite432 u,μ))
    have hc:(Fintype.card B:ℝ)≤Real.exp ((Fintype.card A:ℝ)+(Fintype.card B:ℝ)):=
      (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans he
    exact ⟨h.1,h.2.trans hc⟩

/-- One actual physical positive coarse edge moves at most one
in the native periodic sup metric. Both gauge-seed location
anchors are true endpoints, not expanded read dependencies. -/
theorem actualOldReverseLikelihoodRepresentativeBound432(r:ℝ)(hr:1≤r)
    (l:ActualOldReverseLikelihoodKey432 m)(x:NativeSite m)
    (hx:x∈actualOldReverseLikelihoodAnchors432 l):dist l.1 x≤38*r:=by
  rcases l with ⟨u,axis⟩
  cases axis with
  | none =>
    simp [actualOldReverseLikelihoodAnchors432] at hx
    subst x
    simp
    linarith
  | some μ =>
    simp [actualOldReverseLikelihoodAnchors432] at hx
    rcases hx with h|h
    · subst x
      simp
      linarith
    · subst x
      have hs:=ActualRepairMarkComponents851.storedStepDist
        (actualOldLikelihoodStoredSite432 u) μ
      rw [actualOldLikelihoodStoredSite_toNative432] at hs
      have h:dist u (toNativeSite (advance (actualOldLikelihoodStoredSite432 u) μ))≤1:=by
        change (nativeSupDist u (toNativeSite (advance (actualOldLikelihoodStoredSite432 u) μ)):ℝ)≤1
        exact_mod_cast hs
      exact h.trans (by linarith)

/-- The actual selected original H1 likelihood count uses
the existing physical tag roster cardinal donor. The
one-edge displacement is a real geometric receipt, not
counting all paths through a shared tag. -/
theorem actualOldReverseGeneratedLikelihoodCount432
    {Seed:Type*}[Fintype Seed](sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)(b Ninc:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤Ninc):
    (generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432).card≤
      5*(Ninc*(2*b+1)^4*nativeOwnerCount sites r C0):=
  actualGeneratedTagCount sites r (by linarith) C0 b Ninc hb hi actualOldReverseLikelihoodAnchors432
    (actualOldReverseLikelihoodRepresentativeBound432 r hr)


/-- Actual complete H1 likelihood product, on its genuine
selected owner by the existing physical mandatory roster.
This is the exact ancillary factor price in B/R0, not
an outer reference factor. The physical owner count,
not number of paths reading these tags, controls the cost. -/
theorem actualOldReverseLikelihoodOwnerBound432
    {Seed:Type*}[Fintype Seed](sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)(bRad Ninc:ℕ)(hb:500*r≤(bRad:ℝ))
    (hi:∀s,(sites s).card≤Ninc)
    (siteOK:S→Config n→ActualFiniteSU2OverlapU01.Site m→Prop)
    (eligible:S→Config n→ActualFiniteSU2OverlapU01.Site m→A→Prop)
    (bondOK:S→Config n→(ActualFiniteSU2OverlapU01.Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:ActualFiniteSU2OverlapU01.Site m→A)(b:Link m→B)
    (hne:∀p,¬siteOK x U p→∃c,eligible x U p c):
    ‖∏l∈generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432,
      (actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l:ℂ)‖≤
    Real.exp (((Fintype.card A:ℝ)+(Fintype.card B:ℝ))*
      ((5*(Ninc*(2*bRad+1)^4*nativeOwnerCount sites r C0):ℕ):ℝ)):=by
  have h:=actualLikelihoodBound (generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432)
    (actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b)
    ((Fintype.card A:ℝ)+(Fintype.card B:ℝ))
    (fun l _=>(actualOldReverseLikelihoodValue_bound432 JN siteOK eligible bondOK decode x U a b hne l).1)
    (fun l _=>(actualOldReverseLikelihoodValue_bound432 JN siteOK eligible bondOK decode x U a b hne l).2)
  refine h.trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast actualOldReverseGeneratedLikelihoodCount432 sites r hr C0 bRad Ninc hb hi

/-- On a zero-likelihood retained key the actual owner
product is zero even if the original source evaluated the
other tag-dependent factors using its fixed fallback
convention. No log or division on zero. -/
theorem actualOldReverseLikelihoodOwnerZero432
    {Seed:Type*}[Fintype Seed](sites:Seed→Finset (NativeSite m))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)
    (siteOK:S→Config n→ActualFiniteSU2OverlapU01.Site m→Prop)
    (eligible:S→Config n→ActualFiniteSU2OverlapU01.Site m→A→Prop)
    (bondOK:S→Config n→(ActualFiniteSU2OverlapU01.Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:ActualFiniteSU2OverlapU01.Site m→A)(b:Link m→B)
    (l:ActualOldReverseLikelihoodKey432 m)
    (hl:l∈generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432)
    (hz:actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l=0):
    (∏l∈generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432,
      (actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l:ℂ))=0:=
  actualZeroLikelihoodProduct _ _ l hl hz


/-- True H1 incident anchor diameter for the actual positive
bond/site roster. This is geometry, not the much larger
complete predicate read list. -/
theorem actualOldReverseLikelihoodAnchorDiam432(r:ℝ)(hr:1≤r)
    (l:ActualOldReverseLikelihoodKey432 m)(x:NativeSite m)
    (hx:x∈actualOldReverseLikelihoodAnchors432 l)(y:NativeSite m)
    (hy:y∈actualOldReverseLikelihoodAnchors432 l):dist x y≤8*r:=by
  rcases l with ⟨u,axis⟩
  cases axis with
  | none =>
    simp [actualOldReverseLikelihoodAnchors432] at hx hy
    subst x
    subst y
    simp
    linarith
  | some μ =>
    simp [actualOldReverseLikelihoodAnchors432] at hx hy
    have hs:=ActualRepairMarkComponents851.storedStepDist (actualOldLikelihoodStoredSite432 u) μ
    rw [actualOldLikelihoodStoredSite_toNative432] at hs
    have he:dist u (toNativeSite (advance (actualOldLikelihoodStoredSite432 u) μ))≤1:=by
      change (nativeSupDist u (toNativeSite (advance (actualOldLikelihoodStoredSite432 u) μ)):ℝ)≤1
      exact_mod_cast hs
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · simp;linarith
    · exact he.trans (by linarith)
    · rw [dist_comm];exact he.trans (by linarith)
    · simp;linarith

/-- Exact original mandatory product partition, now with literal
actual likelihood key and actual value at moving fine U.
The intact original H1 complement is set to one BEFORE
expanding defaults; this theorem does not re-test omitted
default factors after that operation. -/
theorem actualOldReverseLikelihoodOwnerPartition432
    {Seed:Type*}[Fintype Seed](sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (siteOK:S→Config n→ActualFiniteSU2OverlapU01.Site m→Prop)
    (eligible:S→Config n→ActualFiniteSU2OverlapU01.Site m→A→Prop)
    (bondOK:S→Config n→(ActualFiniteSU2OverlapU01.Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:ActualFiniteSU2OverlapU01.Site m→A)(b:Link m→B):
    (∏c∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ∏l∈generatedLikelihoodRows sites r c actualOldReverseLikelihoodAnchors432,
        (actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l:ℂ))=
    ∏l∈originalFullMandatoryAll851 sites r (fun _=>.likelihood) actualOldReverseLikelihoodAnchors432,
      (actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l:ℂ):=by
  unfold generatedLikelihoodRows
  exact originalFullMandatoryGeneratorProduct851 sites r (by linarith)
    (fun _=>.likelihood) actualOldReverseLikelihoodAnchors432
    (actualOldReverseLikelihoodAnchorDiam432 r hr)
    (fun l=>(actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l:ℂ))

/-- On the intact sector, the original complete branch proof
gives minimizing likelihood one outside H1. Retaining only
H1 is then exact. After defaults, keep this selected
factor roster by definition, do not assume the omitted
default constraints are still jointly true. -/
theorem actualOldReverseLikelihoodIntactRetention432
    {Seed:Type*}[Fintype Seed](sites:Seed→Finset (NativeSite m))(r:ℝ)
    (siteOK:S→Config n→ActualFiniteSU2OverlapU01.Site m→Prop)
    (eligible:S→Config n→ActualFiniteSU2OverlapU01.Site m→A→Prop)
    (bondOK:S→Config n→(ActualFiniteSU2OverlapU01.Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:ActualFiniteSU2OverlapU01.Site m→A)(b:Link m→B)
    (hIntact:∀l:ActualOldReverseLikelihoodKey432 m,
      l∉originalFullMandatoryAll851 sites r (fun _=>.likelihood) actualOldReverseLikelihoodAnchors432→
      match l.2 with
      | none=>siteOK x U (actualOldLikelihoodStoredSite432 l.1)
      | some μ=>bondOK x U a (actualOldLikelihoodStoredSite432 l.1,μ)):
    (∏l:ActualOldReverseLikelihoodKey432 m,
      (actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l:ℂ))=
    ∏l∈originalFullMandatoryAll851 sites r (fun _=>.likelihood) actualOldReverseLikelihoodAnchors432,
      (actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b l:ℂ):=by
  classical
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro l _ hl
  have h:=hIntact l hl
  rcases l with ⟨u,axis⟩
  cases axis with
  | none=>
    simp only [actualOldReverseLikelihoodValue432]
    rw [actualOldSiteRelativeLikelihood_min432 siteOK eligible x U _ _ h]
    norm_num
  | some μ=>
    simp only [actualOldReverseLikelihoodValue432]
    rw [actualOldBondRelativeLikelihood_min432 JN bondOK decode x U a _ _ h]
    norm_num

end
end XuGap

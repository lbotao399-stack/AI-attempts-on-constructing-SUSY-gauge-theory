import ActualChronologicalHeldPathSource432
import ActualFirstGammaGuardedOwnerSubset432
import Step05ActualFirstMarkedRolePrice432

/-! Actual Gamma-local selected chronological joined coefficient: raw/old
ordered source, whole comparison CAR, physical long path W and
actual selected local graph/closed scalar factors through the SAME
mandatory/frozen/ratio/rare/score measure. The first incidence
divisor was applied inside held W; no second local normalization.
All physical analytic suppliers are guarded by whole-vector live.
Source candidate. Exact unchanged global geometry, genuine local B owners. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open scoped BigOperators Matrix
variable {ι γ κ χ:Type}[Fintype ι][DecidableEq ι][Fintype γ][Fintype κ][Fintype χ]
local notation "Z" => (ι→ℝ)
variable {N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old OwnerKey K0 Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq OwnerKey][DecidableEq K0][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log.shape):=by
  letI:∀i:Slot M,Fintype (Log.shape.Path i i):=fun i=>Log.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Log.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset OwnerKey)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))

variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (BΓ:Finset (originalFullSeedComponent851 G.sites G.r))
variable (Wloc:Z→GraphExt (Slot M))
variable (α:Z→ℂ)(Klist:Z→List (InheritedPhysicalExt N))

def actualFirstGammaChronologicalSelectedVector432 (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:Z):GraphExt (Slot M):=by
  classical
  exact if ∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2 then
    ((∏owner∈BΓ,actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
        (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
        G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)) *
      (∏g,ratio g z)*score z) •
        Wloc z
    else 0

def actualFirstGammaChronologicalSelectedLive432 (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:Z):Prop:=
  ∃out:Finset (EndLabel (Slot M)),
    actualOutputCoefficient out (actualFirstGammaChronologicalSelectedVector432 G V BΓ Wloc h β ratio score e R z)≠0

/-- Nonzero genuine local chronological coefficient implies
local mandatory owner product nonzero, even when a different
component's mandatory profile vanishes. -/
theorem actualFirstGammaChronologicalMandatoryLive432
    (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z)
    (live:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z):
    actualFirstGammaMandatoryLive432 G V BΓ β z:=by
  classical
  obtain ⟨out,hout⟩:=live
  intro hz
  apply hout
  unfold actualFirstGammaChronologicalSelectedVector432
  split
  · rw [hz,zero_mul,zero_mul,zero_smul,map_zero]
  · simp

/-- Complete pointwise physical source cap. Live suppliers are for
the actual selected chart; graph/row prices are derived from the
literal held W, not an arbitrary vector bound. -/
theorem actualFirstGammaChronologicalSelectedVector_cap432
    (hr:0≤G.r)
    (h:ℝ)(β:ℂ)(hβ:0≤β.re)(c0 t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (Mres:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤Mres owner)
    (hN:∀owner∈BΓ,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀j,0≤G.w j)(hsum:∑j,G.w j=1)
    (hNoInner:∀owner j p,actualInnerUnionMask G.sites G.r owner (G.affine j p)=true→G.selected j p=false)
    (z:Z)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0 B0:ℝ)(hP0:0≤P0)(hB0:0≤B0)
    (s b:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hPacket:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z→
      packet≤∑ owner∈BΓ,Mres owner)
    (hNum:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z→∀owner∈BΓ,GeneratedOwnerNumerics G.sites G.r owner
      G.fine G.noise G.coarse G.compl G.affine (V.rows z) G.w G.selected (V.cur z) (V.mean z)
      β G.frozen G.fsite (V.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
      (V.detLog z) (V.likelihood z) (V.profile z) c0 t)
    (hMag:∀live:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z,∀owner (ho:owner∈BΓ),
      c0*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*Mres owner≤
        (hNum live owner ho).E-(hNum live owner ho).L)
    (hratio:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z→∀g,‖ratio g z‖≤F0 g)
    (hscore:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z→‖score z‖≤P0)
    (hRestricted:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z→
      actualExteriorL1 (Wloc z)≤actualFirstMarkedRolePrice432 Graph Log mult L cutN Bset Kset O read c raw comparison h s b (α z) (Klist z) z)
    (hCost:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z→
      actualFirstMarkedRolePrice432 Graph Log mult L cutN Bset Kset O read c raw comparison h s b (α z) (Klist z) z≤B0):
    Real.exp (lam*packet)*actualExteriorL1
      (actualFirstGammaChronologicalSelectedVector432 G V BΓ Wloc h β ratio score e R z)≤
      Real.exp (-(β.re*c0*t^2/2)*(∑owner∈BΓ,(nativeOwnerCount G.sites G.r owner:ℝ)))*(∏g,F0 g)*B0*P0:=by
  classical
  by_cases live:actualFirstGammaChronologicalSelectedLive432 G V BΓ Wloc h β ratio score e R z
  · have hrLive:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2:=by
      by_contra! h
      rcases live with ⟨out,hout⟩
      exact hout (by simp [actualFirstGammaChronologicalSelectedVector432,h])
    have hown:=actualFirstGammaMandatoryMagnitudeReserve432 G V BΓ hr β hβ c0 t μ lam packet ht hμ hlam hλ
      Mres hM hN (hPacket live) hw hsum hNoInner z (hNum live) (hMag live)
    have hrat:‖∏g,ratio g z‖≤∏g,F0 g:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio live g)
    have hW:actualExteriorL1 (Wloc z)≤B0:=(hRestricted live).trans (hCost live)
    unfold actualFirstGammaChronologicalSelectedVector432
    rw [if_pos hrLive,Step17Source.Occupied.HardTwo.actualExteriorL1_smul']
    calc
      _=(Real.exp (lam*packet)*
        ‖∏owner∈BΓ,actualGeneratedOwnerProduct G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
          (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
          G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)‖)*
        ‖∏g,ratio g z‖*
        actualExteriorL1 (Wloc z)*‖score z‖:=by
            simp only [norm_mul]; ring
      _≤_:=by gcongr
  · have hzero:∀out:Finset (EndLabel (Slot M)),
      actualOutputCoefficient out (actualFirstGammaChronologicalSelectedVector432 G V BΓ Wloc h β ratio score e R z)=0:=by
      intro out
      by_contra hh'
      exact live ⟨out,hh'⟩
    simp [actualExteriorL1,hzero]
    positivity

end Step17Source.Occupied.Marked

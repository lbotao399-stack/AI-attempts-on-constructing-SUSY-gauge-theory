import ActualChronologicalHeldPathSource432
import OriginalActualFullSelectedGuardedMagnitudeReserve851

/-! Actual full selected chronological joined coefficient: raw/old
ordered source, whole comparison CAR, physical long path W and
actual selected local graph/closed scalar factors through the SAME
mandatory/frozen/ratio/rare/score measure. The first incidence
divisor was applied inside held W; no second local normalization.
All physical analytic suppliers are guarded by whole-vector live.
Source only. -/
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

def actualChronologicalSelectedVector (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:Z):GraphExt (Slot M):=by
  classical
  exact if ∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2 then
    (originalFullSelectedActualPayload851 G.sites G.r G.kind G.anchors
      (actualMandatoryValue G V β) G.frozen (actualFrozenValue V) ratio
      (fun _=>1) score z) •
        actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c
          raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z
    else 0

def actualChronologicalSelectedLive (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:Z):Prop:=
  ∃out:Finset (EndLabel (Slot M)),
    actualOutputCoefficient out (actualChronologicalSelectedVector Graph Log mult L cutN
       Bset Kset O read c raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z)≠0

/-- Complete pointwise physical source cap. Live suppliers are for
the actual selected chart; graph/row prices are derived from the
literal held W, not an arbitrary vector bound. -/
theorem actualChronologicalSelectedVector_cap
    (hr:0≤G.r)(hdia:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (hfroz:∀l∈G.frozen,∃s,G.fsite l∈originalFullSeedHalo851 G.sites G.r s)
    (h:ℝ)(β:ℂ)(hβ:0≤β.re)(c0 t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (Mres:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤Mres owner)
    (hN:∀owner,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀j,0≤G.w j)(hsum:∑j,G.w j=1)
    (hNoInner:∀owner j p,actualInnerUnionMask G.sites G.r owner (G.affine j p)=true→G.selected j p=false)
    (z:Z)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0 B0:ℝ)(hP0:0≤P0)(hB0:0≤B0)
    (s b:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hPacket:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
      packet≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),Mres owner)
    (hNum:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→∀owner,GeneratedOwnerNumerics G.sites G.r owner
      G.fine G.noise G.coarse G.compl G.affine (V.rows z) G.w G.selected (V.cur z) (V.mean z)
      β G.frozen G.fsite (V.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
      (V.detLog z) (V.likelihood z) (V.profile z) c0 t)
    (hMag:∀live:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z,∀owner,
      c0*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*Mres owner≤
        (hNum live owner).E-(hNum live owner).L)
    (hratio:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→∀g,‖ratio g z‖≤F0 g)
    (hscore:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→‖score z‖≤P0)
    (wD:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
        XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
        XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z))
    (hO:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      PathRow (OriginalActualThreeListOpenPairPaths851.actualOpenPath (Pplus.at z) (J.at z) (Pc.at z)
        (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)) s)
    (hPair:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      PathRow (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath (Pplus.at z) (J.at z)
        (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)) b)
    (wO:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualOpenPath (Pplus.at z) (J.at z) (Pc.at z)
        (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)))
    (wPair:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath (Pplus.at z) (J.at z)
        (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)))
    (hCost:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      actualChronologicalHeldWPrice Graph Log mult L cutN Bset Kset O read c raw old comparison h s b z≤B0):
    Real.exp (lam*packet)*actualExteriorL1
      (actualChronologicalSelectedVector Graph Log mult L cutN Bset Kset O read c raw old comparison
        Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z)≤
      Real.exp (-(β.re*c0*t^2/2)*(Fintype.card Seed:ℝ))*(∏g,F0 g)*B0*P0:=by
  classical
  by_cases live:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z
  · have hrLive:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2:=by
      by_contra! h
      rcases live with ⟨out,hout⟩
      exact hout (by simp [actualChronologicalSelectedVector,h])
    have hown:=actualFullMandatoryMagnitudeReserve G V hr β hβ c0 t μ lam packet ht hμ hlam hλ
      Mres hM hN (hPacket live) hw hsum hNoInner z (hNum live) (hMag live)
    have hown':Real.exp (lam*packet)*
      ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
         (∏l∈G.frozen,actualFrozenValue V l z)‖≤
      Real.exp (-(β.re*c0*t^2/2)*(Fintype.card Seed:ℝ)):=by
      rw [←originalFullMandatoryGeneratorProduct851 G.sites G.r hr G.kind G.anchors hdia (fun l=>actualMandatoryValue G V β l z),
          ←originalFullFrozenGeneratorProduct851 G.sites G.r G.frozen G.fsite hfroz (fun l=>actualFrozenValue V l z),
          ←Finset.prod_mul_distrib]
      exact hown
    have hrat:‖∏g,ratio g z‖≤∏g,F0 g:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio live g)
    have hW:actualExteriorL1 (actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c
      raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z)≤B0:=
      (actualChronologicalHeldW_cap Graph Log mult L cutN Bset Kset O read c raw old comparison
        Pplus J Pc Pminus P M0 Mc Ep Eh h s b z hh hb hs (wD live) (wS live)
        (hO live) (hPair live) (wO live) (wPair live)).trans (hCost live)
    unfold actualChronologicalSelectedVector
    rw [if_pos hrLive,Step17Source.Occupied.HardTwo.actualExteriorL1_smul']
    unfold originalFullSelectedActualPayload851
    simp only [norm_mul,norm_one,mul_one]
    calc
      _=(Real.exp (lam*packet)*
        ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
         (∏l∈G.frozen,actualFrozenValue V l z)‖)*‖∏g,ratio g z‖*
        actualExteriorL1 (actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c
          raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z)*‖score z‖:=by
            simp only [norm_mul]; ring
      _≤_:=by gcongr
  · have hzero:∀out:Finset (EndLabel (Slot M)),
      actualOutputCoefficient out (actualChronologicalSelectedVector Graph Log mult L cutN Bset Kset O read c raw old comparison
        Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z)=0:=by
      intro out
      by_contra hh'
      exact live ⟨out,hh'⟩
    simp [actualExteriorL1,hzero]
    positivity

end Step17Source.Occupied.Marked

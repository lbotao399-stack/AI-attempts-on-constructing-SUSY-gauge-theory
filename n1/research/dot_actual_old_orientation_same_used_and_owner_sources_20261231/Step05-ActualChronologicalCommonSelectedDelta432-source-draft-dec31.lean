import Step05ActualChronologicalCommonAllRoleVectorDifference432
import ActualChronologicalFullSelectedVector432

/-! Same original mandatory/frozen/ratio/score and rare scalar
multiplying the exact common-label selected complete physical
vector difference; no changed physical law or second divisor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators Matrix ENNReal
variable {ι γ κ χ:Type}[Fintype ι][DecidableEq ι][Fintype γ][Fintype κ][Fintype χ]
local notation "Z" => (ι→ℝ)
variable {N M:ℕ+}
variable (D SLog:PathMatrix (Slot M) (Slot M))
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀p q:Slot M,Fintype (D.Path p q):=D.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:Slot M,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old OwnerKey K0 Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq OwnerKey][DecidableEq K0][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset OwnerKey)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (rawP rawM:Z→Paper.Grassmann N)(oldP oldM:Z→InheritedPhysicalExt N)
variable (compP compM:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Op:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
variable (Cp:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
variable (oP oM:Z→∀i j,Op.Path i j→ℂ)(cP cM:Z→∀i j,Cp.Path i j→ℂ)
variable (dP dM:Z→∀i j,D.Path i j→ℂ)(sP sM:Z→∀i j,SLog.Path i j→ℂ)

variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

def actualChronologicalCommonSelectedDelta432 (h:ℝ)(β:ℂ)
    (ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z):GraphExt (Slot M):=by
  classical
  exact if ∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2 then
    (originalFullSelectedActualPayload851 G.sites G.r G.kind G.anchors
      (actualMandatoryValue G V β) G.frozen (actualFrozenValue V) ratio
      (fun _=>1) score z) •
      (actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        (rawP z) (oldP z) (compP z) Op Cp (oP z) (cP z) (dP z) (sP z) h-
       actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        (rawM z) (oldM z) (compM z) Op Cp (oM z) (cM z) (dM z) (sM z) h)
    else 0

def actualChronologicalCommonSelectedDeltaLive432 (h:ℝ)(β:ℂ)
    (ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z):Prop:=
  ∃out:Finset (EndLabel (Slot M)),actualOutputCoefficient out
    (actualChronologicalCommonSelectedDelta432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z)≠0

theorem actualChronologicalCommonSelectedDelta_cap432
    (h u:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z)
    (hu:0≤u)(lam packet SeedCap B0 PW P0:ℝ)(F0:γ→ℝ)
    (hSeed:0≤SeedCap)(hF0:∀g,0≤F0 g)(hB0:0≤B0)(hPW:0≤PW)(hP0:0≤P0)
    (hown:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→Real.exp (lam*packet)*
      ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
         (∏l∈G.frozen,actualFrozenValue V l z)‖≤SeedCap)
    (hratio:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→∀g,‖ratio g z‖≤F0 g)
    (hscore:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→‖score z‖≤P0)
    (hDelta:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z→u*actualExteriorL1
      (actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        (rawP z) (oldP z) (compP z) Op Cp (oP z) (cP z) (dP z) (sP z) h-
       actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        (rawM z) (oldM z) (compM z) Op Cp (oM z) (cM z) (dM z) (sM z) h)≤B0*PW):
    Real.exp (lam*packet)*(u*actualExteriorL1
      (actualChronologicalCommonSelectedDelta432 D SLog mult L cutN Bset Kset O read c
       rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
       h β ratio score e R z))≤SeedCap*(∏g,F0 g)*B0*(P0*PW):=by
  classical
  by_cases live:actualChronologicalCommonSelectedDeltaLive432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z
  ·
    have hrat:‖∏g,ratio g z‖≤∏g,F0 g:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio live g)
    unfold actualChronologicalCommonSelectedDelta432
    split
    · rw [Step17Source.Occupied.HardTwo.actualExteriorL1_smul']
      unfold originalFullSelectedActualPayload851
      simp only [norm_mul,norm_one,mul_one]
      calc
        _=(Real.exp (lam*packet)*
          ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
           (∏l∈G.frozen,actualFrozenValue V l z)‖)*‖∏g,ratio g z‖*
          (u*actualExteriorL1
            (actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
              (rawP z) (oldP z) (compP z) Op Cp (oP z) (cP z) (dP z) (sP z) h-
             actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
              (rawM z) (oldM z) (compM z) Op Cp (oM z) (cM z) (dM z) (sM z) h))*‖score z‖:=by
                simp only [norm_mul];ring
        _≤SeedCap*(∏g,F0 g)*(B0*PW)*P0:=by
          have ho:=hown live
          have hd:=hDelta live
          have hs:=hscore live
          gcongr
        _=_:=by ring
    · simp [Step17Source.Occupied.HardTwo.actualExteriorL1_zero']
      positivity
  
  · have hz:∀out:Finset (EndLabel (Slot M)),actualOutputCoefficient out
        (actualChronologicalCommonSelectedDelta432 D SLog mult L cutN Bset Kset O read c
          rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
          h β ratio score e R z)=0:=by
        intro out
        by_contra ho
        exact live ⟨out,ho⟩
    unfold actualExteriorL1
    simp_rw [hz,norm_zero]
    simp
    positivity

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualChronologicalCommonSelectedDelta_cap432

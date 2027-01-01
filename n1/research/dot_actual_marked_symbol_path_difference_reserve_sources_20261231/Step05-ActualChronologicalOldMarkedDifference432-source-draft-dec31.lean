import ActualChronologicalFullSelectedVector432

/-! Literal actual original full selected marked chronology is linear
in the complete inherited old exterior bank at a fixed physical
component and fixed unmarked primitive paths. Exact change-of-start
difference is read before absolute values, with the same ratio,
score, mandatory/frozen/rare factors and one incidence divisor.
No new fitted measure or changed physical support implied. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
  OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open scoped BigOperators Matrix
variable {N M:ℕ+}

theorem actualThreeListBranchScalarOldSub432
    (raw:Paper.Grassmann N)(oldP oldM:InheritedPhysicalExt N)
    (comparison:List (List (PhysicalComparisonTerm (Slot N))))
    (A:Finset (Slot N))(B C:Finset (SignedSlot (Slot N))):
    actualThreeListBranchScalar raw (oldP-oldM) comparison A B C=
      actualThreeListBranchScalar raw oldP comparison A B C-
      actualThreeListBranchScalar raw oldM comparison A B C:=by
  unfold actualThreeListBranchScalar
  rw [map_sub,mul_sub,sub_mul]

/-- EXACT all-output difference in actual previous-stage coefficient
bank before taking absolute values. Same raw, same comparison CAR,
same literal primitive path weights and physical h convention. -/
theorem actualCompleteWeightedPhysicalPathSourceOldSub432
    (raw:Paper.Grassmann N)(oldP oldM:InheritedPhysicalExt N)
    (comparison:List (List (PhysicalComparisonTerm (Slot N))))
    (Pplus J Pc Pminus P M0 Mc:PathMatrix (Slot N) (Slot N))
    (Ep:PathMatrix (Slot M) (Slot N))(Eh:PathMatrix (Slot N) (Slot M))(h:ℝ):
    actualCompleteWeightedPhysicalPathSource raw (oldP-oldM) comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh h=
    actualCompleteWeightedPhysicalPathSource raw oldP comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh h-
    actualCompleteWeightedPhysicalPathSource raw oldM comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh h:=by
  classical
  unfold actualCompleteWeightedPhysicalPathSource
  simp_rw [actualThreeListBranchScalarOldSub432,mul_sub,sub_smul,Finset.sum_sub_distrib]

variable {ι γ κ χ:Type}[Fintype ι][DecidableEq ι][Fintype γ][Fintype κ][Fintype χ]
local notation "Z" => (ι→ℝ)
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
variable (raw:Z→Paper.Grassmann N)(oldP oldM:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))

/-- Same exact changed old coefficient through actual local post-Wick
graph/closed scalar and the one first-incidence divisor. -/
theorem actualChronologicalHeldWOldSub432(h:ℝ)(z:Z):
    actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c raw
      (fun z=>oldP z-oldM z) comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z=
    actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c raw
      oldP comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z-
    actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c raw
      oldM comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z:=by
  unfold actualChronologicalHeldW actualLocalPostWickCoefficient
  rw [actualCompleteWeightedPhysicalPathSourceOldSub432,mul_sub,smul_sub]

/-- The literal actual original held cost receiver for the two-start
old bank difference, not the sum of two unsigned undifferenced costs. -/
theorem actualChronologicalHeldWOldDifferenceCap432(h s b:ℝ)(z:Z)
    (hh:0<h)(hb:0<b)(hs:0≤s)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z))
    (hO:PathRow (OriginalActualThreeListOpenPairPaths851.actualOpenPath
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)) s)
    (hPair:PathRow (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)) b)
    (hOw:XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualOpenPath
        (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)))
    (hPw:XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath
        (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z))):
    actualExteriorL1
      (actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c raw
        oldP comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z-
       actualChronologicalHeldW Graph Log mult L cutN Bset Kset O read c raw
        oldM comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z)≤
    actualChronologicalHeldWPrice Graph Log mult L cutN Bset Kset O read c raw
      (fun z=>oldP z-oldM z) comparison h s b z:=by
  rw [←actualChronologicalHeldWOldSub432]
  exact actualChronologicalHeldW_cap Graph Log mult L cutN Bset Kset O read c raw
    (fun z=>oldP z-oldM z) comparison Pplus J Pc Pminus P M0 Mc Ep Eh h s b z
    hh hb hs wD wS hO hPair hOw hPw

variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C)
  (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

/-- The original complete same-law local vector inherits this exact
difference, with same actual ratio, score, selected rare indicator,
mandatory and frozen factors (each exactly once). -/
theorem actualChronologicalSelectedVectorOldSub432 (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)
    (score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z):
    actualChronologicalSelectedVector Graph Log mult L cutN Bset Kset O read c raw
      (fun z=>oldP z-oldM z) comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z=
    actualChronologicalSelectedVector Graph Log mult L cutN Bset Kset O read c raw
      oldP comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z-
    actualChronologicalSelectedVector Graph Log mult L cutN Bset Kset O read c raw
      oldM comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z:=by
  classical
  unfold actualChronologicalSelectedVector
  by_cases hz:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
  · simp only [hz,if_true,actualChronologicalHeldWOldSub432,smul_sub]
  · simp [hz]

/-- If an actual difference coefficient is live, at least one true
original branch is live; guarded owner/ratio/score premises can be
used on their actual domains. No independent live guard for a new
fictitious payload is needed. -/
theorem actualChronologicalSelectedOldDifferenceLive432 (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)
    (score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z)
    (hl:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw
      (fun z=>oldP z-oldM z) comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z):
    actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw
      oldP comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z ∨
    actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw
      oldM comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z:=by
  obtain ⟨out,ho⟩:=hl
  rw [actualChronologicalSelectedVectorOldSub432,map_sub] at ho
  by_cases hp:actualOutputCoefficient out
    (actualChronologicalSelectedVector Graph Log mult L cutN Bset Kset O read c raw
      oldP comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z)=0
  · right
    refine ⟨out,?_⟩
    intro hm
    rw [hp,hm,sub_self] at ho
    exact ho rfl
  · exact Or.inl ⟨out,hp⟩

end Step17Source.Occupied.Marked

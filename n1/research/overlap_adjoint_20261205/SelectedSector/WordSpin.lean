import SelectedSector.Dotted
import XuGap.ActualSectorsPureFromRankOne
import XuGap.BoostColumns

/-! Covariance of the original dotted labels propagates along each
ordered compact word. The adjoint pairing then tests a general smooth
ket against a total set of bras. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable (N : Laws J Z.fields) (M : Motion Z)
variable [MeasurableSpace L] (B : SpinKinematics Z.action)

def Motion.dotted (bar : Fin 2 → Module.End ℂ W) : Prop :=
  ∀ g x w, M.a g (spinEval x bar w) =
    spinEval (dottedMap (B.matrix g) x) bar (M.a g w)

variable (h : M.dotted B bar)

include h in
theorem Motion.basis (g : L) (j : Fin 2) (w : W) :
    M.a g (bar j w) = spinEval (conj (B.matrix g (spinUnit j))) bar (M.a g w) := by
  have a := h g (spinUnit j) w
  have e : spinEval (spinUnit j) bar = bar j := by
    fin_cases j <;> simp [spinEval,spinUnit,Pi.single_apply]
  rw [e] at a
  simpa only [dottedMap,LinearMap.coe_mk,AddHom.coe_mk,spinUnit_real] using a

include N h in
theorem Motion.words (g : L) (j : Fin 2) (l : List (Z.fields.fields univ)) :
    Z.coreBar (B.matrix g (spinUnit j)) (Z.action.transform g (Z.fields.word l)) =
      Z.action.transform g (Z.fields.susy.bar j (Z.fields.word l)) := by
  induction l with
  | nil =>
    have a : Z.action.transform g Z.fields.vacuum = Z.fields.vacuum := Subtype.ext (Z.fixed g)
    rw [ContinuumFields.word,a,ContinuumSector.coreBar,spinEval,LinearMap.add_apply,
        LinearMap.smul_apply,LinearMap.smul_apply,(Z.vacuum_susy _).2,
        (Z.vacuum_susy _).2,(Z.vacuum_susy _).2]
    apply Subtype.ext
    simp [LorentzAction.transform]
  | cons A l ih =>
    obtain ⟨⟨p,w⟩,f,hf,_,hA⟩ := A.property
    rw [ContinuumFields.word,hA,M.move g _ f hf,
      graded_pass (N.dotted j p w f hf),ContinuumSector.coreBar,
      graded_pass (N.column _ p _ _ (actualPresectorShapePush_compact Z.action g f hf))]
    rw [←M.basis B h,←M.move g (!p,bar j w) f hf]
    unfold ContinuumSector.coreBar at ih
    rw [ih,←M.move g (p,w) f hf]
    apply Subtype.ext
    simp only [LorentzAction.transform,Submodule.coe_add,Submodule.coe_smul_of_tower,
      map_add,map_smul]

omit [AddCommGroup W] [Module ℂ W] [MeasurableSpace L] in
theorem core_adjoint (x : WeylPair) (u v : S.resolution.smooth) :
    ⟪(u:H),(Z.coreQ x v:H)⟫_ℂ = ⟪(Z.coreBar x u:H),(v:H)⟫_ℂ := by
  change ⟪u,Z.coreQ x v⟫_ℂ = ⟪Z.coreBar x u,v⟫_ℂ
  simp [ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,inner_add_right,
    inner_add_left,inner_smul_left,inner_smul_right,Z.fields.susy.adj_bar]

include N h in
theorem Motion.charge : B.chargeLaw := by
  intro g j v
  let U := (Z.action.motion g).W
  apply Subtype.ext
  apply U.symm.injective
  apply sub_eq_zero.mp
  apply actualSectorsWord_innerDetect Z.fields (Z.fields.cyclic_hilbert Z.cyclic)
  intro l
  rw [inner_sub_right,← U.inner_map_map,← U.inner_map_map (Z.fields.word l:H) (U.symm _),
    U.apply_symm_apply,U.apply_symm_apply]
  change ⟪(Z.action.transform g (Z.fields.word l):H),
      (Z.coreQ _ (Z.action.transform g v):H)⟫_ℂ -
    ⟪U (Z.fields.word l),U (Z.fields.susy.Q j v)⟫_ℂ = 0
  rw [core_adjoint,M.words N B h,U.inner_map_map]
  change ⟪U (Z.fields.susy.bar j (Z.fields.word l)),U v⟫_ℂ - _ = 0
  rw [U.inner_map_map]
  exact sub_eq_zero.mpr (Z.fields.susy.adj_bar j (Z.fields.word l) v)

#print axioms XuGap.SelectedSector.Motion.dotted
#print axioms XuGap.SelectedSector.Motion.basis
#print axioms XuGap.SelectedSector.Motion.words
#print axioms XuGap.SelectedSector.core_adjoint
#print axioms XuGap.SelectedSector.Motion.charge
end XuGap.SelectedSector

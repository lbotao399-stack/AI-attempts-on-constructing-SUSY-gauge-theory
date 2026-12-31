import ActualFixedHistorySelection432
import ActualCalibrationBumps432
import ActualScalarPanel432

/-! Explicit countable roster of the actual fixed-level selection.
The original bounds are required only for admitted disjoined
calibration words, never for arbitrary overlapping products. -/
namespace ChargeCalibration
open Filter Topology LatticeGap GoT
open scoped BigOperators
noncomputable section

def profileCode : CalibrationProfile → ℕ
  | .g => 0
  | .gp => 1
  | .dg μ => 2+μ.val
  | .df μ => 6+μ.val
  | .df1 μ => 10+μ.val
  | .df2 μ => 14+μ.val

theorem profileCode_injective : Function.Injective profileCode := by
  intro a b h
  cases a <;> cases b <;> simp [profileCode] at h ⊢ <;>
    first | contradiction | rfl | omega

instance : Countable CalibrationProfile := Countable.of_injective profileCode profileCode_injective

abbrev TagCode := Unit ⊕ (Unit ⊕ (Fin 2 × Fin 4 × Fin 4))

def tagCode : CalibrationTag → TagCode
  | .B1 => .inl ()
  | .B2 => .inr (.inl ())
  | .current k μ α => .inr (.inr ((match k with | .S => 0 | .T => 1),μ,α))

theorem tagCode_injective : Function.Injective tagCode := by
  intro a b h
  cases a <;> cases b <;> simp [tagCode] at h ⊢
  rename_i k μ α l ν β
  cases k <;> cases l <;> simp_all

instance : Countable CalibrationTag := Countable.of_injective tagCode tagCode_injective

def slotCode (s : CalibrationSlot) : TagCode × ℕ := (tagCode s.tag,profileCode s.profile)

theorem slotCode_injective : Function.Injective slotCode := by
  intro s t h
  cases s
  cases t
  simp only [slotCode,Prod.mk.injEq] at h
  congr
  · exact tagCode_injective h.1
  · exact profileCode_injective h.2

instance : Countable CalibrationSlot := Countable.of_injective slotCode slotCode_injective

def admittedWord (w : CalibrationWord) : Prop :=
  ∃ r (j : Fin (readTemplate r).n), w.Sublist ((readTemplate r).word j)

local instance : DecidablePred admittedWord := Classical.decPred _

/-- Each actual fixed-level datum is a countable coordinate. All six-
and 24-column finite inverse entries, two-current transport entries,
physical normalizers, word values and scalar subset values appear
in this ONE product. The fixed mass roster is included separately. -/
abbrev SelectedCoordinate (m : ℕ) :=
  (ℕ × CalibrationWord) ⊕
  ((ℕ × CalibrationWord × Finset ℕ) ⊕
  ((ℕ × Fin 2) ⊕
  ((ℕ × Fin 2 × Fin 2 × Fin 2) ⊕
  ((ℕ × Fin 2 × LowEvenIndex × LowEvenIndex) ⊕
  ((ℕ × Fin 2 × LowOddIndex × LowOddIndex) ⊕
  ((ℕ × Fin 2) ⊕ Fin m))))))

/-- All physical finite histories have literal inverse-column data,
the fixed profile dilation, actual unit-current source, and actual
root scalar extraction. This structure does not claim the RG
estimates: the coordinate bounds remain separate supplied facts. -/
structure ActualSelectionInput (tr : Trajectory) (i : ℕ) (c : ℕ → ℕ)
    (L : ℝ) (s : ℕ) (base : ActualFreeCalibration) (C : ℝ)
    (mass : ActualMassTemplate C) where
  columns : ℕ → ActualMinColumns
  t h : ℕ → ℝ
  E6 : (LowEvenIndex → ℂ) ≃ₗ[ℂ] (LowEvenIndex → ℂ)
  E7 : (LowOddIndex → ℂ) ≃ₗ[ℂ] (LowOddIndex → ℂ)
  fixedRead6 : ∀ N, (columns N).E6 = E6
  fixedRead7 : ∀ N, (columns N).E7 = E7
  physical : ActualRestrictedCurrent ℕ L (tr.a 0)
  same_columns : ∀ j, physical.full j = columns (c j)
  same_mesh : ∀ j q, physical.mesh j q = tr.a q
  ledger : ∀ q > s, ActualScalarExtraction tr i q c columns t h
    ((scaledProfiles base.base (tr.a q) (tr.a_pos q)).read (tr.a q))

def ActualSelectionInput.profiles {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (_ : ActualSelectionInput tr i c L s base C mass) (q : ℕ) : CalibrationProfile → Test :=
  (scaledProfiles base.base (tr.a q) (tr.a_pos q)).read (tr.a q)

/-- Only admitted q and roster words are read. The unused coordinates
are zero, solely to index a compact product without varying domain. -/
def ActualSelectionInput.coordinate {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (j : ℕ) : SelectedCoordinate mass.n → ℂ
  | .inl (q,w) =>
      if s<q ∧ admittedWord w then
        qRefWordRead tr i (c j) q (A.columns (c j)) (A.t (c j)) (A.h (c j)) (A.profiles q) w
      else 0
  | .inr (.inl (q,w,B)) =>
      if hq : s<q then
        if admittedWord w then (A.ledger q hq).terminal (c j) w B else 0
      else 0
  | .inr (.inr (.inl (q,α))) => A.physical.coeff j q α
  | .inr (.inr (.inr (.inl (q,which,r,t)))) =>
      if which=0 then A.physical.B j q (EuclideanSpace.single t 1) r
      else (A.physical.B j q).symm (EuclideanSpace.single t 1) r
  | .inr (.inr (.inr (.inr (.inl (q,which,r,t))))) =>
      if which=0 then (A.columns (c j)).inverse6 q (Pi.single t 1) r
      else ((A.columns (c j)).inverse6 q).symm (Pi.single t 1) r
  | .inr (.inr (.inr (.inr (.inr (.inl (q,which,r,t)))))) =>
      if which=0 then (A.columns (c j)).inverse7 q (Pi.single t 1) r
      else ((A.columns (c j)).inverse7 q).symm (Pi.single t 1) r
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (q,which))))))) =>
      if which=0 then (A.physical.spin j q : ℂ) else (A.physical.curvature j q : ℂ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) =>
      qRefWordRead tr i (c j) 0 (A.columns (c j)) (A.t (c j)) (A.h (c j))
        mass.profiles (mass.word k)

/-- Original fixed-level bounds on all literal actual coordinates
give one common selected limit. Matrices are not selected
independently from the physical current or words. -/
theorem select_calibration_coordinates {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (M : SelectedCoordinate mass.n → ℝ)
    (H : ∀ t, ∀ᶠ j in atTop, ‖A.coordinate j t‖ ≤ M t) :
    ∃ b : SelectedCoordinate mass.n → ℂ, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t)) :=
  common_actual_coordinates A.coordinate M H

/-- Selected physical word read on the one refined cutoff history.
The actual source profile, compactness and disjoined geometry
are paid by the explicit dilation of the base calibration. -/
def selectedQRead {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t)))
    (q : ℕ) (hq : s<q) :
    ActualQRead tr i q (c ∘ j) A.columns A.t A.h base.base (A.profiles q) where
  E6 := A.E6
  E7 := A.E7
  fixedRead6 := A.fixedRead6
  fixedRead7 := A.fixedRead7
  observed := fun w => b (.inl (q,w))
  profile_source := ⟨scaledProfiles base.base (tr.a q) (tr.a_pos q),
    scaledProfiles_scaledFrom _ _ _,rfl⟩
  compact := by
    intro p
    rw [ActualSelectionInput.profiles,scaledProfiles_read]
    exact scaleTest_compact _ _ _ (base.compact p)
  separated := scaledFreeCalibration_separated base _ _
  limits := by
    intro r k
    have hw : admittedWord ((readTemplate r).word k) := ⟨r,k,List.Sublist.refl _⟩
    simpa [ActualSelectionInput.coordinate,hq,hw,Function.comp_apply] using
      B (.inl (q,(readTemplate r).word k))

/-- Reindex the scalar extraction by the SAME subsequence. Its
finite root arrays are unchanged. -/
def reindexScalar {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {profiles : CalibrationProfile → Test}
    (A : ActualScalarExtraction tr i q c columns t h profiles) (j : ℕ → ℕ) :
    ActualScalarExtraction tr i q (c ∘ j) columns t h profiles where
  scalarAtRoot := A.scalarAtRoot
  odd_root := A.odd_root

def selectedScalarRead {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t)))
    (q : ℕ) (hq : s<q) :
    ActualScalarConvergence (reindexScalar (A.ledger q hq) j) where
  scalar := fun w S => b (.inr (.inl (q,w,S)))
  limit := by
    intro r k S
    have hw : admittedWord ((readTemplate r).word k) := ⟨r,k,List.Sublist.refl _⟩
    simpa [ActualSelectionInput.coordinate,hq,hw,reindexScalar,
      ActualScalarExtraction.terminal,Function.comp_apply] using
      B (.inr (.inl (q,(readTemplate r).word k,S)))

end
end ChargeCalibration

#print axioms ChargeCalibration.select_calibration_coordinates
#print axioms ChargeCalibration.selectedQRead
#print axioms ChargeCalibration.selectedScalarRead

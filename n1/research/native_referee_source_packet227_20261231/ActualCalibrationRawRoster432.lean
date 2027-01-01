import ActualStressStencil432
import ChargeCalibration.FrameChange
import ChargeCalibration.Panel

/-! Literal original low-dimensional raw label roster for the seven
physical calibration readings. The actual level-q inverse columns
must be applied to these fixed labels; they are NOT unrenormalized
fields at the terminal cutoff. Derivative profile factors are
stripped by the original scale a_q, not by field redefinition. -/
noncomputable section
open scoped BigOperators Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01

namespace ChargeCalibration

def rawB (a b : Fin 4) : Raw := colorDotRaw (.gluino [] a) (.gluino [] b)

/-- Literal increasing-plane basis; the original clover is defined
on these six planes. Antisymmetry is incorporated in coefficients,
not imposed as an equality in the free raw algebra. -/
abbrev LowPlane := { p : Fin 4 × Fin 4 // p.1 < p.2 }
abbrev LowOddIndex := LowPlane × Fin 4
abbrev LowEvenIndex := { p : Fin 4 × Fin 4 // p.1 < p.2 }

def currentTCoeff (μ α : Fin 4) (p : LowPlane) (β : Fin 4) : ℂ :=
  (if μ=p.1.1 then gammaSpin p.1.2 α β else 0) -
  (if μ=p.1.2 then gammaSpin p.1.1 α β else 0)

def currentSCoeff (μ α : Fin 4) (p : LowPlane) (β : Fin 4) : ℂ :=
  (gammaSpin p.1.1 * gammaSpin p.1.2 * gammaSpin μ) α β

def rawT (μ α : Fin 4) : Raw :=
  ∑ p : LowPlane, ∑ β : Fin 4, currentTCoeff μ α p β •
    colorDotRaw (.curv [] p.1.1 p.1.2) (.gluino [] β)

def rawS (μ α : Fin 4) : Raw :=
  ∑ p : LowPlane, ∑ β : Fin 4, currentSCoeff μ α p β •
    colorDotRaw (.curv [] p.1.1 p.1.2) (.gluino [] β)

theorem rawB_dim (a b : Fin 4) : rawB a b ∈ polyDim 6 :=
  colorDotRaw_dim_of_sum _ _ _ (by norm_num [Letter.weight])

theorem rawT_dim (μ α : Fin 4) : rawT μ α ∈ polyDim 7 := by
  unfold rawT
  apply Submodule.sum_mem
  intro p _
  apply Submodule.sum_mem
  intro β _
  exact Submodule.smul_mem _ _ (colorDotRaw_dim_of_sum _ _ _ (by norm_num [Letter.weight]))

theorem rawS_dim (μ α : Fin 4) : rawS μ α ∈ polyDim 7 := by
  unfold rawS
  apply Submodule.sum_mem
  intro p _
  apply Submodule.sum_mem
  intro β _
  exact Submodule.smul_mem _ _ (colorDotRaw_dim_of_sum _ _ _ (by norm_num [Letter.weight]))

/-- Which fixed smooth profile is supplied to the actual level-q
normalized field. D denotes the ordinary derivative BEFORE physical
dilation, so physical derivative on the dilated profile is a_q^-1 D. -/
inductive CalibrationProfile
| g | gp
| dg (μ : Fin 4)
| df (μ : Fin 4)
| df1 (μ : Fin 4)
| df2 (μ : Fin 4)

inductive CurrentKind
| S | T

def rawCurrent (k : CurrentKind) : Fin 4 → Fin 4 → Raw :=
  match k with
  | .S => rawS
  | .T => rawT

theorem rawCurrent_dim (k : CurrentKind) (μ α : Fin 4) :
    rawCurrent k μ α ∈ polyDim 7 := by cases k <;> simp [rawCurrent,rawS_dim,rawT_dim]

/-- Explicit canonical label tags accompany actual profiles; the raw
label is derived, never recovered by guessing its coefficients. -/
inductive CalibrationTag
| B1 | B2
| current (k : CurrentKind) (μ α : Fin 4)

def CalibrationTag.raw : CalibrationTag → Raw
| .B1 => rawB 0 1
| .B2 => rawB 2 3
| .current k μ α => rawCurrent k μ α

structure CalibrationSlot where
  tag : CalibrationTag
  profile : CalibrationProfile

def CalibrationSlot.label (s : CalibrationSlot) : Raw := s.tag.raw

abbrev CalibrationWord := List CalibrationSlot

/-- Fixed S/T divergence pair with actual opposite output spin
component dot2 = full spin index3, first output component α=0. -/
def divergenceWord (k : CurrentKind) (μ : Fin 4) : CalibrationWord :=
  [⟨.current k μ 0,.dg μ⟩,⟨.current .T 3 3,.gp⟩]

def zWord (μ : Fin 4) : CalibrationWord :=
  [⟨.B1,.dg μ⟩,⟨.B2,.gp⟩]

/-- Exact outer difference; outer current kind k corresponds to
the conjugate direction coefficient, inner kind l to the original.
No reordering of the odd slots. -/
def nestedWord (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
    CalibrationWord :=
  [⟨.current k ν 3,if second then .df2 ν else .df1 ν⟩,
   ⟨.current l μ 0,.df μ⟩,⟨.B1,.g⟩,⟨.B2,.gp⟩]

def yDivergence (read : CalibrationWord → ℂ) (k : CurrentKind) : ℂ :=
  ∑ μ : Fin 4, read (divergenceWord k μ)

def yZ (read : CalibrationWord → ℂ) : ℂ :=
  -∑ μ : Fin 4, (gammaSpin μ * (-chargeSpin)) 0 3 *
    read (zWord μ)

def yNested (read : CalibrationWord → ℂ) (k l : CurrentKind) : ℂ :=
  ∑ ν : Fin 4, ∑ μ : Fin 4,
    (read (nestedWord k l ν μ false)-read (nestedWord k l ν μ true))

/-- The measured values, obtained by finite sum of actual word
limits. ChargeSpin⁻¹=-chargeSpin is literal old matrix; the sign
of yZ is derivative-in-test integration by parts. -/
def rawReadings (read : CalibrationWord → ℂ) : Readings :=
  ⟨yDivergence read .S,yDivergence read .T,yZ read,
    yNested read .S .S,yNested read .S .T,yNested read .T .S,yNested read .T .T⟩

/-- Fixed field dimensions, no mixing between V3 and V7/2. The
same finite roster is used for observed, signed partition, and Wick
read columns in each expansion. -/
theorem divergence_dimensions (k : CurrentKind) (μ : Fin 4) :
    ∀ s ∈ divergenceWord k μ, s.label ∈ polyDim 7 := by
  intro s hs
  simp only [divergenceWord,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact rawCurrent_dim _ _ _
  · exact rawT_dim _ _

theorem nested_dimensions (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
    (rawCurrent k ν 3 ∈ polyDim 7) ∧ (rawCurrent l μ 0 ∈ polyDim 7) ∧
      (rawB 0 1 ∈ polyDim 6) ∧ (rawB 2 3 ∈ polyDim 6) :=
  ⟨rawCurrent_dim _ _ _,rawCurrent_dim _ _ _,rawB_dim _ _,rawB_dim _ _⟩

end ChargeCalibration

#print axioms ChargeCalibration.rawB_dim
#print axioms ChargeCalibration.rawT_dim
#print axioms ChargeCalibration.rawS_dim
#print axioms ChargeCalibration.divergence_dimensions
#print axioms ChargeCalibration.nested_dimensions

namespace ChargeCalibration

inductive ReadKind
| S | T | Z | SS | ST | TS | TT

structure ReadTemplate where
  n : ℕ
  coeff : Fin n → ℂ
  word : Fin n → CalibrationWord

def divTemplate (k : CurrentKind) : ReadTemplate :=
  ⟨4,fun _ => 1,divergenceWord k⟩

def zTemplate : ReadTemplate :=
  ⟨4,fun μ => -(gammaSpin μ * (-chargeSpin)) 0 3,zWord⟩

abbrev NestedIndex := Fin 4 × Fin 4 × Fin 2

def nestedCoeff (t : NestedIndex) : ℂ := if t.2.2 = 0 then 1 else -1
def nestedAt (k l : CurrentKind) (t : NestedIndex) : CalibrationWord :=
  nestedWord k l t.1 t.2.1 (decide (t.2.2 ≠ 0))

noncomputable def nestedTemplate (k l : CurrentKind) : ReadTemplate :=
  let e := Fintype.equivFin NestedIndex
  ⟨Fintype.card NestedIndex,nestedCoeff ∘ e.symm,nestedAt k l ∘ e.symm⟩

def readTemplate : ReadKind → ReadTemplate
| .S => divTemplate .S
| .T => divTemplate .T
| .Z => zTemplate
| .SS => nestedTemplate .S .S
| .ST => nestedTemplate .S .T
| .TS => nestedTemplate .T .S
| .TT => nestedTemplate .T .T

def templateValue (t : ReadTemplate) (read : CalibrationWord → ℂ) : ℂ :=
  readSum t.coeff (read ∘ t.word)

theorem divTemplate_read (k : CurrentKind) (read : CalibrationWord → ℂ) :
    templateValue (divTemplate k) read = yDivergence read k := by
  simp [templateValue,divTemplate,readSum,yDivergence,Function.comp_apply]

theorem zTemplate_read (read : CalibrationWord → ℂ) :
    templateValue zTemplate read = yZ read := by
  simp [templateValue,zTemplate,readSum,yZ,Function.comp_apply,neg_mul,Finset.sum_neg_distrib]

theorem nestedTemplate_read (k l : CurrentKind) (read : CalibrationWord → ℂ) :
    templateValue (nestedTemplate k l) read = yNested read k l := by
  unfold templateValue nestedTemplate readSum
  let e := Fintype.equivFin NestedIndex
  have h : (∑ i : Fin (Fintype.card NestedIndex),
      nestedCoeff (e.symm i) * read (nestedAt k l (e.symm i))) =
      ∑ t : NestedIndex, nestedCoeff t * read (nestedAt k l t) :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  change (∑ i : Fin (Fintype.card NestedIndex),
      nestedCoeff (e.symm i) * read (nestedAt k l (e.symm i))) = _
  rw [h]
  unfold yNested
  simp [NestedIndex,Fintype.sum_prod_type,Fin.sum_univ_two,nestedCoeff,nestedAt,
    sub_eq_add_neg]

def getReading (r : ReadKind) (v : Readings) : ℂ :=
  match r with
  | .S => v.S | .T => v.T | .Z => v.Z
  | .SS => v.SS | .ST => v.ST | .TS => v.TS | .TT => v.TT

theorem raw_template_read (r : ReadKind) (read : CalibrationWord → ℂ) :
    templateValue (readTemplate r) read = getReading r (rawReadings read) := by
  cases r <;> simp [readTemplate,getReading,rawReadings,
    divTemplate_read,zTemplate_read,nestedTemplate_read]

/-- All three columns are readings of the SAME finite word roster.
Prices and remainders are the original per-word costs of (20) and
Short(5), not a norm after cancellation of the nested current. -/
def templateExpansion (r : ReadKind)
    (observed partition wick : CalibrationWord → ℂ)
    (price remainder : Fin (readTemplate r).n → ℝ) : Expansion :=
  ⟨(readTemplate r).n,(readTemplate r).coeff,
    observed ∘ (readTemplate r).word,partition ∘ (readTemplate r).word,
    wick ∘ (readTemplate r).word,price,remainder⟩

def rowScale (r : ReadKind) (p : Frame) : ℝ :=
  match r with
  | .S | .T => p.S^2 * p.h^2
  | .Z => p.h^4
  | .SS | .ST | .TS | .TT => p.S^2 * p.h^6

structure ActualRawPanel (p : Frame) (b : Free)
    (L : ℝ) (q : ℕ) (W C₀ ε : ℝ) where
  observed partition wick : CalibrationWord → ℂ
  price remainder : (r : ReadKind) → Fin (readTemplate r).n → ℝ
  free : rawReadings wick = freeValues b
  bounds : ∀ r, Estimates (templateExpansion r observed partition wick (price r) (remainder r))
    (rowScale r p) L q W C₀ ε

/-- Exact typed seven-row panel from the actual template limits.
The sole remaining source obligation is the per-word estimates and
fixed free dictionary supplied by the original construction. -/
theorem panel_of_actual_raw {p : Frame} {b : Free} {L : ℝ} {q : ℕ} {W C₀ ε : ℝ}
    (A : ActualRawPanel p b L q W C₀ ε) :
    Panel p (rawReadings A.observed) b L q W C₀ ε := by
  have h (r : ReadKind) : Resolved (getReading r (rawReadings A.observed))
      (getReading r (freeValues b)) (rowScale r p) L q W C₀ ε := by
    refine ⟨templateExpansion r A.observed A.partition A.wick (A.price r) (A.remainder r),?_,?_,A.bounds r⟩
    · exact (raw_template_read r A.observed).symm
    · rw [← A.free]
      exact (raw_template_read r A.wick).symm
  exact ⟨h .S,h .T,h .Z,h .SS,h .ST,h .TS,h .TT⟩

end ChargeCalibration

#print axioms ChargeCalibration.raw_template_read
#print axioms ChargeCalibration.panel_of_actual_raw

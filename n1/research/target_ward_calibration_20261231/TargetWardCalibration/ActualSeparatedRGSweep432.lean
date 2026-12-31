import TargetWardCalibration.ActualRootedScalarExtraction432
import Mathlib.Tactic

/-! The original separated-profile Products recursion has no
multi-label local field lifts: all terminal multi-label arrays
and all intermediate diagonal profile counterterms vanish.
Run the actual connected steps backwards from the literal
q-reference terminal singletons and extract at each output root. -/
namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap GoT
open scoped BigOperators
noncomputable section
local instance : DecidableEq ℂ := Classical.decEq _

/-- Every physical link of a clover path, with the reversed link
recorded at its backward endpoint. -/
def pathLinks {n : ℕ} [NeZero n] : Site n → List Step → Finset (Link n)
  | _,[] => ∅
  | x,p::ps =>
    insert ((if p.2 then x else retreat x p.1),p.1) (pathLinks (move x p) ps)

theorem holonomy_eq_of_path_agreement {n : ℕ} [NeZero n] (U V : Config n)
    (x : Site n) (w : List Step)
    (h : ∀ e ∈ pathLinks x w, U e=V e) :
    holonomy U x w = holonomy V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [holonomy,holonomy,ih (move x p)]
    · cases p with
      | mk μ s =>
        cases s <;> simp only [edge,Bool.false_eq_true,if_false,if_true] <;>
          rw [h _ (by simp [pathLinks])]
    · intro e he
      exact h e (by simp [pathLinks,he])

def cloverLinks {n : ℕ} [NeZero n] (x : Site n) : Finset (Link n) :=
  Finset.univ.biUnion fun ρ : Fin 4 =>
    Finset.univ.biUnion fun σ : Fin 4 =>
      Finset.univ.biUnion fun p : Fin 4 => pathLinks x (cloverLeaves ρ σ p)

theorem clover_eq_of_agreement {n : ℕ} [NeZero n] (U V : Config n) (x : Site n)
    (ρ σ : Fin 4) (h : ∀ e ∈ cloverLinks x, U e=V e) :
    clover U x ρ σ=clover V x ρ σ := by
  have hpath (p : Fin 4) : holonomy U x (cloverLeaves ρ σ p)=
      holonomy V x (cloverLeaves ρ σ p) := by
    apply holonomy_eq_of_path_agreement
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨ρ,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨σ,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,he⟩⟩⟩)
  simp only [clover,hpath]

/-- Actual terminal record of one q-reference raw field at its
physical lattice root, before any connected integration. All raw
minimum fields have two letters, one X X or F X; retain all four
clover leaves in the root support. -/
def terminalSingletonRecord (tr : Trajectory) (i N : ℕ)
    (label : ℕ) (P : Raw) (f : Test) (x : Site (tr.size i N)) :
    RootedOutputRecord (tr.size i N) where
  labels := {label}
  root := x
  support := cloverLinks x
  short := true
  packing := false
  short_regular := fun _ => rfl
  noOpen := false
  payload := fun U => (tr.a N ^ 4 : ℂ) •
    (f (tr.pos i N x) • polyAt (tr.a N) U x P)
  mask := fun _ => 1
  mask_nonneg := fun _ => zero_le_one
  mask_le_one := fun _ => le_rfl
  scalar_payload := by intro h; contradiction

/-- Literal evaluated separated start: only singleton records. A
one-label deterministic scalar (centered contact or own mean)
factors separately as in original Connected (2) and Scalar §1;
no multi-label field counterterm is inserted at the start. -/
def separatedTerminal (tr : Trajectory) (i N : ℕ) (W : List (Raw × Test)) :
    List (RootedOutputRecord (tr.size i N)) :=
  (List.ofFn fun k : Fin W.length =>
    (Finset.univ : Finset (Site (tr.size i N))).toList.map
      (terminalSingletonRecord tr i N k.val (W.get k).1 (W.get k).2)).flatten

theorem terminal_only_singletons (tr : Trajectory) (i N : ℕ) (W : List (Raw × Test))
    (R : RootedOutputRecord (tr.size i N)) (h : R ∈ separatedTerminal tr i N W) :
    R.labels.card=1 := by
  unfold separatedTerminal at h
  obtain ⟨rs,hrs,hm⟩ := List.mem_flatten.mp h
  obtain ⟨k,hk⟩ := List.mem_ofFn.mp hrs
  rw [← hk] at hm
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
  simp [terminalSingletonRecord]

theorem terminal_field_sum (tr : Trajectory) (i N k : ℕ) (P : Raw) (f : Test)
    (U : Config (tr.size i N)) :
    (∑ x : Site (tr.size i N), (terminalSingletonRecord tr i N k P f x).input U) =
      rawSmear tr i N P f U := by
  simp [terminalSingletonRecord,RootedOutputRecord.input,rawSmear]

/-- Preserve the exact support and mask. The short scalar's regular
residual has zero flat value; long and open records are unchanged. -/
def RootedOutputRecord.regularRecord {n : ℕ} (R : RootedOutputRecord n) :
    RootedOutputRecord n where
  labels := R.labels
  root := R.root
  support := R.support
  short := R.short
  packing := R.packing
  short_regular := R.short_regular
  noOpen := R.noOpen
  payload := fun U => R.payload U-algebraMap ℂ (Obs n) R.extracted
  mask := R.mask
  mask_nonneg := R.mask_nonneg
  mask_le_one := R.mask_le_one
  scalar_payload := by
    intro h U
    rw [map_sub,augmentation_scalar,map_sub,← R.scalar_payload h]

/-- The exceptional missing-mask record is deliberately not
classified as a short regular scalar. It stays an input record for
the next actual packing restoration. -/
def RootedOutputRecord.exceptionalRecord {n : ℕ} (R : RootedOutputRecord n) :
    RootedOutputRecord n where
  labels := R.labels
  root := R.root
  support := R.support
  short := false
  packing := true
  short_regular := by intro h; contradiction
  noOpen := true
  payload := fun _ => -algebraMap ℂ (Obs n) R.extracted
  mask := fun U => 1-R.mask U
  mask_nonneg := fun U => sub_nonneg.mpr (R.mask_le_one U)
  mask_le_one U := by linarith [R.mask_nonneg U]
  scalar_payload := by
    intro _ U
    rw [map_neg,augmentation_scalar,map_neg]

theorem exact_record_split {n : ℕ} (R : RootedOutputRecord n) (U : Config n) :
    R.input U = algebraMap ℂ (Obs n) R.extracted +
      R.regularRecord.input U + R.exceptionalRecord.input U := by
  have h := R.exact_split U
  simpa [RootedOutputRecord.input,RootedOutputRecord.regularRecord,
    RootedOutputRecord.exceptionalRecord,RootedOutputRecord.regular,
    RootedOutputRecord.packingCorrection,smul_neg] using h

/-- The next-level input arrays retain all regular records and the
actual exceptional correction for every extracted scalar. -/
def residualRecords {n : ℕ} (R : List (RootedOutputRecord n)) :
    List (RootedOutputRecord n) :=
  R.flatMap fun r => if r.extracted=0 then [r] else [r.regularRecord,r.exceptionalRecord]

/-- At each level s the original unmarked cell integration (fixed
same wave/gauge/packing choices) supplies the complete ordered
marked output records before short scalar subtraction. The scalar
output is NOT separately supplied: it is extracted below. -/
structure SeparatedConnectedSteps (tr : Trajectory) (i : ℕ) where
  integrate : ∀ s : ℕ, List (RootedOutputRecord (tr.size i (s+1))) →
    List (RootedOutputRecord (tr.size i s))

def SeparatedConnectedSteps.step {tr : Trajectory} {i : ℕ}
    (A : SeparatedConnectedSteps tr i) (s : ℕ)
    (R : List (RootedOutputRecord (tr.size i (s+1)))) :
    List (RootedOutputRecord (tr.size i s)) :=
  residualRecords (A.integrate s R)

/-- Exact backwards marked recursion, with the same terminal
stencils, all original output records, and no local coincidence
projection. The level arithmetic is mere transport of the carrier. -/
def separatedSweep {tr : Trajectory} {i : ℕ} (A : SeparatedConnectedSteps tr i)
    (s : ℕ) : ∀ d : ℕ, List (RootedOutputRecord (tr.size i (s+d))) →
      List (RootedOutputRecord (tr.size i s))
  | 0,R => R
  | d+1,R => A.step s (separatedSweep A (s+1) d (by
      have he : (s+1)+d=s+(d+1) := by omega
      simpa only [he] using R))

/-- Complete exact step-output roster at the physical level s,
computed by recursively integrating the original terminal word. -/
def separatedOutput {tr : Trajectory} {i : ℕ} (A : SeparatedConnectedSteps tr i)
    (N s : ℕ) (W : List (Raw × Test)) : List (RootedOutputRecord (tr.size i s)) :=
  if h : s<N then A.integrate s
      (separatedSweep A (s+1) (N-(s+1)) (by
        have he : s+1+(N-(s+1))=N := by omega
        simpa only [he] using separatedTerminal tr i N W))
  else []

/-- Actual word source root ledger produced by the original step
output records and the exact Local extraction, not an independent
scalarAtRoot fitting function. The only remaining provider is
the original connected marked integration itself. -/
def separatedScalarExtraction {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {profiles : CalibrationProfile → Test}
    (A : SeparatedConnectedSteps tr i)
    (parity : ∀ N s w (R : RootedOutputRecord (tr.size i s)),
      R ∈ separatedOutput A N s (actualScalarInput tr N q (columns N) (t N) (h N) profiles w) →
      oddSubset w R.labels →
        obsParity (tr.size i s) (R.payload (flatConfig (tr.size i s))) =
          -R.payload (flatConfig (tr.size i s))) :
    ActualScalarExtraction tr i q c columns t h profiles :=
  scalarExtraction_of_rootedOutputs {
    outputs := separatedOutput A
    odd_payload_parity := parity }

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
noncomputable section
local instance : DecidableEq ℂ := Classical.decEq _

def rootedPayload {n : ℕ} (R : List (RootedOutputRecord n))
    (B : Finset ℕ) (o : Site n) (U : Config n) : Obs n :=
  (R.map fun r => if r.labels=B ∧ r.root=o then r.input U else 0).sum

theorem rootedScalar_cons {n : ℕ} (r : RootedOutputRecord n) (R : List (RootedOutputRecord n))
    (B : Finset ℕ) (o : Site n) :
    rootedScalar (r::R) B o =
      (if r.labels=B ∧ r.root=o then r.extracted else 0) + rootedScalar R B o := by
  classical
  by_cases h : r.labels=B ∧ r.root=o <;> simp [rootedScalar,h]

/-- Exact extraction at every literal root and subset of labels.
The residual input is the original masked regular term plus its
exceptional missing-mask correction, preserving both original
label order and root support. -/
theorem rooted_extraction_exact {n : ℕ} (R : List (RootedOutputRecord n))
    (B : Finset ℕ) (o : Site n) (U : Config n) :
    rootedPayload R B o U =
      algebraMap ℂ (Obs n) (rootedScalar R B o)+rootedPayload (residualRecords R) B o U := by
  induction R with
  | nil => simp [rootedPayload,rootedScalar,residualRecords]
  | cons r R ih =>
    rw [rootedScalar_cons]
    simp only [rootedPayload,List.map_cons,List.sum_cons] at ih ⊢
    by_cases hc : r.extracted=0
    · have hres : residualRecords (r::R) = r :: residualRecords R := by
        simp [residualRecords,hc]
      rw [hres]
      simp only [List.map_cons,List.sum_cons,hc,ite_self,zero_add]
      rw [ih]
      abel
    · have hres : residualRecords (r::R) = r.regularRecord :: r.exceptionalRecord :: residualRecords R := by
        simp [residualRecords,hc]
      have he := exact_record_split r U
      rw [hres]
      simp only [List.map_cons,List.sum_cons]
      by_cases hr : r.labels=B ∧ r.root=o
      · rw [if_pos hr,if_pos hr,if_pos (show r.regularRecord.labels = B ∧ r.regularRecord.root = o from hr),
          if_pos (show r.exceptionalRecord.labels = B ∧ r.exceptionalRecord.root = o from hr),map_add,he,ih]
        abel
      · rw [if_neg hr,if_neg hr,if_neg (show ¬(r.regularRecord.labels = B ∧ r.regularRecord.root = o) from hr),
          if_neg (show ¬(r.exceptionalRecord.labels = B ∧ r.exceptionalRecord.root = o) from hr),
          zero_add,zero_add,zero_add,zero_add]
        exact ih

end
end ChargeCalibration


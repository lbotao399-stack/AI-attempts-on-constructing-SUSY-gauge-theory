import RPLimit
import SourceGram
import ScalarCorrection

/-! Actual canonical receiver. The finite-word pairing is evaluated on the
same source hierarchy at both limits, not existentially chosen PSD kernels.
The lattice profile below is the exact Paper.Target expression, not proof
that the physical contact-completed source is its unrestricted limit. -/
noncomputable section
open Filter
open scoped Topology BigOperators SchwartzMap ComplexOrder Matrix
namespace Step18Prep
open Step18.Canonical YM.Analysis

abbrev RawHierarchy := (k : ℕ) → (Fin k → Paper.Field) → JointTest k → ℂ

def Hierarchy.raw (S : Hierarchy) : RawHierarchy := fun k l f => S k l f

def rawGram (S : RawHierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : Word) : ℂ :=
  ∑ m : Fin w.length → Paper.Field, reflectionCoeff R axis w m *
    S (w.length+v.length) (Fin.append m v.labels)
      (P.tensor (reflectedTest axis u w.test) v.test)

def rawHalfGram (S : RawHierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : HalfWord axis u) : ℂ :=
  rawGram S P R axis u w.val v.val

/-- Exact raw target profile. The source contact-completion and normalization
identification is a separate physical/theorem obligation. -/
def targetProfile (N : ℕ+) (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) : RawHierarchy :=
  fun _ l f => Paper.latticeCorrelation (N := N) a β c Z l f

theorem tendsto_rawHalfGram (S : ℕ → RawHierarchy) (L : RawHierarchy)
    (P : JointTensor) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (h : ∀ k l f, Tendsto (fun n => S n k l f) atTop (𝓝 (L k l f)))
    (w v : HalfWord axis u) :
    Tendsto (fun n => rawHalfGram (S n) P R axis u w v) atTop
      (𝓝 (rawHalfGram L P R axis u w v)) := by
  unfold rawHalfGram rawGram
  apply tendsto_finsetSum
  intro m hm
  exact (h _ _ _).const_mul _

/-- Actual Reflection (1) applied to the reflected joint source profiles.
The finite comparison is a genuine input, not a positive-kernel assumption.
The fixed-period and volume limit hypotheses quantify over all joint tests
needed by this formula, including contacts. -/
theorem actualCanonicalPSD_allPeriods
    (Q : ℕ → ℕ → RawHierarchy) (T : ℕ → RawHierarchy) (S : Hierarchy)
    (P : JointTensor) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (hcut : ∀ d k l f, Tendsto (fun j => Q d j k l f) atTop (𝓝 (T d k l f)))
    (hvol : ∀ k l f, Tendsto (fun d => T d k l f) atTop (𝓝 (S k l f)))
    (hcompare : ∀ d m (w : Fin m → HalfWord axis u),
      ∃ (A M : ℕ → ℝ) (C : ℝ), 1 ≤ M 0 ∧
       (∀ j, 3 * M j ≤ M (j+1)) ∧
       ∀ᶠ t in atTop, ∀ᶠ j in atTop,
         ∃ B : Matrix (Fin m) (Fin m) ℂ, B.PosSemidef ∧
           ∀ i l, ‖B i l - rawHalfGram (Q d j) P R axis u (w i) (w l)‖ ≤
                     A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ))) :
    (∀ d, NNKernel (rawHalfGram (T d) P R axis u)) ∧
      NNKernel (halfGram S P R axis u) := by
  exact canonicalScheduleFixedThenVolume
    (fun d j => rawHalfGram (Q d j) P R axis u)
    (fun d => rawHalfGram (T d) P R axis u)
    (rawHalfGram (Hierarchy.raw S) P R axis u)
    (fun d => tendsto_rawHalfGram (Q d) (T d) P R axis u (hcut d))
    (tendsto_rawHalfGram T (Hierarchy.raw S) P R axis u hvol) hcompare

/-- Local core receiver: only finite word families that fit at sufficiently
large selected periods appear in the comparison. Here Local may be the
compactly supported strict-half word subtype. The embedding and actual
fitting property are supplied, not silently inferred from strict support. -/
theorem actualCanonicalLocalPSD {Local : Type}
    (axis : Fin 4) (u : ℝ) (embed : Local → HalfWord axis u)
    (Q : ℕ → ℕ → RawHierarchy) (T : ℕ → RawHierarchy) (S : Hierarchy)
    (P : JointTensor) (R : LabelReflection)
    (hcut : ∀ d k l f, Tendsto (fun j => Q d j k l f) atTop (𝓝 (T d k l f)))
    (hvol : ∀ k l f, Tendsto (fun d => T d k l f) atTop (𝓝 (S k l f)))
    (hcompare : ∀ m (w : Fin m → Local), ∀ᶠ d in atTop,
      ∃ (A M : ℕ → ℝ) (C : ℝ), 1 ≤ M 0 ∧
       (∀ j, 3 * M j ≤ M (j+1)) ∧
       ∀ᶠ t in atTop, ∀ᶠ j in atTop,
         ∃ B : Matrix (Fin m) (Fin m) ℂ, B.PosSemidef ∧
           ∀ i l, ‖B i l - rawHalfGram (Q d j) P R axis u (embed (w i)) (embed (w l))‖ ≤
                     A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ))) :
    NNKernel (fun x y => halfGram S P R axis u (embed x) (embed y)) := by
  apply canonicalEventuallyVolume
    (fun d j x y => rawHalfGram (Q d j) P R axis u (embed x) (embed y))
    (fun d x y => rawHalfGram (T d) P R axis u (embed x) (embed y))
    (fun x y => rawHalfGram (Hierarchy.raw S) P R axis u (embed x) (embed y))
    (fun d x y => tendsto_rawHalfGram (Q d) (T d) P R axis u (hcut d) (embed x) (embed y))
    (fun x y => tendsto_rawHalfGram T (Hierarchy.raw S) P R axis u hvol (embed x) (embed y))
    hcompare

/-- On every plane, positivity of the actual contact-completed hierarchy
follows from the exact source (8)–(10) coefficient congruence. -/
theorem actualCorrectedPlanePSD (S S' : Hierarchy) (P : JointTensor)
    (R : LabelReflection) (axis : Fin 4) (u q : ℝ)
    (h : NNKernel (halfGram S P R axis u))
    (A : HalfWord axis u → HalfWord axis u →₀ ℂ)
    (shift : HalfWord axis q → HalfWord axis u)
    (hid : ∀ x y, halfGram S' P R axis q x y =
      correctedKernel (halfGram S P R axis u) A (shift x) (shift y)) :
    NNKernel (halfGram S' P R axis q) :=
  allPlanesCorrected h A shift _ hid

#print axioms tendsto_rawHalfGram
#print axioms actualCanonicalPSD_allPeriods
#print axioms actualCanonicalLocalPSD
#print axioms actualCorrectedPlanePSD
end Step18Prep

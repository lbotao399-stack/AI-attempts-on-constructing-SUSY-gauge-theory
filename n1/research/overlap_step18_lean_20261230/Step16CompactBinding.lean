import SourceComparisonTail
import Step16Prep.Partition

/-! The main Step16 compact extension (merged research packet #2060)
and the Step18 compact receiver use exactly the same joint-test carrier.
Select the extended hierarchy explicitly by the already formalized
localized-box construction: it is not an unrelated existential S.
The physical compact limit and its localized bounds remain inputs. -/
noncomputable section
open Filter Step16Joint
open scoped Topology SchwartzMap ComplexOrder Matrix
namespace Step18Prep
open Step18.Canonical

/-- Definitional identity of the compact-test carriers. -/
theorem compactTest_type_eq (k : ℕ) : CompactJointTest k = compactTests k := rfl

/-- All field-labeled compact limits and actual translated-box bounds
required by the Step16 extension. -/
structure Step16CompactData where
  limit : (k : ℕ) → (Fin k → Paper.Field) → compactTests k →ₗ[ℂ] ℂ
  order : (k : ℕ) → (Fin k → Paper.Field) → ℕ
  constant : (k : ℕ) → (Fin k → Paper.Field) → ℝ
  nonneg : ∀ k l, 0 ≤ constant k l
  localized : ∀ k l n (f : JointTest k) (M : ℝ), 0 ≤ M →
    (∀ j ≤ order k l, ∀ x, ‖iteratedFDeriv ℝ j
      (fun y => partitionBump k n y * f y) x‖ ≤ M) →
    ‖limit k l (localize k n f)‖ ≤ constant k l * M

def Step16CompactData.hierarchy (d : Step16CompactData) : Hierarchy :=
  fun k l => extendCompactLimit k (d.order k l) (d.limit k l)
     (d.constant k l) (d.nonneg k l) (d.localized k l)

theorem Step16CompactData.hierarchy_agrees (d : Step16CompactData)
    (k : ℕ) (l : Fin k → Paper.Field) (f : CompactJointTest k) :
    d.hierarchy k l f.val = d.limit k l f := by
  exact extendCompactLimit_agrees k (d.order k l) (d.limit k l)
     (d.constant k l) (d.nonneg k l) (d.localized k l) f

/-- The selected Step16 volume limit on every compact test is also the
Step18 full hierarchy restriction, without any noncompact cutoff premise. -/
theorem Step16CompactData.volume_limit (d : Step16CompactData)
    (per : ℕ → CompactHierarchy)
    (h : ∀ k l (f : CompactJointTest k),
      Tendsto (fun p => per p k l f) atTop (𝓝 (d.limit k l f))) :
    ∀ k l (f : CompactJointTest k),
      Tendsto (fun p => per p k l f) atTop (𝓝 (d.hierarchy k l f.val)) := by
  intro k l f
  rw [d.hierarchy_agrees k l f]
  exact h k l f

/-- Build the exact compact reflection receiver from the shared Step16
cutoff/period sequence and selected compact limit. The comparison includes
the extra o_N(1) literal forward-field/plane-shift remainder at fixed t. -/
def Step16CompactData.rpData (d : Step16CompactData)
    (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (Q : ℕ → ℕ → CompactHierarchy) (T : ℕ → CompactHierarchy)
    (hcut : ∀ p k l f, Tendsto (fun j => Q p j k l f) atTop (𝓝 (T p k l f)))
    (hvol : ∀ k l (f : CompactJointTest k),
      Tendsto (fun p => T p k l f) atTop (𝓝 (d.limit k l f)))
    (hcompare : ∀ m (w : Fin m → CompactHalfWord axis u), ∀ᶠ p in atTop,
      ∃ (A M : ℕ → ℝ) (C : ℝ) (E : ℕ → ℕ → ℝ), 1 ≤ M 0 ∧
       (∀ j, 3 * M j ≤ M (j+1)) ∧
       (∀ᶠ t in atTop, Tendsto (E t) atTop (𝓝 0)) ∧
       ∀ᶠ t in atTop, ∀ᶠ j in atTop, ∃ B : Matrix (Fin m) (Fin m) ℂ,
         B.PosSemidef ∧ ∀ i l, ‖B i l - compactRawGram (Q p j) R axis u (w i) (w l)‖ ≤
           A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ)) + E t j) :
    CompactRPSourceData d.hierarchy R axis u where
  cutoff := Q
  period := T
  cutoff_limit := hcut
  volume_limit := d.volume_limit T hvol
  comparison := by
    intro m w
    filter_upwards [hcompare m w] with p hp
    obtain ⟨A,M,C,E,h0,hgrow,hE,hcmp⟩ := hp
    refine ⟨A,M,C+1,h0,hgrow,?_⟩
    exact comparisonAbsorbVanishing (fun j => Matrix.of
      (fun i l => compactRawGram (Q p j) R axis u (w i) (w l))) A M C h0 hgrow E hE hcmp

#print axioms Step16CompactData.rpData
#print axioms compactTest_type_eq
#print axioms Step16CompactData.hierarchy_agrees
#print axioms Step16CompactData.volume_limit
end Step18Prep

import ActualRPLimit
import SchwartzTensor
import VacuumNormalization

/-! Compact-test receiver for Steps 16 → 18. The written cutoff and volume
limits are only needed on compact tests, exactly the carrier of the
Step16 compact-limit construction. The raw finite/period sources are never
extended by an invented value on noncompact tests. The actual full Schwartz
tensor is used only after constructing the compact positivity core. -/

noncomputable section
open Filter
open scoped Topology BigOperators SchwartzMap ComplexOrder Matrix
namespace Step18Prep
open Step18.Canonical YM.Analysis

abbrev CompactJointTest (k : ℕ) := {f : JointTest k // HasCompactSupport f}
abbrev CompactHierarchy := (k : ℕ) → (Fin k → Paper.Field) → CompactJointTest k → ℂ

def compactRestriction (S : Hierarchy) : CompactHierarchy :=
  fun k l f => S k l f.val

/-- The compact test for a reflected word pair is the actual joint product,
including contacts within each half. -/
def compactGramTest {axis : Fin 4} {u : ℝ}
    (w v : CompactHalfWord axis u) :
    CompactJointTest (w.val.val.length + v.val.val.length) :=
  ⟨compactTensor (reflectedTest axis u w.val.val.test) v.val.val.test
      (reflectedTest_hasCompactSupport axis u _ w.property) v.property,
   compactTensor_hasCompactSupport _ _ (reflectedTest_hasCompactSupport axis u _ w.property)
      v.property⟩

def compactRawGram (S : CompactHierarchy) (R : LabelReflection) (axis : Fin 4)
    (u : ℝ) (w v : CompactHalfWord axis u) : ℂ :=
  ∑ m : Fin w.val.val.length → Paper.Field,
      reflectionCoeff R axis w.val.val m *
      S _ (Fin.append m v.val.val.labels) (compactGramTest w v)

theorem compactRawGram_restriction (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : CompactHalfWord axis u) :
    compactRawGram (compactRestriction S) R axis u w v =
      halfGram S actualJointTensor R axis u w.val v.val :=
  compactSourceGram_eq S actualJointTensor R axis u w v

theorem tendsto_compactRawGram (Q : ℕ → CompactHierarchy)
    (S : CompactHierarchy) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (h : ∀ k l f, Tendsto (fun n => Q n k l f) atTop (𝓝 (S k l f)))
    (w v : CompactHalfWord axis u) :
    Tendsto (fun n => compactRawGram (Q n) R axis u w v) atTop
      (𝓝 (compactRawGram S R axis u w v)) := by
  unfold compactRawGram
  apply tendsto_finsetSum
  intro m hm
  exact (h _ _ _).const_mul _

/-- Canonical finite comparison as actually stated on compact tests:
fixed period then cutoff, with a sufficiently large period for each
finite family. There is no noncompact finite-source limit premise. -/
structure CompactRPSourceData (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) where
  cutoff : ℕ → ℕ → CompactHierarchy
  period : ℕ → CompactHierarchy
  cutoff_limit : ∀ d k l f,
    Tendsto (fun j => cutoff d j k l f) atTop (𝓝 (period d k l f))
  volume_limit : ∀ k l f,
    Tendsto (fun d => period d k l f) atTop (𝓝 (S k l f.val))
  comparison : ∀ m (w : Fin m → CompactHalfWord axis u), ∀ᶠ d in atTop,
    ∃ (A M : ℕ → ℝ) (C : ℝ), 1 ≤ M 0 ∧
     (∀ j, 3 * M j ≤ M (j+1)) ∧
     ∀ᶠ t in atTop, ∀ᶠ j in atTop,
       ∃ B : Matrix (Fin m) (Fin m) ℂ, B.PosSemidef ∧
         ∀ i l, ‖B i l - compactRawGram (cutoff d j) R axis u (w i) (w l)‖ ≤
                   A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ))

theorem CompactRPSourceData.positiveCore {S R axis u}
    (d : CompactRPSourceData S R axis u) :
    NNKernel (fun w v : CompactHalfWord axis u =>
      halfGram S actualJointTensor R axis u w.val v.val) := by
  have h := canonicalEventuallyVolume
    (fun p j => compactRawGram (d.cutoff p j) R axis u)
    (fun p => compactRawGram (d.period p) R axis u)
    (compactRawGram (compactRestriction S) R axis u)
    (fun p => tendsto_compactRawGram (d.cutoff p) (d.period p) R axis u (d.cutoff_limit p))
    (tendsto_compactRawGram d.period (compactRestriction S) R axis u d.volume_limit)
    d.comparison
  have he : compactRawGram (compactRestriction S) R axis u =
      (fun w v : CompactHalfWord axis u => halfGram S actualJointTensor R axis u w.val v.val) :=
    funext (fun w => funext (fun v => compactRawGram_restriction S R axis u w v))
  rwa [he] at h

def compactUnitTest : CompactJointTest 0 :=
  ⟨emptyTest, (emptyCompactHalfWord 0 0).property⟩

/-- The SAME selected canonical compact cutoff/volume hierarchy supplies
the unit. Only the degree-zero literal Target comparison is requested.
No separately parameterized final normalization sequence is assumed. -/
theorem CompactRPSourceData.unit {S R axis u}
    (d : CompactRPSourceData S R axis u)
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (c : Paper.SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hden : ∀ p j, Paper.latticeIntegral (N := N p j) (β p j) c (fun _ => 1) ≠ 0)
    (hidentify : ∀ p, Tendsto (fun j =>
      Paper.latticeCorrelation (N := N p j) (a p j) (β p j) c (Z p j) Fin.elim0 emptyTest -
      d.cutoff p j 0 Fin.elim0 compactUnitTest) atTop (𝓝 0)) :
    S 0 Fin.elim0 emptyTest = 1 := by
  have hper : ∀ p, d.period p 0 Fin.elim0 compactUnitTest = 1 := by
    intro p
    have h := (hidentify p).add (d.cutoff_limit p 0 Fin.elim0 compactUnitTest)
    have htarget : (fun j => Paper.latticeCorrelation (N := N p j) (a p j)
          (β p j) c (Z p j) Fin.elim0 emptyTest) = (fun _ : ℕ => (1 : ℂ)) := by
      funext j
      exact Step19Prep.target_empty_correlation _ _ _ _ (hden p j)
    have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop
        (𝓝 (d.period p 0 Fin.elim0 compactUnitTest)) := by
      simpa only [sub_add_cancel, htarget, zero_add] using h
    exact tendsto_nhds_unique hone tendsto_const_nhds
  have h := d.volume_limit 0 Fin.elim0 compactUnitTest
  have he : (fun p => d.period p 0 Fin.elim0 compactUnitTest) = (fun _ : ℕ => (1 : ℂ)) :=
    funext hper
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

#print axioms compactRawGram_restriction
#print axioms tendsto_compactRawGram
#print axioms CompactRPSourceData.positiveCore
#print axioms CompactRPSourceData.unit
end Step18Prep

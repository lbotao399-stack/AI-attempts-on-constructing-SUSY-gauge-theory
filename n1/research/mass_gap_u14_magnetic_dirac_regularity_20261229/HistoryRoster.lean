import Regularity.HistoryLabels

/-!
# Recover the complete countable source from the NativeRows estimates
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualMagneticGraphClosure
open XuGap.ActualFiniteSU2OverlapU01 (Config)
variable {Hist Λ : Type*} {n : ℕ} [NeZero n] {W C : ℝ} {A : Config n}
variable {r : OriginalHistory Hist} {p : PatchChoice} {j : ℕ}
local notation "Rows" => Matrix (FullIndex n) (FullIndex n) ℂ


open XuGap.ActualStationaryNativeRosterCtorRead948
open XuGap.ActualStationaryNativeRosterCtor948
open XuGap.ActualStationaryNativeRosterRead948
open XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
variable {M L R : Type*} {k : ℕ}
local notation "Index" => FullIndex n

open XuGap.ActualStationaryCountableRows948
variable {F : Family (FullIndex n) M L 1} {G : Family (FullIndex n) M R 2} {u : M → ℂ}
variable {d : FullIndex n → FullIndex n → L ⊕ R → ℕ} {w : FullIndex n → FullIndex n → L ⊕ R → Bool}
variable {a b ε : ℝ}

theorem absolute_rows (ha : 0 < a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (rows : NativeRows n Λ b a ε 1) (i j : Index) :
    Summable (fun l => ‖(rows.t i j l).val‖) :=
  term_summable _ _ 1 (a/2) n he he' le_rfl (by positivity) (rows.first i j)
    (rows.second i j) (rows.wind i j)
    (root_cost_summable ha i j _ _ (rows.hr i j) (rows.hc i j) (rows.summable i j))

theorem split_rows (ha : 0 < a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (rows : NativeRows n (L ⊕ R) b a ε 1) (t : rows.t = nativeTerm F G u d w) :
    F.absRead u ∧ G.absRead u := by
  have s (i j : FullIndex n) : Summable (fun l => ‖(nativeTerm F G u d w i j l).val‖) := by
    rw [←t]
    exact absolute_rows ha he he' rows i j
  constructor
  · intro i j
    have v : Function.Injective (Sum.inl : L → L ⊕ R) := by
      intro x y h
      exact Sum.inl.inj h
    apply ((s i j).comp_injective v).congr
    exact fun l => congrArg norm (term1_val F u i j l (d i j (.inl l)) (w i j (.inl l)))
  intro i j
  have v : Function.Injective (Sum.inr : R → L ⊕ R) := by
    intro x y h
    exact Sum.inr.inj h
  apply ((s i j).comp_injective v).congr
  exact fun l => congrArg norm (term2_val G u i j l (d i j (.inr l)) (w i j (.inr l)))

theorem roster_read (ha : 0 < a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (rows : NativeRows n (L ⊕ R) b a ε 1) (t : rows.t = nativeTerm F G u d w) :
    rows.raw = F.read u + G.read u := by
  obtain ⟨f,g⟩ := split_rows ha he he' rows t
  exact same_native_rows F G u d w rows t f g

theorem roster_reality (ha : 0 < a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (rows : NativeRows n (L ⊕ R) b a ε 1) (t : rows.t = nativeTerm F G u d w)
    (h : pairedMarks F u) (k : pairedMarks G u) :
    jReal (jMatrix n) rows.raw := by
  rw [roster_read ha he he' rows t]
  exact jReal_add _ _ _ (paired_read _ _ h) (paired_read _ _ k)

#print axioms XuGap.MagneticGrid.Regularity.absolute_rows
#print axioms XuGap.MagneticGrid.Regularity.split_rows
#print axioms XuGap.MagneticGrid.Regularity.roster_read
#print axioms XuGap.MagneticGrid.Regularity.roster_reality

end XuGap.MagneticGrid.Regularity

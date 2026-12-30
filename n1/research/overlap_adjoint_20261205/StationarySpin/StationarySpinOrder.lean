import StationarySpinIntegration

/-!
# The incoming graph and the physical band width belong to the same step
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open Filter Topology MeasureTheory
variable {σ : HistoryScale} {t : Blocking} {l n N : ℕ} {α ε M : ℝ}
attribute [local instance] cellSide_ne regularHaar_finite regular_compact

def transfers {N : ℕ} (j : Fin N) := N-(j.val+1)

theorem transfers_le (j : Fin N) : transfers j < N := by unfold transfers; omega

theorem transfers_eq (j : Fin N) : transfers j+(j.val+1) = N := Nat.sub_add_cancel j.isLt

def halfAfter (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => joinHalf l (halfAfter l i)

theorem halfAfter_width (l i : ℕ) : oddSide (halfAfter l i) = (oddSide l)^i := by
  induction i with
  | zero => simp [halfAfter,oddSide]
  | succ i ih => rw [halfAfter,side_mul,ih,pow_succ']

def physicalHalf (l : ℕ) {N : ℕ} (j : Fin N) := halfAfter l (transfers j)

theorem physicalHalf_widths (l : ℕ) (j : Fin N) :
    oddSide (physicalHalf l j) = (oddSide l)^(N-(j.val+1)) ∧
    oddSide (joinHalf l (physicalHalf l j)) = (oddSide l)^(N-j.val) := by
  have e : N-j.val = transfers j+1 := by unfold transfers; omega
  exact ⟨halfAfter_width _ _,by rw [side_mul,physicalHalf,halfAfter_width,e,pow_succ']⟩

theorem history_side (h : t.accepts σ) (hL : σ.L = L) (hm : t.side t.depth = m)
    (j : Fin t.depth) :
    t.side (transfers j) = cellSide m L j.val * L := by
  have v := t.sides h (transfers j) (transfers_le j).le
  have e := t.sides h t.depth le_rfl
  rw [hL] at v
  rw [hL,hm] at e
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (hL ▸ σ.positive : 0 < L) (transfers j))
  rw [←v,cellSide_eq,e,←mul_assoc,show L^transfers j * (m*L^j.val) =
    L^transfers j * L^j.val * m by ring,←pow_add]
  have h' : transfers j+j.val+1 = t.depth := by rw [add_assoc,transfers_eq]
  rw [←show L^(transfers j+j.val+1) = L^t.depth from congrArg (L^·) h',pow_succ]
  ring

def levelRows (t : Blocking) (i : ℕ) {n : ℕ} (e : t.side i = n) : FineRows n := e ▸ t.atLevel i

theorem RowInput.paid_level [NeZero n] (p : RowInput n) (h : t.accepts σ)
    {i : ℕ} (hi : i ≤ t.depth) (e : t.side i = n) (g : p.rows = levelRows t i e) :
    p.paid σ.provider.a σ.provider.ceiling := by
  subst n
  have u := t.valid h i hi
  have q := And.intro (show rowBudget _ _ _ from u.1) (show rowBudget _ _ _ from u.2)
  unfold paid
  rw [g]
  exact ⟨_,_,q.1.lower (min_le_left _ _),q.2.lower (min_le_right _ _),le_rfl⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.transfers
#print axioms XuGap.MagneticGrid.SignedCell.transfers_le
#print axioms XuGap.MagneticGrid.SignedCell.transfers_eq
#print axioms XuGap.MagneticGrid.SignedCell.halfAfter
#print axioms XuGap.MagneticGrid.SignedCell.halfAfter_width
#print axioms XuGap.MagneticGrid.SignedCell.physicalHalf
#print axioms XuGap.MagneticGrid.SignedCell.physicalHalf_widths
#print axioms XuGap.MagneticGrid.SignedCell.history_side
#print axioms XuGap.MagneticGrid.SignedCell.levelRows
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid_level

/-!
# A single recursion, evaluated before each successive transfer
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open Filter Topology MeasureTheory
variable {σ : HistoryScale} {t : Blocking} {l n N : ℕ} {α ε M : ℝ}
attribute [local instance] cellSide_ne regularHaar_finite regular_compact

variable [NeZero m] [NeZero L]

def followsHistory (t : Blocking) (p : RowSchedule m L t.depth) :=
  ∀ j, ∃ e : t.side (transfers j) = cellSide m L j.val * L, (p j).rows = levelRows t (transfers j) e

def historySchedule (h : t.accepts σ) (hL : σ.L = L) (hm : t.side t.depth = m) :
    RowSchedule m L t.depth :=
  fun j => RowInput.shortest (levelRows t (transfers j) (history_side h hL hm j))

theorem historySchedule_follows (h : t.accepts σ) (hL : σ.L = L) (hm : t.side t.depth = m) :
    followsHistory t (historySchedule h hL hm) := fun j => ⟨history_side h hL hm j,rfl⟩

theorem followsHistory.paid {p : RowSchedule m L t.depth} (q : followsHistory t p)
    (h : t.accepts σ) (j : Fin t.depth) :
    (p j).paid σ.provider.a σ.provider.ceiling := by
  obtain ⟨e,hj⟩ := q j
  exact (p j).paid_level h (transfers_le j).le e hj

theorem level_initial (t : Blocking) (e : t.side 0 = n) :
    levelRows t 0 e = FineRows.start n := by
  subst n
  rfl

theorem followsHistory.finest {p : RowSchedule m L t.depth} (q : followsHistory t p)
    (j : Fin t.depth) (hj : j.val+1 = t.depth) :
    (p j).rows = FineRows.start (cellSide m L j.val*L) := by
  obtain ⟨e,h⟩ := q j
  have u : transfers j = 0 := by unfold transfers; omega
  have b : ∀ i : ℕ, i = 0 → ∀ v : t.side i = cellSide m L j.val*L,
      levelRows t i v = FineRows.start (cellSide m L j.val*L) := by
    intro i a v
    subst i
    exact level_initial _ _
  exact h.trans (b _ u e)

theorem followsHistory.first_graph {p : RowSchedule m L t.depth} (q : followsHistory t p)
    (j : Fin t.depth) (hj : j.val+1 = t.depth)
    (U : Config (cellSide m L j.val * L)) (ap : Fin 4 → Bool) (k : ℕ) :
    inputGraph (p j) U ap k = 0 := by
  unfold inputGraph
  rw [(p j).initial (q.finest j hj) U ap k]
  rfl

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.followsHistory
#print axioms XuGap.MagneticGrid.SignedCell.historySchedule
#print axioms XuGap.MagneticGrid.SignedCell.historySchedule_follows
#print axioms XuGap.MagneticGrid.SignedCell.followsHistory.paid
#print axioms XuGap.MagneticGrid.SignedCell.level_initial
#print axioms XuGap.MagneticGrid.SignedCell.followsHistory.finest
#print axioms XuGap.MagneticGrid.SignedCell.followsHistory.first_graph

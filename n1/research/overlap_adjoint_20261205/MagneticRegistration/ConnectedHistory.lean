import HistoryCard

/-!
# A single finite ConnectedRows at the original scale and on every link configuration
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

variable {σ : HistoryScale} {t : PrimaryHistory}

def ConnectedRows.enlarge (z : ConnectedRows n M a) {C : ℝ} (h : M ≤ C) :
    ConnectedRows n C a where
  α := z.α
  R := z.R
  t := z.t
  ha := z.ha
  hC := z.hC.trans h
  span := z.span
  left i := (z.left i).trans h
  right j := (z.right j).trans h

theorem PrimaryHistory.nonneg (t : PrimaryHistory) (σ : HistoryScale) :
    0 ≤ σ.provider.terminalCost (t.build σ.L) := by
  rw [Blocking.last_cost]
  exact add_nonneg (GraphPart.nonneg _ _) (GraphPart.nonneg _ _)

def PrimaryHistory.connected (e : t.applies σ) (b : t.side t.depth = n) :
    ConnectedRows n σ.provider.ceiling σ.provider.a :=
  (RootedExpansion.connected σ.provider.ha (t.nonneg σ) (t.finite e b)).enlarge
    (σ.provider.terminal_le _ (t.bound e))

theorem PrimaryHistory.connected_raw (e : t.applies σ) (b : t.side t.depth = n) (A : Config n) :
    (t.connected e b).raw A = ((t.build σ.L).rowsAt b).raw A :=
  (RootedExpansion.connected_raw σ.provider.ha (t.nonneg σ) (t.finite e b) A).trans
    ((t.build σ.L).raw_at b (t.bound e) A)

theorem PrimaryHistory.connected_read (e : t.applies σ) (b : t.side t.depth = n) (A : Config n) :
    (t.connected e b).read A = t.terminal σ b A :=
  congrArg spinAverage (t.connected_raw e b A)

theorem PrimaryHistory.connected_size (e : t.applies σ) (b : t.side t.depth = n)
    (i j : FullIndex n) :
    ((t.connected e b).R i j).card ≤ 3*(slotCount n+(slotCount n)^2) :=
  t.path_count e b i j

theorem TaylorHistory.registered (h : TaylorHistory t σ) (b : t.side t.depth = n) :
    h.matches ∧ ∃ z : ConnectedRows n σ.provider.ceiling σ.provider.a,
      (∀ i j, (z.R i j).card ≤ 3*(slotCount n+(slotCount n)^2)) ∧
      ∀ A, z.raw A = ((t.build σ.L).rowsAt b).raw A ∧ z.read A = t.terminal σ b A :=
  ⟨h.fitted.1,t.connected h.estimates b,t.connected_size h.estimates b,
    fun A => ⟨t.connected_raw h.estimates b A,t.connected_read h.estimates b A⟩⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.PrimaryHistory.nonneg
#print axioms XuGap.MagneticGrid.PrimaryHistory.connected_raw
#print axioms XuGap.MagneticGrid.PrimaryHistory.connected_read
#print axioms XuGap.MagneticGrid.PrimaryHistory.connected_size
#print axioms XuGap.MagneticGrid.TaylorHistory.registered

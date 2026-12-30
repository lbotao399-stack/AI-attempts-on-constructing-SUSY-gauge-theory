import RestoredTransfer

/-!
# The terminal support is bounded independently of the number of blocking steps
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

abbrev restoredPair (n : ℕ) := restoredOrder n 1 ⊕ restoredOrder n 2

def restoredPattern (i j : FullIndex n) : restoredPair n → RootedTerm n :=
  Sum.elim (fun u => (rowAt i j u 1).linear i j)
    (fun u => (rowAt i j u 1).quadratic i j)

theorem FineRows.patterns {p : FineRows n} (h : p.restored) (i j : FullIndex n) :
    Set.range (fun l => (historyPolarized p.first.terms p.second.terms i j l).pattern) ⊆
      Set.range (restoredPattern i j) := by
  rintro _ ⟨l,rfl⟩
  cases l with
  | inl l =>
    obtain ⟨u,e⟩ := h.1 i j l
    refine ⟨Sum.inl u,?_⟩
    change _ = ((p.first.terms i j l).linear i j).pattern
    rw [e]
    rfl
  | inr l =>
    obtain ⟨u,e⟩ := h.2 i j l
    refine ⟨Sum.inr u,?_⟩
    change _ = ((p.second.terms i j l).quadratic i j).pattern
    rw [e]
    rfl

variable {σ : HistoryScale} {t : PrimaryHistory}

theorem PrimaryHistory.support (e : t.applies σ) (b : t.side t.depth = n)
    (i j : FullIndex n) :
    Set.range (fun l => (((t.build σ.L).expandAt b (t.bound e)).t i j l).pattern) ⊆
      Set.range (restoredPattern i j) := by
  subst n
  exact FineRows.patterns (t.restored σ.L t.depth le_rfl) i j

theorem PrimaryHistory.finite (e : t.applies σ) (b : t.side t.depth = n) :
    ((t.build σ.L).expandAt b (t.bound e)).finitePatterns :=
  fun i j => (Set.finite_range (restoredPattern i j)).subset (t.support e b i j)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FineRows.patterns
#print axioms XuGap.MagneticGrid.PrimaryHistory.support
#print axioms XuGap.MagneticGrid.PrimaryHistory.finite

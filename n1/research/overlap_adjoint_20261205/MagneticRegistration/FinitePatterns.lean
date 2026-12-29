import CollectPath

/-!
# The two ordered bounds after exact regrouping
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

def RootedExpansion.finitePatterns (v : RootedExpansion n Λ M a) :=
  ∀ i j, (Set.range fun l => (v.t i j l).pattern).Finite

variable {v : RootedExpansion n Λ M a}

def RootedExpansion.paths (h : v.finitePatterns) (i j : FullIndex n) :=
  (h i j).toFinset

theorem RootedExpansion.path_mem (h : v.finitePatterns) (i j : FullIndex n) (l : Λ) :
    (v.t i j l).pattern ∈ paths h i j :=
  (h i j).mem_toFinset.mpr ⟨l,rfl⟩

theorem RootedExpansion.collected_bound (ha : 0 < a) (h : v.finitePatterns)
    (i j : FullIndex n) :
    ∑ p ∈ paths h i j, (collectPath (v.t i j) p).cost a ≤
      ∑' l, (v.t i j l).cost a := by
  have q := (finite_sections (fun j l => (v.t i j l).cost a)
    (fun _ _ => rooted_nonneg _ _) (v.left i)).1 j
  exact (Finset.sum_le_sum (s:=paths h i j) (fun p _ => path_cost q ha p)).trans_eq
    (partition_weights q (fun l => (v.t i j l).pattern) (paths h i j) (path_mem h i j))

theorem RootedExpansion.collected_span (h : v.finitePatterns)
    (i j : FullIndex n) (p : RootedTerm n) (e : p ∈ paths h i j) :
    joins i j (collectPath (v.t i j) p) := by
  obtain ⟨l,rfl⟩ := (h i j).mem_toFinset.mp e
  exact v.span i j l

def RootedExpansion.connected (ha : 0 < a) (hM : 0 ≤ M) (h : v.finitePatterns) :
    ConnectedRows n M a where
  α := RootedTerm n
  R := paths h
  t i j := collectPath (v.t i j)
  ha := ha
  hC := hM
  span := collected_span h
  left i := (Finset.sum_le_sum (fun j _ => collected_bound ha h i j)).trans
    (finite_sections (fun j l => (v.t i j l).cost a) (fun _ _ => rooted_nonneg _ _) (v.left i)).2
  right j := (Finset.sum_le_sum (fun i _ => collected_bound ha h i j)).trans
    (finite_sections (fun i l => (v.t i j l).cost a) (fun _ _ => rooted_nonneg _ _) (v.right j)).2

theorem RootedExpansion.connected_raw (ha : 0 < a) (hM : 0 ≤ M) (h : v.finitePatterns)
    (A : Config n) : (connected ha hM h).raw A = v.raw A := by
  ext i j
  change ∑ p ∈ paths h i j, ((collectPath (v.t i j) p).eval A).val = _
  simp_rw [path_read]
  exact partition_weights (v.summable ha A i j).of_norm (fun l => (v.t i j l).pattern)
    (paths h i j) (path_mem h i j)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.RootedExpansion.path_mem
#print axioms XuGap.MagneticGrid.RootedExpansion.collected_bound
#print axioms XuGap.MagneticGrid.RootedExpansion.collected_span
#print axioms XuGap.MagneticGrid.RootedExpansion.connected_raw

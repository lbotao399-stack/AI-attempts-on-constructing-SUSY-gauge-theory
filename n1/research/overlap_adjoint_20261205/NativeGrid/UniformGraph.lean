import PatchChoice

/-!
# Uniform theorems for the finite sign and the stationary graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphClosure
open XuGap.ActualMagneticGraphInverse (geomTail)
variable {n : ℕ} [NeZero n] {D W : ℝ} {U : Config n}
variable {G : Matrix (FullIndex n) (FullIndex n) ℂ}
variable {C A B a : ℝ} {r : PatchChoice}

theorem geom_zero (n : ℕ) [NeZero n] :
    geomTail (0 : Matrix (FullIndex n) (FullIndex n) ℂ) = 0 := by
  ext i j
  simp [geomTail]

theorem graph_zero (P : Matrix (FullIndex n) (FullIndex n) ℂ) (self : Pᴴ=P) (sq : P*P=P) :
    graphF P (graphC P 0) = P := by
  rw [graphC,mul_zero,zero_mul,graphF,add_zero,mul_zero,geom_zero,add_zero,mul_one,self,sq]

theorem zero_graph (a : r.late 0 0 n)
    (q : U ∈ patch (reference r.s.ε n) ((n:ℝ)⁻¹^4)) (k : ℕ) :
    terminalGraph k U 0 = sampledH k (seam U) := by
  have b := loss_ready a.2.1
  have p := r.p
  have d : 0 ≤ r.D*(n:ℝ)⁻¹^2 := by positivity
  exact congrArg pullMatrix (graph_zero _ (native_self _ _)
    (native_idem d (r.loops _ U q) (by linarith only [b]) k))

/-- A nonempty patch, every width and every link in the patch. -/
theorem initial_sign :
    ∃ r : PatchChoice, ∃ N, ∀ i l : ℕ, N ≤ l →
      ∀ (n : ℕ) [NeZero n], n = 32*3^i*3^l →
      ∀ U ∈ patch (reference r.s.ε n) ((n:ℝ)⁻¹^4), ∀ k,
        Witness r.s r.c k (3^r.j) U 0 (sampledH k (seam U)) := by
  obtain ⟨r⟩ := patch_choice
  obtain ⟨N,h⟩ := extra_delay r 0 0
  refine ⟨r,N,?_⟩
  intro i l b n _ side U q k
  have e : r.late 0 0 n := by rw [side]; exact h i l b
  rw [←zero_graph e q k]
  exact chosen_graph e q k (zeroStationary n)

/-- The same choice works for all fixed coefficient ceilings. Only
the delay depends on them. The scalar and stationary Taylor arrays
are not asserted to have been obtained by the interacting flow. -/
theorem uniform_graph :
    ∃ r : PatchChoice, ∀ A B C a : ℝ, ∃ N, ∀ i l : ℕ, N ≤ l →
      ∀ (n : ℕ) [NeZero n], n = 32*3^i*3^l →
      ∀ U ∈ patch (reference r.s.ε n) ((n:ℝ)⁻¹^4), ∀ k,
      ∀ t : TaylorRows n A B C a,
        Witness r.s r.c k (3^r.j) U t.matrix (terminalGraph k U t.matrix) := by
  obtain ⟨r⟩ := patch_choice
  refine ⟨r,?_⟩
  intro A B C a
  obtain ⟨N,h⟩ := extra_delay r (rowPrice A B C a) C
  refine ⟨N,?_⟩
  intro i l b n _ side U q k t
  have e : r.late (rowPrice A B C a) C n := by rw [side]; exact h i l b
  exact chosen_graph e q k (fromRows t e.2.2)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.geom_zero
#print axioms XuGap.MagneticGrid.graph_zero
#print axioms XuGap.MagneticGrid.zero_graph
#print axioms XuGap.MagneticGrid.initial_sign
#print axioms XuGap.MagneticGrid.uniform_graph

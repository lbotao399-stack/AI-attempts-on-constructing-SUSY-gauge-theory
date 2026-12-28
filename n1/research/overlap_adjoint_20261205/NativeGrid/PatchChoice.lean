import NativeWitness

/-!
# One torus, frequency and denominator constant before any choice of width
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
structure PatchChoice where
  s : Selection
  D : ℝ
  p : 0 < D
  loops : ∀ (n : ℕ) [NeZero n] (U : Config n),
    U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4) →
      XuGap.MagneticGrid.loops (seam U) (D*(n:ℝ)⁻¹^2)
  j : ℕ
  probes : s.J ≤ ((3^j:ℕ):ℝ)
  c : ℝ
  hc : 0 < c
  small : 192*c ≤ s.ε
  chart : c ≤ 1/5832

theorem patch_choice : Nonempty PatchChoice := by
  obtain ⟨s⟩ := choice_exists
  obtain ⟨D,p,h⟩ := patch_loops s.ε
  obtain ⟨j,b⟩ := power_frequency s
  have t := s.shift.1
  exact ⟨⟨s,D,p,h,j,b,min (s.ε/192) (1/5832),lt_min (by positivity) (by norm_num),
    by linarith only [min_le_left (s.ε/192) (1/5832 : ℝ)],min_le_right _ _⟩⟩

def PatchChoice.late (r : PatchChoice) (W C : ℝ) (n : ℕ) : Prop :=
  ready r.s (totalPrice r.D W) n (3^r.j) ∧ nativeTime r.D W n ∧ 2*C ≤ n

theorem extra_delay (r : PatchChoice) (W C : ℝ) :
    ∃ N, ∀ i l : ℕ, N ≤ l → r.late W C (32*3^i*3^l) := by
  obtain ⟨L,a⟩ := original_sizes r.s (totalPrice r.D W) r.j r.probes
  obtain ⟨M,b⟩ := native_delay r.D W
  obtain ⟨T,c⟩ := exists_nat_gt (2*C)
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (max M T) (by decide : 1<(3:ℕ))
  refine ⟨max L k,?_⟩
  intro i l hl
  have e : 3^k ≤ (3:ℕ)^l := Nat.pow_le_pow_right (by decide) (by omega)
  have f : max M T ≤ 32*3^i*3^l :=
    h.le.trans (e.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  exact ⟨a i l (by omega),b _ (by omega),c.le.trans (Nat.cast_le.mpr (by omega))⟩

variable {r : PatchChoice} {C : ℝ}

theorem chosen_graph (a : r.late W C n)
    (q : U ∈ patch (reference r.s.ε n) ((n:ℝ)⁻¹^4)) (k : ℕ) (b : Stationary G W) :
    Witness r.s r.c k (3^r.j) U G (terminalGraph k U G) :=
  native_witness r.p.le (r.loops n U q) a.2.1 b a.1 q r.hc r.small k

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.patch_choice
#print axioms XuGap.MagneticGrid.extra_delay
#print axioms XuGap.MagneticGrid.chosen_graph

import PositiveMass.Offsets

/-! Finite scalar stencils at arbitrary locations and with arbitrary finite-cutoff coefficients. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass

def sampled (z : Subtraction) : Prop :=
  (∀ i N f, IsLinearMap ℂ (fun V => z i N V f)) ∧
  ∀ i N n, ∀ V ∈ Label.dim n, ∃ (ι : Type) (_ : Fintype ι)
    (c : ι → ℂ) (x : ι → E4) (γ : ι → List (Fin 4)),
    (∀ j, (γ j).length ≤ n) ∧ ∀ f, z i N V f = ∑ j, c j * profile (γ j) f (x j)

theorem sampled.local_bound (h : sampled z) (i N n B : ℕ) {V : Label}
    (hv : V ∈ Label.dim n) :
    Box (z i N V '' tests n B) := by
  obtain ⟨ι,hι,c,x,γ,hγ,hf⟩ := h.2 i N n V hv
  apply (disk (∑ j, ‖c j‖ * (B : ℝ))).mono
  rintro _ ⟨f,ht,rfl⟩
  change ‖z i N V f‖ ≤ _
  rw [hf]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((profile_norm _ _ _).trans (ht _ (hγ j))) (norm_nonneg _)

theorem sampled.scalar (h : sampled z) : LocalScalar z :=
  fun i N n B => universal (fun f => IsLinearMap.mk' _ (h.1 i N f))
    fun _ hv => h.local_bound i N n B (basis_mem hv)

theorem LocalScalar.sum {ι : Type} [Fintype ι] {z : ι → Subtraction}
    (h : ∀ j, LocalScalar (z j)) : LocalScalar (fun i N V f => ∑ j, z j i N V f) := by
  intro i N n B
  exact finite_sum Finset.univ (fun j (p : Mark) => z j i N p.1 p.2) fun j _ => h j i N n B

theorem LocalScalar.shift (h : LocalScalar z) (v : ℕ → ℕ → E4) :
    LocalScalar (fun i N V f => z i N V (shiftT (v i N) f)) := by
  intro i N n B
  apply (h i N n B).mono
  rintro _ ⟨⟨V,f⟩,⟨hV,hf⟩,rfl⟩
  exact ⟨(V,shiftT (v i N) f),⟨hV,fun j hj => (shiftT_norm _ _ _).trans (hf j hj)⟩,rfl⟩

#print axioms PositiveMass.sampled
#print axioms PositiveMass.sampled.local_bound
#print axioms PositiveMass.sampled.scalar
#print axioms PositiveMass.LocalScalar.sum
#print axioms PositiveMass.LocalScalar.shift

end PositiveMass
end

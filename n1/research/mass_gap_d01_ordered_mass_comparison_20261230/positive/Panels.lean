import PositiveMass.Hull
import PositiveMass.Finite
import LatticeDag.Ordered.Bridge

/-! Uniform control of bilinear readings on labels and tests. -/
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

def tests (n B : ℕ) : Set Test :=
  {f | ∀ j ≤ n, SchwartzMap.seminorm ℂ 0 j f ≤ B}

def panel (n B : ℕ) : Set Mark :=
  {p | hull n B p.1 ∧ p.2 ∈ tests n B}

def rows (n B k : ℕ) : Set Word :=
  {w | w.length ≤ k ∧ ∀ p ∈ w, p ∈ panel n B}

theorem universal {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : Test → Label →ₗ[ℂ] V)
    (h : ∀ W ∈ basisSet n, Box ((fun f => F f W) '' tests n B)) :
    Box ((fun p : Mark => F p.2 p.1) '' panel n B) := by
  obtain ⟨ι,hι,x,hx⟩ := alternatives (basisSet n)
    (fun W => (fun f => F f W) '' tests n B) h
  refine ⟨ι,inferInstance,fun i => ((B : ℂ) * (basisSet n).card) • x i,?_⟩
  rintro L _ ⟨⟨W,f⟩,⟨hw,hf⟩,rfl⟩
  refine (hw (L.comp (F f))).trans ?_
  have hb : ∀ Y ∈ basisSet n,
      ‖(L.comp (F f)) Y‖ ≤ ∑ j, ‖L (x j)‖ :=
    fun Y hy => hx L _ ⟨Y,hy,⟨f,hf,rfl⟩⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (Nat.cast_nonneg B)).trans ?_
  simp only [map_smul, norm_smul, norm_mul, Complex.norm_natCast, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, mul_assoc, le_refl]

#print axioms PositiveMass.tests
#print axioms PositiveMass.panel
#print axioms PositiveMass.rows
#print axioms PositiveMass.universal

end PositiveMass
end

import PositiveMass.Samples
import PositiveMass.Band

/-! The finite translation average in Translations §2, applied separately to each one-label subtraction. -/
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
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {cap : ℕ → ℝ}

abbrev GridSize := ℕ → ℕ → ℕ

abbrev Reps (q : GridSize) :=
  ∀ i N, (Fin 4 → Fin (q i N)) → E4

def average (z : Subtraction) (q : GridSize) (v : Reps q) : Subtraction :=
  fun i N V f => ((q i N : ℂ)^4)⁻¹ * ∑ a, z i N V (shiftT (v i N a) f)

theorem count_reps (m : ℕ) : Fintype.card (Fin 4 → Fin m) = m^4 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem unchanged {q : GridSize} (v u : Reps q) (i N : ℕ)
    (σ : Equiv.Perm (Fin 4 → Fin (q i N))) (V : Label) (f : Test)
    (h : ∀ j, z i N V (shiftT (u i N j) f) = z i N V (shiftT (v i N (σ j)) f)) :
    average z q u i N V f = average z q v i N V f := by
  unfold average
  exact congrArg (_ * ·) (Fintype.sum_equiv σ _ _ h)

theorem LocalScalar.average (h : LocalScalar z) (q : GridSize) (v : Reps q) :
    LocalScalar (PositiveMass.average z q v) := by
  intro i N n B
  let F := fun a (p : Mark) => z i N p.1 (shiftT (v i N a) p.2)
  have hb : ∀ j ∈ Finset.univ, Box (F j '' panel n B) :=
    fun j _ => h.shift (fun _ _ => v i N j) i N n B
  refine ((point (((q i N : ℂ)^4)⁻¹)).scale (finite_sum Finset.univ F hb)).mono ?_
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,rfl,_,⟨p,hp,rfl⟩,rfl⟩

def averaged (D : Notes tr) (q : GridSize) (v : Reps q) : Notes tr :=
  {D with z := average D.z q v}

theorem averaged_interval (hD : sampled D.z) (hX : sampled X.z)
    (q : GridSize) (v : Reps q) (hc : ∀ N, 0 < cap N) :
    ∃ r : ℕ → ℝ, (∀ N, 0 < r N ∧ r N < cap N) ∧
      ∀ m : ℕ → ℕ → ℝ, ∀ h₀ : ∀ i N, 0 ≤ m i N, (∀ i N, m i N ≤ r N) →
        ∃ hl : admissible tr m,
          controls (retune (averaged D q v) m h₀ hl) (retune (averaged X q v) m h₀ hl) := by
  obtain ⟨r,hr,hp⟩ := band (D := averaged D q v) (X := averaged X q v)
    (hD.scalar.average q v) (hX.scalar.average q v) hc
    (A := fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  refine ⟨r,hr,fun m h₀ hm => ?_⟩
  obtain ⟨hl,_,h⟩ := hp m h₀ hm
  exact ⟨hl,h⟩

#print axioms PositiveMass.GridSize
#print axioms PositiveMass.Reps
#print axioms PositiveMass.average
#print axioms PositiveMass.count_reps
#print axioms PositiveMass.unchanged
#print axioms PositiveMass.LocalScalar.average
#print axioms PositiveMass.averaged
#print axioms PositiveMass.averaged_interval

end PositiveMass
end

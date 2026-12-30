import SectorRunning.Spectrum
import SectorFourth.Products

/-! Two common spacetime tests represent a pair and its reflected product. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

def extendTests (g : Fin 2 → Test) : Fin 4 → Test :=
  ![bar (g 1),bar (g 0),g 0,g 1]

def listOf {k : ℕ} (T : Theory) (v : Fin k → T.L) (g : Fin k → Test) : Block T :=
  List.ofFn fun i => (v i,g i)

def CompactPair (P : PairProfile) (g : ℕ → Fin 2 → Test) : Prop :=
  (∀ n j, HasCompactSupport (g n j)) ∧
    ∀ T : Theory, Fields T → T.U.SpectrumIn forwardCone →
      (∀ (v : Fin 2 → T.L) F, Continues T v F →
        Tendsto (fun n => vev T (listOf T v (g n))) atTop (𝓝 (smear F P.f))) ∧
      (∀ (v : Fin 4 → T.L) F, Continues T v F →
        Tendsto (fun n => vev T (listOf T v (extendTests (g n)))) atTop
          (𝓝 (smear F P.doubled)))

def Approximation : Prop := ∀ P : PairProfile, ∃ g, CompactPair P g

theorem bounded_pair (v w : T.L) {g : Fin 2 → Test} (hg : ∀ i, HasCompactSupport (g i)) :
    bounded (listOf T ![v,w] g) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hg i

theorem adjoint_pair {v w : T.L} (hv : T.star v = w) (hw : T.star w = v)
    (g : Fin 2 → Test) :
    listOf T (twice v w) (extendTests g) = square T (listOf T ![v,w] g) := by
  simp [listOf, twice, extendTests, square, dagger, SectorFourth.flip, List.ofFn_succ,hv,hw]

#print axioms SectorRunning.extendTests
#print axioms SectorRunning.listOf
#print axioms SectorRunning.CompactPair
#print axioms SectorRunning.Approximation
#print axioms SectorRunning.bounded_pair
#print axioms SectorRunning.adjoint_pair

end SectorRunning
end

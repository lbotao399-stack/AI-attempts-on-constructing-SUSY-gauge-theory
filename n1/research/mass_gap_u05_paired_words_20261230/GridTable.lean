import PairedWords.JetReflection
import PairedWords.GridOrigin

/-! A single underlying subtraction may be presented in the four recentered charts. All four averages agree at each finite cutoff. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}
open TwistedVacuum
variable {n : ℕ} [NeZero n]

def JetTable.offset (K : JetTable n) (d : Fin 4 → ℤ) : JetTable n where
  orders := K.orders
  entry V x γ := K.entry V (shiftSite d x) γ

theorem JetTable.period_offset (K : JetTable n) (h : K.Period m V) (u : Fin 4 → ℤ) :
    (K.offset u).Period m V := by
  intro γ hγ d x
  simp only [offset,shifts_comp]
  rw [add_comm,← shifts_comp]
  exact h γ hγ d _

theorem JetTable.average_offset (K : JetTable n) (u : Fin 4 → ℤ) :
    (K.offset u).average = K.average := by
  simp only [offset,average]
  congr 1
  funext V x γ
  exact mean_equiv (shiftSite u) (fun y => K.entry V y γ)

def aligned (K : TableFamily tr) (r : ℕ → ℕ) (μ : Fin 4) : TableFamily tr :=
  fun i N => (K i N).offset (anchor μ (r N))

theorem aligned_average (K : TableFamily tr) (r : ℕ → ℕ) (μ : Fin 4) :
    averaged (aligned K r μ) = averaged K := by
  funext i N
  exact (K i N).average_offset _

structure JetTable.Rule (K : JetTable n) (r : ℕ) (μ : Fin 4) (V W : Label) : Prop where
  period : K.Period (2*r+1) V
  orders : K.orders W = K.orders V
  image : ∀ x, ∀ γ ∈ K.orders V,
    K.entry W (gridFlip μ r x) γ =
      LatticeDag.Symmetry.sign (μ-1) γ * conj (K.entry V x γ)

theorem JetTable.Rule.mirror {K : JetTable n} {r : ℕ} {W : Label} (h : K.Rule r μ V W) :
    (K.offset (anchor μ r)).Mirror μ V W := by
  refine ⟨h.orders,fun x γ hγ => ?_⟩
  have he := h.image (shiftSite (anchor μ r) x) γ hγ
  rw [gridFlip_shift] at he
  exact he

#print axioms PairedWords.JetTable.offset
#print axioms PairedWords.JetTable.period_offset
#print axioms PairedWords.JetTable.average_offset
#print axioms PairedWords.aligned
#print axioms PairedWords.aligned_average
#print axioms PairedWords.JetTable.Rule
#print axioms PairedWords.JetTable.Rule.mirror

end PairedWords
end

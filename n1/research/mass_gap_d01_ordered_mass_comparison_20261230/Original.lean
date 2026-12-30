import OrderedMass.Budget
import OrderedMass.Windows

/-! One common vacuum counterterm for a class of words on the unmodified lattices. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}
variable {φ : ℂ → ℂ} {a b : ℝ} {S : Word → Prop}

def vacuumPath (tr : Trajectory) (i N : ℕ) : ℂ → ℂ :=
  empty (tr.size i N) (tr.β i N) (tr.m i N)

def multiplier (tr : Trajectory) (i N : ℕ) (φ : ℂ → ℂ) : ℂ → ℂ :=
  discount (vacuumPath tr i N) φ

def vacuumInput (tr : Trajectory) (i N : ℕ) (φ : ℂ → ℂ) (b : ℝ) : Prop :=
  DiffContOnCl ℂ φ (Metric.ball 0 2) ∧
    Budget b (change (multiplier tr i N φ) (vacuumPath tr i N))

def wordInput (R : Renormalization tr) (z : Subtraction) (D : Notes tr)
    (i N : ℕ) (φ : ℂ → ℂ) (a K : ℝ) (w : Word) : Prop :=
  ∃ A ∈ mix (tr.size i N) 2, A 0 = product D.R D.z i N w ∧ A 1 = product R z i N w ∧
    ‖multiplier tr i N φ 0 * amplitude (tr.β i N) (tr.m i N) A 0‖ ≤ K ∧
    Budget a (change (multiplier tr i N φ) (amplitude (tr.β i N) (tr.m i N) A))

theorem vacuum_center (tr : Trajectory) (i N : ℕ) :
    vacuumPath tr i N 0 = vac (massless tr) i N :=
  partition_zero _ _

theorem multiplier_center (hv : vac (massless tr) i N ≠ 0) (φ : ℂ → ℂ) :
    multiplier tr i N φ 0 * vacuumPath tr i N 0 = 1 :=
  discount_zero φ ((vacuum_center tr i N).trans_ne hv)

theorem original_test (hv : vac (massless tr) i N ≠ 0) (hb : b ≤ 1 / 2)
    (h : vacuumInput tr i N φ b) (hw : wordInput R z D i N φ a K w) :
    WordTest R z D i N w (a + K*b) := by
  obtain ⟨A,hA,h₀,h₁,hK,ha⟩ := hw
  refine ⟨2,A,multiplier tr i N φ,hA,h₀,h₁,?_⟩
  exact budget_payment (discount_regular _ h.1) (amplitude_regular _ _ hA)
    (empty_regular _ _ _) (multiplier_center hv φ) hK ha h.2 hb

theorem original_bound (hv : vac (massless tr) i N ≠ 0) (hw : wordInput R z D i N φ a K w) :
    ‖wordO D.R D.z i N w‖ ≤ K := by
  obtain ⟨A,hA,h₀,_,hK,_⟩ := hw
  have he := normalized_real (tr.β i N) (tr.m i N) hA 0
  rw [Complex.ofReal_zero, zero_mul, h₀] at he
  rw [normalized_center _ (multiplier_center hv φ)] at hK
  rw [product_expect]
  exact he.symm ▸ hK

#print axioms OrderedMass.vacuumPath
#print axioms OrderedMass.multiplier
#print axioms OrderedMass.vacuumInput
#print axioms OrderedMass.wordInput
#print axioms OrderedMass.vacuum_center
#print axioms OrderedMass.multiplier_center
#print axioms OrderedMass.original_test
#print axioms OrderedMass.original_bound

end OrderedMass
end

import MassBridge.Restore

/-! The positive sea bounds the normalized word directly, with no loss from an auxiliary partition. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}
open GoT
variable {w p q : Word} {A B L : SeriesWord} {j' : ℕ}

theorem own_bound (he : Even n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (β : ℝ) {B : ℝ} (x : ∀ U, weighted m (P U) ≤ B) :
    ‖expect β m P‖ ≤ B := by
  change ‖linkRead β (sharpValue P m) / denominator (n:=n) β m‖ ≤ B
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (same_nonzero he p b β)),mul_comm]
  exact (segment_integral he g p b p.le le_rfl β).trans (seaCost_sup he g p b x β)

def floating (D : Notes tr) (i : ℕ) (μ : Fin 4) (L : SeriesWord) (N j : ℕ) :=
  massWord D i N (shifted (PairedWords.delta tr μ N) j L)

def Norms (D : Notes tr) (i : ℕ) (μ : Fin 4) (K : Label → ℕ) : Prop :=
  ∀ L : SeriesWord, Gain tr (costOf K L) (depth L) (floating D i μ L)

theorem floating_bound (f : Floor tr i) (p : Powers D i (tr.m i) K) (μ : Fin 4) :
    Norms D i μ K := by
  refine fun L => ⟨1,zero_le_one,?_⟩
  filter_upwards [f.band,p.words μ L] with N b h j
  rw [floating,read_insert,one_mul]
  exact own_bound (tr.lattice i N).even (inserted_good D i N _) b.1 b.2.le _ (h j)

theorem float_shift (D : Notes tr) (i : ℕ) (μ : Fin 4) (L : SeriesWord) :
    firstDiff (floating D i μ L) = floating D i μ (progressed L) - floating D i μ L := by
  funext N j
  simp only [firstDiff,floating,Pi.sub_apply,progress_eval]

#print axioms MassBridge.own_bound
#print axioms MassBridge.floating
#print axioms MassBridge.Norms
#print axioms MassBridge.floating_bound
#print axioms MassBridge.float_shift

end MassBridge
end

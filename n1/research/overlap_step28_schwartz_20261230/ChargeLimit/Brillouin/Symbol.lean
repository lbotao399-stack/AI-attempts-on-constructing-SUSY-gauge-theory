import ChargeLimit.Brillouin.Product
import ChargeLimit.FSHighBound
import ChargeLimit.IRSpinSmooth

/-! The symbol on the fixed unit Brillouin cube in period units. The Wilson radius stays bounded below by one. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}

def angle (p : Space) : Dispersion.Momentum := (2*Real.pi) • p.ofLp

def symbol (p : Space) := scalar (phase (angle p)) / 2

def value (m : ℝ) (p : Space) := MassBound.factor m (symbol p)

def mode (m : ℝ) (p : Space) := Real.log (value m p)

lemma symbol_mem (p : Space) : symbol p ∈ Icc (0:ℝ) 1 := by
  have hh := (Dispersion.phase_unitary (angle p)).norm_eq
  have hn : (0:ℝ) ≤ ∑ i, Dispersion.vector (phase (angle p)) i ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold symbol
  exact ⟨div_nonneg (Dispersion.even_bound _).1 (by norm_num),
    by nlinarith only [hh,hn,sq_nonneg (scalar (phase (angle p))-2)]⟩

lemma value_range (hm : m ∈ Icc (0:ℝ) 1) (p : Space) :
    symbol p ≤ value m p ∧ value m p ≤ 1 := by
  have hu := (symbol_mem p).2
  have h₁ := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hu)
  have h₂ := mul_le_of_le_one_right (MassBound.complement hm.1 hm.2) hu
  unfold value MassBound.factor
  constructor <;> linarith only [h₁,h₂]

lemma angle_zone (hp : p ∈ closedCube) (i : Fin 4) : |angle p i| ≤ Real.pi := by
  change |2*Real.pi*p i| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  nlinarith only [Real.pi_pos,hp i]

end ChargeLimit.Brillouin

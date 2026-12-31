import ThermalWords.SameNormalization

/-! A sufficient condition involving only the comparison diagonals, explicit smoothing costs and integrated scalar responses. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}

def ResponseBounds (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ β' u C : ℝ,
    0 ≤ β' ∧ 0 ≤ u ∧ Size (1 : Config (tr.size i N) → Obs (tr.size i N)) C ∧
    (∀ x, ‖thermalMean β' u 0 (packet D i N μ (W x) (W x))‖ ≤ K) ∧
    ∀ x y, ∃ B, Size (packet D i N μ (W x) (W y)) B ∧
      estimate (tr.β i N) β' u 0 B C (packet D i N μ (W x) (W y)) ≤
        ε * ‖denominatorA tr i N‖

theorem diagonal_norm {x y d : ℂ} {K : ℝ} (h : ‖x - d*y‖ ≤ 1 * ‖d‖) (b : ‖y‖ ≤ K) :
    ‖x‖ ≤ (K+1)*‖d‖ := by
  refine (norm_le_norm_add_norm_sub (d*y) x).trans ?_
  rw [norm_mul,add_mul,mul_comm K,norm_sub_rev]
  exact add_le_add (mul_le_mul_of_nonneg_left b (norm_nonneg _)) h

theorem ResponseBounds.heat (h : ResponseBounds D i μ W) : HeatApproximation D i μ W := by
  obtain ⟨K,hk,k1⟩ := h
  constructor
  · refine ⟨K+1,by linarith,?_⟩
    filter_upwards [k1 1 zero_lt_one,even_lattice tr i] with N hN he x
    obtain ⟨β',u,C,_,hu,q,hdiag,hp⟩ := hN
    obtain ⟨b,p,hb⟩ := hp x x
    have b1 := (packet_error D i N μ (W x) (W x) he β' hu p q).trans hb
    rw [original_entry]
    exact diagonal_norm b1 (hdiag x)
  · intro ε heps
    filter_upwards [k1 ε heps,even_lattice tr i] with N hN he
    obtain ⟨β',u,C,hβ,hu,q,_,hp⟩ := hN
    obtain ⟨c,hc,t⟩ := same_factor tr i N he β' u
    refine ⟨β',u,0,c,hβ,hu,hc,?_⟩
    intro x y
    obtain ⟨b,p,hb⟩ := hp x y
    rw [← t]
    exact (packet_error D i N μ (W x) (W y) he β' hu p q).trans hb

def ResponseTest (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → ResponseBounds D i μ W

theorem reflection_of_response (p : NumberData D z) (v : Conventions D)
    (h : ResponseTest D) : ReflectionPositiveO D :=
  p.transfer v (h.mono fun _ hi μ δ hd k W hw => (hi μ δ hd k W hw).heat)

#print axioms ThermalWords.ResponseBounds
#print axioms ThermalWords.diagonal_norm
#print axioms ThermalWords.ResponseBounds.heat
#print axioms ThermalWords.ResponseTest
#print axioms ThermalWords.reflection_of_response

end ThermalWords
end

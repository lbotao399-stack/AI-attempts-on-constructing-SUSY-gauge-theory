import ThermalWords.CommonTime

/-! A sufficient comparison test in terms of normalized diagonal sizes and signed integrated insertions. -/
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
open scoped ComplexOrder

def SignedBound (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ N in atTop,
    ∃ β' u : ℝ, PreparedTest D i N μ W B r β' u

theorem small_scale {ε : ℝ} (he : 0 < ε) (hb : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * (B+3) ≤ ε := by
  have hp : 0 < B+3 := by linarith
  exact ⟨min 1 (ε/(B+3)),lt_min one_pos (div_pos he hp),min_le_left _ _,
    (le_div_iff₀ hp).mp (min_le_right _ _)⟩

theorem SignedBound.heat (h : SignedBound D i μ W) (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) : HeatApproximation D i μ W := by
  obtain ⟨B,hb,b⟩ := h
  have pos := mean_positive p hd hw
  constructor
  · refine ⟨B+(B+3),by linarith,?_⟩
    filter_upwards [b 1 one_pos le_rfl,even_lattice tr i,pos] with N hN he hp x
    obtain ⟨β',u,t⟩ := hN
    have g := hp β' t.1 u t.2.1
    have k := t.bound he g one_pos le_rfl x x
    rw [one_mul] at k
    refine (norm_le_norm_add_norm_sub (denominatorA tr i N *
      meanGrid D i N μ W β' u x x) _).trans ?_
    rw [norm_sub_rev,norm_mul,add_mul,mul_comm B]
    exact add_le_add (mul_le_mul_of_nonneg_left (sharp_diagonal ((gram_iff _).mpr g)
      t.2.2.1 x x) (norm_nonneg _)) k
  · intro ε hε
    obtain ⟨r,hr,hr',hr''⟩ := small_scale hε hb
    filter_upwards [b r hr hr',even_lattice tr i,pos] with N hN he hp
    obtain ⟨β',u,t⟩ := hN
    obtain ⟨c,hc,q⟩ := same_factor tr i N he β' u
    refine ⟨β',u,0,c,t.1,t.2.1,hc,?_⟩
    intro x y
    have k := t.bound he (hp β' t.1 u t.2.1) hr hr' x y
    rw [← q]
    rw [original_entry] at k
    exact k.trans (mul_le_mul_of_nonneg_right hr'' (norm_nonneg _))

def SignedTest (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → SignedBound D i μ W

theorem reflection_of_signed (p : NumberData D z) (v : Conventions D)
    (h : SignedTest D) : ReflectionPositiveO D :=
  p.transfer v (h.mono fun _ hi μ δ hd k W hw => (hi μ δ hd k W hw).heat p hd hw)

#print axioms ThermalWords.SignedBound
#print axioms ThermalWords.small_scale
#print axioms ThermalWords.SignedBound.heat
#print axioms ThermalWords.SignedTest
#print axioms ThermalWords.reflection_of_signed

end ThermalWords
end

import MassBridge.Residual

/-! Field growth requires only a lower bound on the mass and the original filtration. -/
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
open LatticeDag.Symmetry
variable {e h j' : ℕ}

theorem letter_growth (q : Window tr M) (l : List Factor) :
    Grows tr (fun N => wordCap (tr.a N) (M N) l) :=
  ((growth_const tr _).mul (q.root.pow _)).mul
    ((spacing_power tr _).mul (growth_const tr _))

theorem poly_growth (i : ℕ) (q : Window tr M) (R : Renormalization tr) (h : V ∈ Label.dim e)
    (γ : List (Fin 4)) :
    Grows tr (fun N => rawCap (tr.a N) (M N) e (R.ren i N V γ)) :=
  growth_sum (allowed e)
    (fun l N => ‖coeff l (R.ren i N V γ)‖ * wordCap (tr.a N) (M N) l) fun l _ =>
      (ren_growth R i h γ l).mul (letter_growth q l)


theorem profile (i : ℕ) (q : Window tr M) (R : Renormalization tr) (h : V ∈ Label.dim e) :
    Grows tr (fieldCap R i V e M) :=
  growth_sum (derivatives e)
    (fun γ N => rawCap (tr.a N) (M N) e (R.ren i N V γ)) fun γ _ => poly_growth i q R h γ

#print axioms MassBridge.letter_growth
#print axioms MassBridge.poly_growth
#print axioms MassBridge.profile

end MassBridge
end

import MassBridge.PlacedForm

/-! Reuse the complete field coefficients and scalar from the notes on the original residual-mass trajectory. -/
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

def restore (D : Notes tr) : Renormalization tr :=
  ⟨D.R.ren,D.R.ren_dim,D.R.ren_bound⟩

def massWord (D : Notes tr) (i N : ℕ) (w : Word) :=
  wordO (restore D) D.z i N w

theorem read_insert (D : Notes tr) (i N : ℕ) (w : Word) :
    massWord D i N w = expect (tr.β i N) (tr.m i N) (BoundaryWords.inserted D i N w) := by
  unfold massWord wordO BoundaryWords.inserted
  congr 1
  funext U
  rw [Pi.list_prod_apply,List.map_map]
  rfl

theorem mass_sub (h : Conventions D) (i N : ℕ)
    (V : Label) (φ ψ : Test) (p q : Word) :
    massWord D i N (p ++ (V,φ-ψ)::q) =
      massWord D i N (p ++ (V,φ)::q) - massWord D i N (p ++ (V,ψ)::q) := by
  simp only [read_insert]
  rw [insert_sub _ _ _ h]
  simpa using LatticeDag.BoundsSplit.expect_sub (tr.β i N) (tr.m i N)
    (inserted_good D i N (p ++ (V,φ)::q)) (inserted_good D i N (p ++ (V,ψ)::q)) 1

theorem translate_word (p : NumberData D z) (i N : ℕ) (d : Fin 4 → ℤ) (w : Word)
    (e : ∀ a ∈ w, InBox tr i a.2)
    (g : ∀ a ∈ w, InBox tr i (shiftT (latticeVec tr N d) a.2)) :
    massWord D i N (shiftList (latticeVec tr N d) w) = massWord D i N w := by
  apply ordered_translate (restore D) i N d _ _ e g
  intro a ha
  rw [p.scalar,p.scalar]
  exact scalar_translate tr i N _ d (e a ha) (g a ha)

#print axioms MassBridge.restore
#print axioms MassBridge.massWord
#print axioms MassBridge.read_insert
#print axioms MassBridge.mass_sub
#print axioms MassBridge.translate_word

end MassBridge
end

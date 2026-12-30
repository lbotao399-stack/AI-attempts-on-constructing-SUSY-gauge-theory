import SectorFourth.Tests
import SectorFourth.Closure

/-! Convergence of first and reflected Wick evaluations and passage to the verified sector test. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {α β : Type} {K : α → α → ℂ}
open GoT LatticeGap
variable {ι : Type} [Fintype ι] {G : Double α → Double α → ℂ}

theorem direct_limit (P : Probe α ι) {U : ℕ → α → α → ℂ}
    (h : ∀ a b, Tendsto (fun n => U n a b) atTop (𝓝 (K a b))) :
    Tendsto (fun n => direct P (U n)) atTop (𝓝 (direct P K)) :=
  tendsto_finset_sum _ fun i _ => (wick_limit h (P.word i)).const_mul _

theorem reflected_limit (P : Probe α ι) {Q : ℕ → Double α → Double α → ℂ}
    (h : ∀ a b, Tendsto (fun n => Q n a b) atTop (𝓝 (G a b))) :
    Tendsto (fun n => reflected P (Q n)) atTop (𝓝 (reflected P G)) :=
  tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    (wick_limit h (left P i ++ right P j)).const_mul _

theorem reflected_loss (P : Probe α ι) {Q : ℕ → Double α → Double α → ℂ}
    (h : ∀ a b, Tendsto (fun n => Q n a b) atTop (𝓝 (separate K a b))) :
    Tendsto (fun n => (reflected P (Q n)).re) atTop (𝓝 (‖direct P K‖^2)) := by
  have he := (Complex.continuous_re.tendsto _).comp (reflected_limit P h)
  rw [reflected_split, mul_comm, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm] at he
  exact he

variable {J : Fin 7 → Type} [∀ j, Fintype (J j)] {T : Theory}

def WickData (P : ∀ j, Probe α (J j)) (G : Double α → Double α → ℂ) : Data :=
  (fun j => direct (P j) (fun a b => G (.inr a) (.inr b)),fun j => (reflected (P j) G).re)

theorem wick_data_limit (P : ∀ j, Probe α (J j)) {Q : ℕ → Double α → Double α → ℂ}
    (h : ∀ a b, Tendsto (fun n => Q n a b) atTop (𝓝 (separate K a b))) :
    Tendsto (fun n => WickData P (Q n)) atTop (𝓝 (graph (fun j => direct (P j) K))) := by
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro j
    exact direct_limit (P j) (fun a b => h (.inr a) (.inr b))
  · exact tendsto_pi_nhds.mpr fun j => reflected_loss (P j) h

#print axioms SectorFourth.direct_limit
#print axioms SectorFourth.reflected_limit
#print axioms SectorFourth.reflected_loss
#print axioms SectorFourth.WickData
#print axioms SectorFourth.wick_data_limit

end SectorFourth
end

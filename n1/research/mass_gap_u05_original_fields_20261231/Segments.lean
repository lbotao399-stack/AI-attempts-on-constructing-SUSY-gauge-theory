import OriginalFields.Period
import OriginalFields.Exchange

/-! Uniformity in the alphabet suffices for every finite chain of shifts. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

def plainDiag (D : Notes tr) (i N : ℕ) (w : Word) (s : ℝ) :=
  (Xi.corrA D.R i N (front D w s)).re

theorem plain_chord (h : FinitePeriod D i 𝓐) (x : uses 𝓐 w) (g : Grid D) (e : 0 < δ)
    (a : Strict tr i 0 δ Set.univ (pushed (s-D.a₀) w))
    (b : Strict tr i 0 δ Set.univ (pushed s w))
    (c : Strict tr i 0 δ Set.univ (pushed (s+D.a₀) w)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, 2 * plainDiag D i N w s ≤
      plainDiag D i N w (s-D.a₀) + plainDiag D i N w (s+D.a₀) + η := by
  let W : Fin 2 → Word := ![pushed (s-D.a₀) w,pushed (s+D.a₀) w]
  have q : ∀ j, Strict tr i 0 δ Set.univ (W j) := by
    intro j
    fin_cases j
    · exact a
    · exact c
  have o : ∀ j, Strict tr i 0 δ 𝓐 (W j) := by
    intro j
    refine ⟨?_,(q j).2⟩
    fin_cases j
    · exact x.pushed_mem (s-D.a₀)
    · exact x.pushed_mem (s+D.a₀)
  filter_upwards [grid_fits g,h 0 δ e 2 W o ![1,-1] η hη] with N f u
  obtain ⟨l,r⟩ := plain_middle D f (in_box e a.2.1) (in_box e b.2.1) (in_box e c.2.1)
  have t := close_direction u
  change (Xi.corrA D.R i N (cross D w (s-D.a₀) (s+D.a₀))).re +
      (Xi.corrA D.R i N (cross D w (s+D.a₀) (s-D.a₀))).re ≤
      plainDiag D i N w (s-D.a₀) + plainDiag D i N w (s+D.a₀) + η at t
  rw [l,r] at t
  rwa [two_mul]

theorem plain_mesh (h : FinitePeriod D i 𝓐) (x : uses 𝓐 w) (g : Grid D) (e : 0 < δ) {J : ℕ} {r : ℝ}
    (a : ∀ j ≤ J, Strict tr i 0 δ Set.univ (pushed (tick D.a₀ r j) w))
    {η : ℝ} (hη : 0 < η) (k : ℕ) (hk : k ≤ J) :
    ∀ᶠ N in atTop, plainDiag D i N w (tick D.a₀ r k) ≤
      max (plainDiag D i N w r) (plainDiag D i N w (tick D.a₀ r J)) + η * (J:ℝ)^2 := by
  let f (N j : ℕ) := plainDiag D i N w (tick D.a₀ r j)
  have hh : ∀ᶠ N in atTop, ∀ j ∈ Finset.range J, 0 < j →
      2 * f N j ≤ f N (j-1) + f N (j+1) + η := by
    refine (Finset.eventually_all _).mpr ?_
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases v : 0 < j
    · have left := a (j-1) (by omega)
      have right := a (j+1) (by omega)
      rw [tick_pred _ _ v] at left
      rw [tick_succ] at right
      filter_upwards [plain_chord h x g e left (a j hj.le) right hη] with N b _
      unfold f
      rwa [tick_pred _ _ v,tick_succ]
    exact Eventually.of_forall fun _ u => (v u).elim
  filter_upwards [hh] with N b
  have z := max_principle hη b k hk
  have y : tick D.a₀ r 0 = r := by simp [tick]
  simpa only [f,y] using z

#print axioms OriginalFields.plainDiag
#print axioms OriginalFields.plain_chord
#print axioms OriginalFields.plain_mesh

end OriginalFields
end

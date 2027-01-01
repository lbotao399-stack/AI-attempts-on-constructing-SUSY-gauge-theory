import MassBridge.TimeOrder

/-! Any independently chosen ordinary selection can be used. Only agreement on fixed reflected time pairs is needed, with periods allowed to depend on the pair. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label} {A : Fin k → Fin k → ℂ}

def Beside (R : Renormalization tr) (D : Notes tr) : Prop :=
  ∀ u v, FieldNodes.Positive u → FieldNodes.Positive v →
    ∀ᶠ i in atTop, Tendsto (fun N => Xi.corrA R i N (doubled D 0 u v) -
      kernel D i 0 N u v) atTop (𝓝 0)

theorem beside_of_near (h : Near tr (Xi.corrA R) (corrAO (restore D))) : Beside R D :=
  fun _ _ a b => h _ (time_separated (time_doubled D a b))

def TimeLimits (R : Renormalization tr) (p c : ℕ → ℕ) (B : ℕ → Schwinger) (S : Schwinger) :=
  ∀ w, FieldNodes.Ordered w →
    (∀ᶠ i in atTop, Tendsto (fun N => Xi.corrA R (p i) (c N) w)
      atTop (𝓝 (FieldNodes.val (B i) w))) ∧
    Tendsto (fun i => FieldNodes.val (B i) w) atTop (𝓝 (FieldNodes.val S w))

theorem selected_time (s : LatticeGap.Selection R) : ∃ B, TimeLimits R s.p s.c B s.S := by
  obtain ⟨B,h⟩ := s.limit
  refine ⟨B,fun w e => ?_⟩
  have t := h w.length (fun j => (w.get j).1) _ (as_time e)
  have q : ∀ i N, Xi.corrA R (s.p i) (s.c N) w =
      (R.sub s.p s.c s.hp s.hc).corr i N (fun j => (w.get j).1) (fun j => (w.get j).2) := by
    intro i N
    exact (congrArg (Xi.corrA R (s.p i) (s.c N)) (List.ofFn_get w).symm).trans
      (Xi.corrA_ofFn R (s.p i) (s.c N) (fun j => (w.get j).1) (fun j => (w.get j).2))
  simp only [q]
  exact t

theorem beside_paired (h : Beside R D) (hp : StrictMono p) (hc : StrictMono c)
    (l : TimeLimits R p c B S) (a : ∀ j, FieldNodes.Positive (W j)) :
    PairedLimit D p c B S 0 W := by
  intro x y
  obtain ⟨u,v⟩ := l _ (time_doubled D (a x) (a y))
  refine ⟨?_,v⟩
  filter_upwards [u,hp.tendsto_atTop.eventually (h _ _ (a x) (a y))] with i g e
  have t := g.sub (e.comp hc.tendsto_atTop)
  rw [sub_zero] at t
  exact t.congr fun N => sub_sub_cancel _ _

#print axioms MassBridge.Beside
#print axioms MassBridge.beside_of_near
#print axioms MassBridge.TimeLimits
#print axioms MassBridge.selected_time
#print axioms MassBridge.beside_paired

end MassBridge
end

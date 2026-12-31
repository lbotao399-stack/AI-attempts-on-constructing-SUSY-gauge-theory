import TimeForms.Reflected

/-! Only fixed ordered words enter the two limits. The comparison may come from a different trajectory. -/
noncomputable section
namespace TimeForms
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
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}

def Reads (D : Notes tr) (S : Schwinger) : Prop :=
  ∃ (p c : ℕ → ℕ) (B : ℕ → Schwinger), StrictMono p ∧ StrictMono c ∧
    ∀ w, FieldNodes.Ordered w →
      (∀ᶠ i in atTop, Tendsto (fun N => corrAO (restore D) (p i) (c N) w)
        atTop (𝓝 (FieldNodes.val (B i) w))) ∧
      Tendsto (fun i => FieldNodes.val (B i) w) atTop (𝓝 (FieldNodes.val S w))

theorem reads_of_selection (a : Near tr (Xi.corrA T) (corrAO (restore D)))
    (q : LatticeGap.Selection T) : Reads D q.S := by
  obtain ⟨B,b⟩ := selected_time q
  refine ⟨q.p,q.c,B,q.hp,q.hc,?_⟩
  intro w h
  obtain ⟨f,g⟩ := b w h
  refine ⟨?_,g⟩
  filter_upwards [f,q.hp.tendsto_atTop.eventually (a _ (time_separated h))] with i e t
  have r := e.sub (t.comp q.hc.tendsto_atTop)
  rw [sub_zero] at r
  exact r.congr fun N => sub_sub_cancel _ _

theorem Reads.gram (r : Reads D S) (h : FaceInputs D) (a : ∀ j, FieldNodes.Positive (W j)) :
    Gram (schwingerMatrix D S 0 W) := by
  obtain ⟨p,c,B,hp,hc,u⟩ := r
  exact cone_limit (B := B) hp hc (fun x y => u _ (time_doubled D (a x) (a y)))
    (eventually_cone h.periods fun j => time_upper (a j))

#print axioms TimeForms.Reads
#print axioms TimeForms.reads_of_selection
#print axioms TimeForms.Reads.gram

end TimeForms
end

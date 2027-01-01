import MassBridge.Matched

/-! A pointwise comparison across two seas preserves both selected limits. The trajectories may have different bare masses. -/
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
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}
variable {σ : Trajectory} {R' : Renormalization σ} {D₀ : Notes tr}

def Shares (R : Renormalization tr) (X : ArrayOf Label) (p c : ℕ → ℕ) : Prop :=
  ∀ k V f, OffDiagonal f → ∀ᶠ i in atTop, Tendsto (fun N => readings R (p i) (c N) k V f)
    atTop (𝓝 (boxRead X p c i k V f))

theorem AllApart.shares (h : AllApart (readings R) p c)
    (hp : StrictMono p) (hc : StrictMono c) (t : Near tr (corrAO R) (corrAO R')) :
    Shares R' (readings R) p c := by
  intro k V f a
  have u := (Xi.sepA_tests (fun j => (V j,f j))).mpr (apart_iff.mp a)
  filter_upwards [(h.limits V a).1,hp.tendsto_atTop.eventually (t _ u)] with i b d
  have q := b.sub (d.comp hc.tendsto_atTop)
  rw [sub_zero] at q
  exact q.congr fun N => sub_sub_cancel _ _

theorem Shares.joint (h : Shares R X p c) (hp : StrictMono p) (hc : StrictMono c)
    {T : Renormalization tr} (t : Near tr (Xi.corrA T) (corrAO R)) : Joint T X p c := by
  intro k V f a
  have u := (Xi.sepA_tests (fun j => (V j,f j))).mpr (apart_iff.mp a)
  filter_upwards [h k V f a,hp.tendsto_atTop.eventually (t _ u)] with i b d
  have q := (d.comp hc.tendsto_atTop).add b
  rw [zero_add] at q
  apply q.congr
  intro N
  simp only [comp_apply,readings,BoundsSplit.word,Xi.corrA_ofFn,sub_add_cancel]

theorem Shares.selected (h : Shares R X p c) (a : AllApart X p c)
    (hp : StrictMono p) (hc : StrictMono c)
    {T : Renormalization tr} (t : Near tr (Xi.corrA T) (corrAO R)) :
    ∃ s : LatticeGap.Selection T, s.p = p ∧ s.c = c ∧ s.S = outer X p c :=
  ⟨(h.joint hp hc t).selection a hp hc,rfl,rfl,rfl⟩

#print axioms MassBridge.Shares
#print axioms MassBridge.AllApart.shares
#print axioms MassBridge.Shares.joint
#print axioms MassBridge.Shares.selected

end MassBridge
end

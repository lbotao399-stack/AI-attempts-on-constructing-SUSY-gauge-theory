import MassBridge.Domain

/-! Canonical inner and outer readings on separated tests. Values off this domain play no role. -/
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

def boxRead (X : ArrayOf Label) (p c : ℕ → ℕ) (i : ℕ) : Schwinger :=
  XuGap.CommonOS.box X c (p i)

def outer (X : ArrayOf Label) (p c : ℕ → ℕ) : Schwinger :=
  fun k V f => limUnder atTop (fun i => boxRead X p c i k V f)

theorem AllApart.limits (h : AllApart X p c) (V : Fin k → Label) (a : OffDiagonal f) :
    (∀ᶠ i in atTop, Tendsto (fun N => X (p i) (c N) k V f) atTop
      (𝓝 (boxRead X p c i k V f))) ∧
    Tendsto (fun i => boxRead X p c i k V f) atTop (𝓝 (outer X p c k V f)) :=
  let t := (h k V f a).canonical
  ⟨t.1,t.2.limit⟩

def Joint (R : Renormalization tr) (X : ArrayOf Label) (p c : ℕ → ℕ) : Prop :=
  ∀ k V f, OffDiagonal f → ∀ᶠ i in atTop, Tendsto (fun N => R.corr (p i) (c N) V f)
    atTop (𝓝 (boxRead X p c i k V f))

theorem AllApart.joint (h : AllApart (readings (restore D)) p c)
    (hp : StrictMono p) (hc : StrictMono c) (a : Near tr (Xi.corrA R) (corrAO (restore D))) :
    Joint R (readings (restore D)) p c := by
  intro k V f hf
  have hs := (Xi.sepA_tests (fun j => (V j,f j))).mpr (apart_iff.mp hf)
  filter_upwards [(h.limits V hf).1,hp.tendsto_atTop.eventually (a _ hs)] with i t s
  have u := (s.comp hc.tendsto_atTop).add t
  rw [zero_add] at u
  apply u.congr
  intro N
  simp only [comp_apply,readings,BoundsSplit.word,Xi.corrA_ofFn,sub_add_cancel]

theorem Joint.limit (h : AllApart X p c) (j : Joint R X p c) (hp : StrictMono p) (hc : StrictMono c) :
    LimitIs (R.sub p c hp hc) (outer X p c) :=
  ⟨boxRead X p c,fun k V f hf =>
    ⟨j k V f (time_apart hf),(h.limits V (time_apart hf)).2⟩⟩

#print axioms MassBridge.boxRead
#print axioms MassBridge.outer
#print axioms MassBridge.AllApart.limits
#print axioms MassBridge.Joint
#print axioms MassBridge.AllApart.joint
#print axioms MassBridge.Joint.limit

end MassBridge
end

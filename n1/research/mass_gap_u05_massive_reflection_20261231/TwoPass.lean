import MassBridge.StrictDomain

/-! Pass the positive cone through both limits in the physical order. The selected functions are arbitrary outside the tested entries. -/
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

def schwingerMatrix (D : Notes tr) (S : Schwinger) (μ : Fin 4) (W : Fin k → Word) :=
  fun x y => FieldNodes.val S (doubled D μ (W x) (W y))

def PairedLimit (D : Notes tr) (p c : ℕ → ℕ) (B : ℕ → Schwinger) (S : Schwinger)
    (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ x y, (∀ᶠ i in atTop, Tendsto (fun N => matrixAt D (p i) (c N) μ W x y) atTop
      (𝓝 (schwingerMatrix D (B i) μ W x y))) ∧
    Tendsto (fun i => schwingerMatrix D (B i) μ W x y) atTop
      (𝓝 (schwingerMatrix D S μ W x y))

def EventualCone (D : Notes tr) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ (a : Fin k → ℂ), ∀ᶠ i in atTop, ∀ η : ℝ, 0 < η →
    ∀ᶠ N in atTop, CloseForm (matrixAt D i N μ W) a η

theorem cone_limit (hp : StrictMono p) (hc : StrictMono c)
    (h : PairedLimit D p c B S μ W) (e : EventualCone D μ W) :
    Gram (schwingerMatrix D S μ W) := by
  intro a
  have u : ∀ᶠ i in atTop, ∀ x y, Tendsto (fun N => matrixAt D (p i) (c N) μ W x y)
      atTop (𝓝 (schwingerMatrix D (B i) μ W x y)) :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => (h x y).1
  have v := quadratic_limit (M := fun i => schwingerMatrix D (B i) μ W)
    (L := schwingerMatrix D S μ W) (fun x y => (h x y).2) a
  apply real_limit v
  intro ε he
  filter_upwards [u,hp.tendsto_atTop.eventually (e a)] with i t g
  have d := quadratic_limit (M := fun N => matrixAt D (p i) (c N) μ W)
    (L := schwingerMatrix D (B i) μ W) t a
  obtain ⟨r,hr,b⟩ := real_limit d fun η hη => hc.tendsto_atTop.eventually (g η hη)
  exact ⟨r,hr,by rw [b,sub_self,norm_zero]; exact he.le⟩

theorem eventually_cone (h : ∀ᶠ i in atTop, WholePeriod D i) (a : ∀ j, Upper μ (W j)) :
    EventualCone D μ W := by
  obtain ⟨δ,e,t⟩ := upper_family tr a
  intro c
  filter_upwards [t,h] with i g u
  exact u μ δ e k W g c

#print axioms MassBridge.schwingerMatrix
#print axioms MassBridge.PairedLimit
#print axioms MassBridge.EventualCone
#print axioms MassBridge.cone_limit
#print axioms MassBridge.eventually_cone

end MassBridge
end

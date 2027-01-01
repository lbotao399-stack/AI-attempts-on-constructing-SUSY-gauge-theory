import TimeForms.Reflection

/-! A shared outer limit before ordinary representatives are chosen. -/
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
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}

theorem read_outer (hp : StrictMono p) (hc : StrictMono c)
    (h : AllApart (readings (restore D)) p c) : Reads D (outer (readings (restore D)) p c) :=
  ⟨p,c,fun i => boxRead (readings (restore D)) p c i,hp,hc,fun _ e => h.word (time_separated e)⟩

def Full (D : Notes tr) (S : Schwinger) : Prop :=
  ∀ (P : FieldNodes.Points) (o : FieldNodes.Ops), FieldNodes.PointClauses S P o →
    Agrees o D → StarParity P o → FieldNodes.ReflectionClauses S P o

def Shared : Prop :=
  ∀ {tr : Trajectory} (D : Notes tr), FaceInputs D → Grid D → FilledMass (actualNotes D) →
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c ∧
      Reflection D (outer (readings (restore D)) p c) ∧
      Full D (outer (readings (restore D)) p c) ∧
      OrdinaryAt (restore D) (readings (restore D)) p c ∧
      ∀ D₀ : Notes tr, AgreesAtZero (restore D) D₀ →
        Shares D₀.R (readings (restore D)) p c ∧
        OrdinaryAt D₀.R (readings (restore D)) p c

theorem shared : Shared := by
  intro tr D h g z
  obtain ⟨p,c,hp,hc,b,y,x,v⟩ := h.together g z
  exact ⟨p,c,hp,hc,b,y,fun _ _ => (read_outer hp hc b).reflection g h,x,v⟩

#print axioms TimeForms.read_outer
#print axioms TimeForms.Full
#print axioms TimeForms.Shared
#print axioms TimeForms.shared

end TimeForms
end

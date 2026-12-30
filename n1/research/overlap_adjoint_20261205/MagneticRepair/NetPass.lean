import NetSelect

/-!
# Induction through arbitrary shared boundary assignments of the full ordered record
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {V : Type} {O W : V → V → SU2} {z : V → ZMod 2}
open scoped Classical
variable {C : ℕ}

def gauge (u : V → SU2) (A : V → V → SU2) :=
  fun x y => u x * A x y * (u y)⁻¹

def change (z : V → ZMod 2) (A : V → V → SU2) := gauge (fun x => sign (z x)) A

structure Piece (V : Type) where
  d : ℕ
  w : Fin d → ℕ
  embed : Vertex w → V
  K : ℝ
  place : V → V → Option (Vertex w × Vertex w)
  assigned : ∀ x y u v, place x y = some (u,v) →
    embed u = x ∧ embed v = y ∧ ∃ i, forward i u v

def Piece.onBox (B : Piece V) (W : V → V → SU2) : Field B.w :=
  fun x y => W (B.embed x) (B.embed y)

def Piece.visit (B : Piece V) (C : ℕ) (O W : V → V → SU2) : V → V → SU2 :=
  fun x y => match B.place x y with
  | none => W x y
  | some (u,v) => patchLinks (B.onBox O) (B.onBox W) C B.K u v

def Piece.allowed (B : Piece V) (C : ℕ) (O W : V → V → SU2) :=
  B.K+2 < C ∧ feasible (B.onBox O) (B.onBox W) C B.K

def Piece.compatible (B : Piece V) (z : V → ZMod 2) := parallel (z ∘ B.embed)

theorem Piece.onBox_change (B : Piece V) (z : V → ZMod 2) (W : V → V → SU2) :
    B.onBox (change z W) = flip (z ∘ B.embed) (B.onBox W) := by
  funext x y
  rw [flip_gauge]
  rfl

theorem Piece.allowed_change {B : Piece V} (h : B.allowed C O W) (z : V → ZMod 2) :
    B.allowed C (change z O) (change z W) := by
  refine ⟨h.1,?_⟩
  rw [onBox_change,onBox_change]
  exact feasible_turn _ h.2

theorem Piece.visit_change {B : Piece V} (c : 0 < C) (q : B.compatible z)
    (h : B.allowed C O W) :
    B.visit C (change z O) (change z W) = change z (B.visit C O W) := by
  funext x y
  change B.visit C _ _ x y = sign (z x) * B.visit C O W x y * (sign (z y))⁻¹
  simp only [visit,onBox_change]
  cases a : B.place x y with
  | none => rfl
  | some p =>
    obtain ⟨u,v⟩ := p
    obtain ⟨s,t,i,e⟩ := B.assigned x y u v a
    dsimp only
    rw [patch_edge q c h.1 h.2 e,flip_gauge,Function.comp_apply,Function.comp_apply,s,t]

def perform (C : ℕ) (O W : V → V → SU2) : List (Piece V) → V → V → SU2
  | [] => W
  | B::L => perform C O (B.visit C O W) L

def eligible (C : ℕ) (O W : V → V → SU2) : List (Piece V) → Prop
  | [] => True
  | B::L => B.allowed C O W ∧ eligible C O (B.visit C O W) L

theorem perform_change {L : List (Piece V)} (c : 0 < C)
    (q : ∀ B ∈ L, B.compatible z) (h : eligible C O W L) :
    eligible C (change z O) (change z W) L ∧
    perform C (change z O) (change z W) L = change z (perform C O W L) := by
  induction L generalizing W with
  | nil => exact ⟨trivial,rfl⟩
  | cons B L ih =>
    obtain ⟨b,g⟩ := h
    rw [eligible,perform,perform,Piece.visit_change c (q B List.mem_cons_self) b]
    obtain ⟨p,v⟩ := ih (fun D t => q D (List.mem_cons_of_mem _ t)) g
    exact ⟨⟨Piece.allowed_change b z,p⟩,v⟩

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.Piece.onBox_change
#print axioms XuGap.MagneticGrid.FixedNet.Piece.allowed_change
#print axioms XuGap.MagneticGrid.FixedNet.Piece.visit_change
#print axioms XuGap.MagneticGrid.FixedNet.perform_change

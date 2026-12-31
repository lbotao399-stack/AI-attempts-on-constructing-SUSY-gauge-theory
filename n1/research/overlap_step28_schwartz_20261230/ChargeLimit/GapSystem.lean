import ChargeLimit.GapCut

/-! Joint conclusion before any continuous rotations. The
full Ward identity and the spectrum test are both outputs. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Gaps
open Complex Flux
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {t r : ℝ}
variable {q : Action D} {χ : Fin 3} {x y : D} {i : Fin 2} {L : Submodule ℂ D}
variable {F : Family} {m n k : ℕ} {j : Slot n} {u : Points n} {f : Points n → ℂ}
variable {W : Legs D}

structure System (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) (χ : Fin 3)
    (W : Legs D) (F : Family) : Prop where
  calculus : Calculus G S q χ
  grade : W.Grading q χ
  join : Join G S q W F
  cut : Cut G S q χ W F
  derivative : Derivatives F

namespace System
variable (b : System G S q χ W F) (h : Plane F)
include b h

theorem ward : Vanishes F :=
  induction b.derivative h (fun _ hm n _ =>
    b.calculus.lines_through b.grade b.join b.cut h hm n)

theorem mates : MatesOn G S q ⊤ := b.join.all b.calculus.shifts b.grade (b.ward h)

theorem patches : Patches G S := b.calculus.patches (b.mates h)

theorem pauli : PauliTest G S :=
  ((b.patches h).test b.calculus.gram b.calculus.shifts).pauli
    b.calculus.gram b.calculus.shifts

theorem words : EuclideanWords G S :=
  (b.patches h).words b.calculus.gram b.calculus.shifts

end System
end ChargeLimit.Heat.Gaps

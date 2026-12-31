import ChargeLimit.PeriodSymmetry
import ChargeLimit.PeriodCalculus

/-! Reading the joining identity as a limit of differences
with a common sign and a designated finite configuration. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}
variable {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
open Gaps
variable {α : ℕ → Type} {n : ℕ} {F : ℕ → Table α} {f : Table α} {W : Legs D}

structure Row (α : ℕ → Type) (n : ℕ) where
  label : α n
  points : Tuple4 n
  ordered : OrderedTimes points

namespace Row
variable (a : Row α n)

def eval (f : Table α) (χ : Fin 3) (u : Points n) :=
  f n a.label (place χ a.points u)

theorem limit (h : ReadsTable F f) (χ : Fin 3) (u : Points n) :
    Tendsto (fun k => a.eval (F k) χ u) atTop (𝓝 (a.eval f χ u)) :=
  h.point a.label (a.ordered.place χ u).injective

lemma mem (f : Table α) (χ : Fin 3) : a.eval f χ ∈ family (collected f) χ n :=
  ⟨f n a.label,mem_range_self _,a.points,a.ordered,rfl⟩

lemma line (f : Table α) (χ : Fin 3) (j : Slot n) (u : Points n) :
    sectionAt j u (a.eval f χ) ∈ lines (family (collected f) χ) j u :=
  ⟨_,a.mem f χ,rfl⟩

end Row

def Link (M : ℕ → Entries D) (S : ℝ → Three → D → D) (q : Flux.Action D)
    (t : ℝ) (i : Fin 2) (x y : D) (z : ℕ → ℂ) :=
  ∃ s : ℂ, s*s = 1 ∧ Tendsto (fun k => z k -
    s * (M k x (S t 0 (q.left i y)) - M k (q.right i x) (S t 0 y))) atTop (𝓝 0)

structure JoinTest (M : ℕ → Entries D) (S : ℝ → Three → D → D)
    (q : Flux.Action D) (χ : Fin 3) (W : Legs D) (F : ℕ → Table α) : Prop where
  length : ∀ t, 0 < t → ∀ i n m, ∀ x ∈ W.length n, ∀ y ∈ W.length m,
    ∃ a : Row α (n+m), ∃ u, Link M S q t i x y (fun k => a.eval (F k) χ u)
  plane : ∀ t, 0 < t → ∀ i, ∀ x ∈ W.plane, ∀ y ∈ W.plane,
    ∃ n, ∃ a : Row α n, Link M S q t i x y (fun k => a.eval (F k) χ 0)

namespace ReadsGram
variable (a : ReadsGram M G) (b : ReadsTable F f)
include a

theorem link {t : ℝ} {i : Fin 2} {x y : D} {z : ℕ → ℂ} {w : ℂ}
    (h : Link M S q t i x y z) (hw : Tendsto z atTop (𝓝 w)) : Match G S q t i x y w := by
  obtain ⟨s,hs,ht⟩ := h
  exact ⟨s,hs,(match_iff hw (((a _ _).sub (a _ _)).const_mul s)).mp ht⟩

include b in
theorem join (h : JoinTest M S q χ W F) : Join G S q W (family (collected f) χ) := by
  constructor
  · intro t ht i n m x hx y hy
    obtain ⟨w,u,hw⟩ := h.length t ht i n m x hx y hy
    exact ⟨_,w.mem _ _,u,a.link hw (w.limit b _ _)⟩
  intro t ht i x hx y hy
  obtain ⟨n,w,hw⟩ := h.plane t ht i x hx y hy
  exact ⟨n,_,w.mem _ _,a.link hw (w.limit b _ _)⟩

end ReadsGram
end ChargeLimit.Heat.Period

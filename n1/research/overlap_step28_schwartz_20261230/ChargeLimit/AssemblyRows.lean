import ChargeLimit.AssemblyInput

/-! Retain every two-index hypothesis under the same outer
tail relation used on the measured series. The fine arrays
and the period-dependent ultraviolet offsets stay intact. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {Z : Grid} {z y w : ℂ} {B : TestFamily} {σ : ℕ → Stage}
open Period
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Period.Table α} {E : ℕ → ℝ}
open VacuumSign
variable {u v : ℕ → ℕ}

def outer (u : ℕ → ℕ) (s : Stage) : Stage := (u s.1,s.2)

def grid (Z : Grid) (u : ℕ → ℕ) : Grid where
  c := Z.c
  N := Z.N ∘ outer u
  a := Z.a ∘ outer u
  β := Z.β ∘ outer u
  Z := Z.Z ∘ outer u

theorem keep {Q : Stage → Prop} (hr : Retains u v)
    (h : ∀ᶠ s in nested, Q (outer u s)) : ∀ᶠ s in nested, Q (outer v s) :=
  nested_iff.mpr (hr (fun i => ∀ᶠ j in atTop, Q (i,j)) (nested_iff.mp h))

theorem keep_limit {X : Type*} {l : Filter X} {F : Stage → X} (hr : Retains u v)
    (h : Tendsto (F ∘ outer u) nested l) : Tendsto (F ∘ outer v) nested l :=
  fun s hs => keep (Q := fun p => F p ∈ s) hr (h hs)

theorem scaling (hr : Retains u v) (h : (grid Z u).Scaling) : (grid Z v).Scaling :=
  ⟨h.cutoff,keep (Q := Z.valid) hr h.good,keep_limit (F := Z.a) hr h.spacing,
    keep_limit (F := Z.period) hr h.length,keep_limit (F := Z.β) hr h.coupling⟩

theorem compared {D : Data} (hr : Retains u v) (h : Mesh.Compared (grid Z u) D) :
    Mesh.Compared (grid Z v) D := by
  constructor
  · intro k l n
    obtain ⟨J,M,hb⟩ := h.tight l n
    exact ⟨J,M,keep (Q := fun s => ∀ p ∈ chosen k n,
      ‖Mesh.panel Z l n s p.val‖ ≤ bill J M p.val) hr hb⟩
  intro k l n p
  exact keep_limit (F := fun s => (Mesh.finite Z s).get l p.val.val.val) hr (h.probes k l n p)

theorem short (hr : Retains u v) (h : Mesh.Short (grid Z u)) : Mesh.Short (grid Z v) := by
  obtain ⟨g,r,t,hp,hm,hw⟩ := h
  refine ⟨g,r,t,hp,hm,hw.pos,hw.scale,?_,?_⟩
  · intro ε he
    filter_upwards [hw.two ε he] with q hq
    exact keep (Q := fun s =>
      ‖Free.normPair (Mesh.finite Z s) g (r q) (t q) - Free.mean g‖ ≤ ε) hr hq
  filter_upwards [hw.four] with j hj
  intro ε he
  filter_upwards [hj ε he] with q hq
  exact keep (Q := fun s => (Free.normDouble (Mesh.finite Z s) g (r q) (t q) j).re ≤
    (Free.doubleMean g j).re + ε) hr hq

theorem Checks.retain {R : WordInput D} (h : Checks (grid Z u) P R B z y w)
    (hr : Retains u v) : Checks (grid Z v) P R B z y w :=
  ⟨⟨scaling hr h.signed.scaling,compared hr h.signed.compare,short hr h.signed.short⟩,
    h.charts,h.current,h.first⟩

end ChargeLimit.Heat.Assembly

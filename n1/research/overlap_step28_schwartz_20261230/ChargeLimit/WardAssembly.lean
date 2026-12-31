import ChargeLimit.WardFirst

/-! Test the microscopic divergence along only one common curve.
The heat insertion matrices and the law obtained from them do
not depend on that curve. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {Z : Grid} {z y w : ℂ} {B : TestFamily} {σ : ℕ → Stage}
open Period
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Period.Table α} {E : ℕ → ℝ}

structure Microscopic (Z : Grid) (P : Setup D) (R : WordInput D) (B : TestFamily)
    (z y w : ℂ) : Prop where
  signed : Mesh.Signed Z R.rows R.endpoint.ends
  charts : Charts R.rows R.endpoint
  current : Bridge.ListTest R.S R.carrier R.evolution R.rows R.endpoint P.q z y B P.probes
  nonzero : w ≠ 0
  variation : LatticeWard.BilinearTest R.rows R.endpoint B z y w
  divergence : ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
    Mesh.Selected Z R.rows R.endpoint.ends σ ∧ LatticeWard.Quiet B (Z.curve σ).full z y

variable {R : WordInput D}

theorem microscopic_iff :
    Microscopic Z P R B z y w ↔ Checks Z P R B z y w := by
  constructor
  · intro h
    obtain ⟨σ,_,_,hs,hq⟩ := h.divergence
    have hm := LatticeWard.heat_match R.reflected (Scheme.canonical _) h.charts hs.products
    exact ⟨h.signed,h.charts,h.current,(LatticeWard.first_iff R.reflected hm).mpr
      ⟨h.nonzero,hq,h.variation⟩⟩
  intro h
  obtain ⟨σ,hi,hk,hs⟩ := h.signed.select R.endpoint.strong
  have hm := LatticeWard.heat_match R.reflected (Scheme.canonical _) h.charts hs.products
  obtain ⟨hn,hq,hb⟩ := (LatticeWard.first_iff R.reflected hm).mp h.first
  exact ⟨h.signed,h.charts,h.current,hn,hb,σ,hi,hk,hs,hq⟩

theorem Microscopic.any_curve (h : Microscopic Z P R B z y w)
    (hs : Mesh.Selected Z R.rows R.endpoint.ends σ)
    {C : ℕ → LatticeWard.Coefficients} (hc : LatticeWard.Approaches C (LatticeWard.euclideanRows z y))
    (ck : IsCutoff (Z.curve σ).full.c) :
    LatticeWard.Small B (Z.curve σ).full ck C := by
  have hm := LatticeWard.heat_match R.reflected (Scheme.canonical _) h.charts hs.products
  have hh := (microscopic_iff.mp h).first
  have hq := ((LatticeWard.first_iff R.reflected hm).mp hh).2.1
  exact (LatticeWard.word_test B hm.bounded hc).mpr
    ((LatticeWard.quiet_iff B hm.bounded z y).mp hq)

def MicroFit (Z : Grid) (P : Setup D) (V : Series D α) (B : TestFamily) : Prop :=
  Spin P (entries V) ∧ ∃ o, Normalized (entries V) P.S o ∧
  ∀ G, ReadsGram (entries V) G → ∃ a : Matrices P G, ∃ z y w,
    ∀ (h : EuclideanWords G P.S) (e : VacuumPair G P.S o),
      Microscopic Z P (prepared P G o a h e) B z y w

theorem micro_fit : MicroFit Z P V B ↔ Fit Z P V B := by
  simp only [MicroFit,Fit,microscopic_iff]

end ChargeLimit.Heat.Assembly

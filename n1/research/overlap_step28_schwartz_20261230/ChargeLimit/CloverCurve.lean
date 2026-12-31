import ChargeLimit.CloverTransfer
import ChargeLimit.WardAssembly

/-! A selected signed curve with one pair of clover normalizers.
Its Ward test involves one external field and one actual clover
breaking, with the original link variation. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {Z : Grid} {z y w : ℂ} {B : TestFamily} {σ : ℕ → Stage}
open Period
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Period.Table α} {E : ℕ → ℝ}

structure CloverCurve (Z : Grid) (P : Setup D) (R : WordInput D) (B : TestFamily)
    (z y w : ℂ) : Prop where
  signed : Mesh.Signed Z R.rows R.endpoint.ends
  charts : Charts R.rows R.endpoint
  current : Bridge.ListTest R.S R.carrier R.evolution R.rows R.endpoint P.q z y B P.probes
  nonzero : w ≠ 0
  variation : LatticeWard.BilinearTest R.rows R.endpoint B z y w
  divergence : ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
    Mesh.Selected Z R.rows R.endpoint.ends σ ∧ Clover.Check B (Z.curve σ).full z y

variable {R : WordInput D}

theorem CloverCurve.toMicro (h : CloverCurve Z P R B z y w) :
    Microscopic Z P R B z y w := by
  obtain ⟨σ,hi,hk,hs,hc⟩ := h.divergence
  have hm := LatticeWard.heat_match R.reflected (Scheme.canonical _) h.charts hs.products
  exact ⟨h.signed,h.charts,h.current,h.nonzero,h.variation,σ,hi,hk,hs,
    ((Clover.check_iff B hm.bounded z y).mp hc).2⟩

def CloverFit (Z : Grid) (P : Setup D) (V : Series D α) (B : TestFamily) : Prop :=
  Spin P (entries V) ∧ ∃ o, Normalized (entries V) P.S o ∧
  ∀ G, ReadsGram (entries V) G → ∃ a : Matrices P G, ∃ z y w,
    ∀ (h : EuclideanWords G P.S) (e : VacuumPair G P.S o),
      CloverCurve Z P (prepared P G o a h e) B z y w

theorem CloverFit.toMicro (h : CloverFit Z P V B) :
    MicroFit Z P V B := by
  obtain ⟨hs,o,ho,h⟩ := h
  refine ⟨hs,o,ho,fun G hG => ?_⟩
  obtain ⟨a,z,y,w,h⟩ := h G hG
  exact ⟨a,z,y,w,fun r e => (h r e).toMicro⟩

end ChargeLimit.Heat.Assembly

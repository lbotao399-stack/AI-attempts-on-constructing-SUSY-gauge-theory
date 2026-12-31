import SectorGap.UVPair
import LatticeDag.FieldNodes

/-!
# From one mixed fourth-order test to the sector rank bound

Each dimension has its own scale sequence. A sector need not be an atom.
The size, scaling and zero-mean requirements on the probes pass to
the extracted subsequence without changing the normalization.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors LatticeDag.FieldNodes

namespace SectorGap.UV

/-- The probes and numbers in the test are chosen on the mixture. -/
structure Rung (M : Mixture) (n : ℕ) where
  d : ℕ
  u : Basis (Fin d) ℂ (Label.dim n)
  r : ℕ → ℝ
  A : ℕ → Label.dim n →ₗ[ℂ] Label.dim n
  pos : ∀ q, 0 < r q
  small : Tendsto r atTop (𝓝 0)
  size : CanonicalSize r A
  m : ℕ
  g : Fin m → Test
  h : ℕ → Fin m → Test
  support : ∀ q b, HasCompactSupport (h q b)
  scale : ∀ q b x, h q b (r q • x) = g b x
  zero : ∀ q b, ∫ x, h q b x = 0
  Γ : Label.dim n →ₗ⋆[ℂ] Label.dim n →ₗ[ℂ] ℂ
  ker : ∀ V, Γ V V = 0 → V.1 ∈ freeNull

variable {M : Mixture} {n : ℕ}

namespace Rung

variable (R : Rung M n)

def entry (i : Fin R.d × Fin R.d) : ℂ := R.Γ (R.u i.1) (R.u i.2)

def residual (q : ℕ) (i : Fin R.d × Fin R.d) : Combo M.T :=
  pair (T := M.T) (M.read (R.A q (R.u i.1))) (M.read (R.A q (R.u i.2))) (R.h q) (R.entry i)

/-- A single nonnegative real number per scale in the original theory. -/
def cost (B : ℕ → Fin R.d × Fin R.d → Rule) (q : ℕ) : ℝ :=
  ∑ i, price (B q i) (R.residual q i)

def probe (F : Sector M.T) (q : ℕ) (b : Fin R.m) : Label.dim n →ₗ[ℂ] F.H :=
  F.U.smooth.subtype ∘ₗ LinearMap.applyₗ F.Ω ∘ₗ LinearMap.applyₗ (R.h q b) ∘ₗ
    F.field ∘ₗ M.read ∘ₗ (Label.dim n).subtype ∘ₗ R.A q

theorem components {F : Sector M.T} (hf : Fields F.theory) (q : ℕ) (i : Fin R.d × Fin R.d) :
    reading F (R.residual q i) =
      gram (R.probe F q) (R.u i.1) (R.u i.2) - R.entry i :=
  pair_read hf _ _ _ _

theorem simultaneous (hM : Fields M.T) {D : Decomposition M.T} (hD : Decomposes D)
    {B : ℕ → Fin R.d × Fin R.d → Rule} (lim : Tendsto (R.cost B) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ a ∂D.μ, ∀ W V,
      Tendsto (fun k => gram (R.probe (D.F a) (p k)) W V) atTop (𝓝 (R.Γ W V)) := by
  obtain ⟨p, hp, g⟩ := extract (X := R.residual)
    (Y := fun q i a => gram (R.probe (D.F a) q) (R.u i.1) (R.u i.2))
    (c := R.entry) hM hD (fun q i => pair_mem _ _ (R.support q) _)
    (fun q i => (good_fields hD).mono fun _ hf => R.components hf q i) B lim
  refine ⟨p, hp, g.mono ?_⟩
  intro a ha
  exact on_basis (X := fun k => gram (R.probe (D.F a) (p k))) (Γ := R.Γ)
    R.u (fun i j => ha (i,j))

theorem size_comp (p : ℕ → ℕ) : CanonicalSize (R.r ∘ p) (R.A ∘ p) := by
  obtain ⟨A, dim, eq, growth⟩ := R.size
  refine ⟨A ∘ p, fun q => dim (p q), fun q => eq (p q), ?_⟩
  intro ε hε k V l
  obtain ⟨C, hC⟩ := growth ε hε k V l
  exact ⟨C, fun q => hC (p q)⟩

end Rung

/-- There is no decomposition in this hypothesis. -/
def MixedRanks (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n, ∃ (R : Rung (P.limit s) n) (B : ℕ → Fin R.d × Fin R.d → Rule),
    Tendsto (R.cost B) atTop (𝓝 0)

theorem mixed_to_sectors {P : Programme} (fo : P.FieldOperators) (rates : MixedRanks P) :
    SectorFreeLimit P := by
  intro s en D hD
  rw [ae_all_iff]
  intro n
  obtain ⟨R, B, lim⟩ := rates s en n
  obtain ⟨p, hp, good⟩ := R.simultaneous (fo s).2 hD lim
  filter_upwards [good] with a ha
  exact ⟨R.r ∘ p, R.A ∘ p, R.m, R.g, R.h ∘ p, fun W V => R.Γ W V,
    fun q => R.pos (p q), R.small.comp hp.tendsto_atTop, R.size_comp p,
    fun q => R.scale (p q), fun q => R.zero (p q), fun V W => ha W V, R.ker⟩

end SectorGap.UV
#print axioms SectorGap.UV.Rung.components
#print axioms SectorGap.UV.Rung.simultaneous
#print axioms SectorGap.UV.Rung.size_comp
#print axioms SectorGap.UV.mixed_to_sectors

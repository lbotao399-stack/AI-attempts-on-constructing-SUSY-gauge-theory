import ChargeLimit.PlaquetteProgram
import ChargeLimit.PlaquetteProbe

/-! Two arbitrary alternating matrix sequences in one parity-preserving
normalization. The cutoff, periods, coupling, denominator and all
unselected rows stay unchanged at every regulator. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {L : Regulators} {out : ι → Paper.Field}

def retuneBoth (L : Regulators) (T : ℕ → Controls) : Regulators :=
  { L with Z := fun r => program (T r) (L.Z r) }

structure Achieves (L : Regulators) (A : ℕ → Controls) : Prop where
  scales : L.Scaling
  index : Finite.Protected L
  rows : ∀ r s i, Chiral (L.Z r) (canonical s i) s
  values : ∀ r s, amplitudes L s (canonical s) r = A r s

theorem prescribed (hl : L.Scaling) (hp : Finite.Protected L) (A : ℕ → Controls) :
    (∃ T, Achieves (retuneBoth L T) A) ↔ ∀ r s, (A r s)ᵀ = -A r s := by
  constructor
  · rintro ⟨T,ht⟩ r
    exact (program_iff (L.N r) (hl.positive r).ne' (L.β r) hl.cutoff (L.Z r) (A r)).mp
      ⟨T r,ht.values r⟩
  intro h
  choose T ht using fun r => (program_iff (L.N r) (hl.positive r).ne' (L.β r)
    hl.cutoff (L.Z r) (A r)).mpr (h r)
  exact ⟨T,⟨hl.cutoff,hl.positive,hl.spacing,hl.period,hl.coupling,
    fun r => program_graded (T r) (hl.parity r)⟩,hp,
    fun r => program_chiral (T r) (L.Z r),ht⟩

variable {A : ℕ → Controls}

theorem Achieves.sector (h : Achieves L A) (s : Bool) : Sector L s (canonical s) :=
  ⟨⟨⟨Eventually.of_forall h.scales.positive,h.scales.spacing,h.scales.period⟩,
    h.scales.cutoff,Eventually.of_forall h.index⟩,Eventually.of_forall fun r => h.rows r s⟩

theorem Achieves.active (h : Achieves L A) (r : ℕ) : L.denominator r ≠ 0 :=
  always_normalized h.scales r

theorem Achieves.samples (h : Achieves L A) (r : ℕ) (s : Bool) (i j : Mode)
    (f : 𝓢(Points 2,ℂ)) : correlations L (canonical s) r i j f =
      A r s i j * Cubes.quadrature (L.N r) (L.a r) (Cubes.diagonal f) := by
  rw [← h.values r s]
  exact mixed_formula (out:=canonical s) h.scales.cutoff (h.index r)
    (L.a r) (L.β r) (h.rows r s i) (h.rows r s j) f

theorem Achieves.completed (h : Achieves L A) (r : ℕ) (s : Bool) (i j : Mode)
    (f : Points 2 → ℂ) :
    hierarchy (L.N r) (L.a r) (L.β r) L.c (L.Z r) ![canonical s i,canonical s j] f = 0 :=
  complete_vanishes (h.index r) _ _ (h.rows r s) _ _ _

theorem Achieves.ordered_zero (h : Achieves L A) (r : ℕ) (s : Bool) (i j : Mode)
    {f : 𝓢(Points 2,ℂ)} (hf : TimeOrdered f) : correlations L (canonical s) r i j f = 0 :=
  (ordered (L.N r) (L.a r) (L.β r) (c:=L.c) (L.Z r)
    ![canonical s i,canonical s j] hf).symm.trans (h.completed r s i j f)

theorem Achieves.unique (h : Achieves L A) {B : ℕ → Controls} (g : Achieves L B) : A = B :=
  funext fun r => funext fun s => (h.values r s).symm.trans (g.values r s)

end ChargeLimit.Plaquette

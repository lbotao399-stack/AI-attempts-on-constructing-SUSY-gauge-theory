import SectorGap.FiniteCover
import SectorGap.ExpGauge
import LatticeDag.PlusName
import LatticeDag.XiPair
import PhysicalSector.Positive

/-!
# A finite cover for the actual undivided magnetic insertion

Fix the coefficient before choosing the periods, cutoffs and sector.
The finite vacuum sign follows independently from the flat-background
calculation.
-/

noncomputable section
open scoped Topology
open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi MeasureTheory Filter

namespace SectorGap

variable {P : Programme} {X : Auxiliary P}

/-- The actual vacuum integral and undivided two-insertion integral.
No absolute values or changes to the centering are made. -/
def partition (X : Auxiliary P) (i N : ℕ) : ℝ :=
  (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

def inserted (X : Auxiliary P) (i N : ℕ) : ℝ := (pairInt X i N).re

theorem ratio (X : Auxiliary P) (i N : ℕ) :
    X.pair i N X.f X.g = ((inserted X i N / partition X i N : ℝ) : ℂ) := by
  have d : (partition X i N : ℂ) = Magnetic.vacuum (X.size N) (P.tr.β i N) 0 :=
    Complex.ext rfl (by simp [vacuum_real])
  have n : (inserted X i N : ℂ) = pairInt X i N :=
    Complex.ext rfl (by simp [pairInt_real])
  rw [Complex.ofReal_div,n,d]
  rfl

theorem magnetic (X : Auxiliary P) (i N : ℕ) : 0 < partition X i N :=
  PhysicalSector.magnetic_positive (X.lattice N) (P.tr.β i N)

def Covered (X : Auxiliary P) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Window.Cover (fun i N => c * partition X i N ≤ inserted X i N)

theorem Covered.of_pair (h : TwistedPair X) : Covered X := by
  obtain ⟨c,hc,a⟩ := h
  exact ⟨c,hc,Window.cover_of_eventual (a.mono fun _ z => z.mono fun _ k => k.2)⟩

theorem price_at (X : Auxiliary P) (c : ℝ) (i N : ℕ) :
    c ≤ (X.pair i N X.f X.g).re ↔ c * partition X i N ≤ inserted X i N := by
  rw [ratio,Complex.ofReal_re,le_div_iff₀ (magnetic X i N)]

theorem covered_iff : Covered X ↔
    ∃ c : ℝ, 0 < c ∧ Window.Recurrent (fun i N => c ≤ (X.pair i N X.f X.g).re) := by
  simp only [Covered,price_at,Window.iff_recurrent]

end SectorGap

#print axioms SectorGap.ratio
#print axioms SectorGap.magnetic
#print axioms SectorGap.Covered.of_pair
#print axioms SectorGap.price_at
#print axioms SectorGap.covered_iff

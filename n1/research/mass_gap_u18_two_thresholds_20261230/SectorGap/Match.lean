import SectorGap.Continuum
import SectorGap.FiniteReadings

/-!
# Deriving the Wilson identity from finitely many scalar comparisons

Match the Wilson table to the GoT short-distance coefficients at the
same scale. A common exact term is harmless, including when its
individual coefficients have no ordinary limit. Its modes must be
chosen before selecting the tests.
-/

noncomputable section
open Filter Topology GoT GoT.Ward XuGap

namespace SectorGap.Continuum
open CompactChart

variable {T : Theory} (A : Continuum T) {I : Type} (P : Separated I (Lab T))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (O : WilsonTable E (Lab T)) (D : Modes (Lab T))

def table : Modes (Lab T) :=
  ⟨O.n,O.c,fun j => O.op j (1,0) A.M.s A.M.s⟩

def word : Modes (Lab T) :=
  ⟨A.W.Φ.n,A.W.Φ.c,A.W.Φ.field ()⟩

def acting : Module.End ℂ (Lab T) := A.M.F.rightHook.q (spinUnit 1)

def average (t : ℝ) : Lab T :=
  lab T (A.W.D (Real.exp (-t)) T.φb T.φb) (A.W.c (Real.exp (-t)) T.φb T.φb)

def adequate (K : Finset I) : Prop :=
  Reads P (Modes.span (D.acted A.acting) (A.table O) A.word) K

theorem finite : ∃ K : Finset I, K.card ≤ O.n + A.W.Φ.n + D.n ∧ A.adequate P O D K :=
  Modes.probes P (D.acted A.acting) (A.table O) A.word

/-- The only limit in this comparison is of differences of scalar
readings. There is no hypothesis about a finite part or a gap. -/
def comparison (K : Finset I) : Prop :=
  ∀ i ∈ K, Tendsto (fun t =>
    P.eval i (O.value A.M.s A.M.s (1,0) t) - P.eval i (A.average t) -
    P.eval i (A.acting (D.sample t))) atTop (𝓝 0)

theorem matched {K : Finset I} (g : A.adequate P O D K) (c : A.comparison P O D K)
    (L : FinitePart) :
    O.collision L A.M.s - A.W.Φ.part L () = A.acting (D.part L) := by
  rw [← Modes.acted_part]
  refine Modes.part_eq P (D.acted A.acting) (A.table O) A.word g ?_ L
  intro i hi
  apply (c i hi).congr'
  filter_upwards [A.W.word] with t ht
  rw [D.acted_sample]
  have e : A.word.sample t = A.average t := ht
  rw [e]
  rfl

/-- Use the same finite part, scalar and identity as the short-distance
word in the selected sector. Shift the primitive by the tested exact
correction. -/
def identity (h : SYM T) {K : Finset I}
    (g : A.adequate P O D K) (c : A.comparison P O D K) :
    WilsonIdentity (lorentz A.M h A.Fr) O A.W.L A.M.s A.M.one where
  source := A.source h
  scalar := A.W.X.scalar
  unit := A.W.X.unit
  Y := D.part A.W.L + A.W.X.Y
  relation := by
    change O.collision A.W.L A.M.s - (A.M.C.mean A.M.s)^2 • A.M.one =
      A.acting (D.part A.W.L + A.W.X.Y)
    rw [map_add, ← A.matched P O D g c]
    have e : A.W.Φ.part A.W.L () - (A.M.C.mean A.M.s)^2 • A.M.one =
        A.acting A.W.X.Y := A.W.X.relation
    rw [← e]
    abel
  nonzero := A.W.X.nonzero

end SectorGap.Continuum

#print axioms SectorGap.Continuum.finite
#print axioms SectorGap.Continuum.matched
#print axioms SectorGap.Continuum.identity

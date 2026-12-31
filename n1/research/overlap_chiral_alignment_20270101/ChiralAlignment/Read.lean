import ChiralAlignment.SpinOnly
import LatticeDag.Parity
import LatticeDag.Split.Fields.Glue1

/-! Every fixed separated word converges in the original cutoff and period order to the reading of any of the reconstructed local functionals. The subsequences used to obtain the functional do not enter the test. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

variable {P : Programme} {E : Euclid P} {s : Selection P.R}
  {q e : ℕ → ℕ} {ω : Word (P.limit s).T.L → ℂ}

theorem full_word (words : SeparatedWords P E) (B : Built s.S (E.G s) (E.o s) (P.limit s))
    (hq : StrictMono q) (he : StrictMono e) (hw : IsLimitA s q e ω)
    {v : Word Label} (hv : SepA (tests v)) :
    Tiny fun i N => corrA P.R (s.p i) (s.c N) v - ω (rd s v) := by
  have z := OneMap.tiny_words words s B hv
  have k : ω (rd s v) = omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (rd s v) :=
    eq_of_tiny (hw v hv) (iterLim_const _) (z.sub hq he)
  rw [k]
  exact z

structure Probe where
  g : Test
  F : Test
  rest : Word Label
  sep : SepA (g :: tests rest)
  cut : Cut g F
  away : ∀ f ∈ tests rest, Disjoint (tsupport F) (tsupport f)

def Probe.word (w : Probe) (n : Names) (V : Label) (μ : Fin 4) : Word Label :=
  (n.Jb μ 1, partialT μ w.F) :: (V, w.g) :: w.rest

theorem Probe.separated (w : Probe) (n : Names) (V : Label) (μ : Fin 4) :
    SepA (tests (w.word n V μ)) := sep_flux w.sep w.cut w.away μ

def Probe.flux (w : Probe) (n : Names) (s : Selection P.R) (V : Label) (i N : ℕ) : ℂ :=
  ∑ μ, corrA P.R (s.p i) (s.c N) (w.word n V μ)

theorem Probe.valid (w : Probe) (s : Selection P.R) :
    SepA (w.g :: tests (rd s w.rest)) := by rw [tests_rd]; exact w.sep

def Probe.read (w : Probe) (s : Selection P.R) (ω : Word (P.limit s).T.L → ℂ)
    (V : (P.limit s).T.L) : ℂ := ω ((V,w.g) :: rd s w.rest)

end ChiralAlignment

#print axioms ChiralAlignment.full_word
#print axioms ChiralAlignment.Probe.separated
#print axioms ChiralAlignment.Probe.valid

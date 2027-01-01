import TraceSpin.Support

/-! Two local laws at one witness and a filtration bound. The latter can be checked solely on the list of names. -/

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
namespace AxialCurrent

structure TwoT (T : Theory) : Prop where
  chiral : ∀ α, T.δb α T.φ = 0
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

def LowJ (T : Theory) : Prop := ∀ μ γ, T.J μ γ ∈ T.dim 7

def TwoMultiplet (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T ∧
    ∃ (a : ℝ), TwoT (withNumbers (P.limit s).T a 0 0)

variable {T : Theory}

def jb (T : Theory) (j k l) := T.bi (fun μ => T.Jb μ l) j k

def mixedQ (T : Theory) (i l : Fin 2) : Module.End ℂ T.L :=
  T.δ i * T.δb l + T.δb l * T.δ i

def answer (T : Theory) (j k i) := T.δ i (T.bi T.R j k) - TraceSpin.j T j k i

def source (T : Theory) (j i k l) := T.δb l (TraceSpin.j T j k i) - T.δ i (jb T j k l)

def axial (T : Theory) (j i k l) := mixedQ T i l (T.bi T.R j k)

theorem mix_applied (al : LabelAlgebraT T) (i l V) :
    mixedQ T i l V = (T.a : ℂ) • T.dd i l V := al.mixed i l V

theorem low_of_names {P : Programme} {E : Euclid P} {n : Names}
    (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (names : Named P n) (d : ∀ μ i, n.J μ i ∈ Label.dim 7) (s : Selection P.R) :
    LowJ (P.limit s).T := by
  intro μ i
  rw [(built l c ch s).dim]
  exact ⟨_,d μ i,(names s).J μ i⟩

end AxialCurrent

#print axioms AxialCurrent.mix_applied
#print axioms AxialCurrent.low_of_names

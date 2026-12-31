import BoundaryWords.Forward
import BoundaryWords.WordSize

/-! The physical sea ratio appears at most once even when the number of factors or test differences is large. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}
variable {A B L : SeriesWord} {u : ShiftedMark} {b e : ℕ}

def readingAt (D : Notes tr) (i : ℕ) (μ : Fin 4) (L : SeriesWord) (N j : ℕ) :=
  wordO D.R D.z i N (shifted (PairedWords.delta tr μ N) j L)

def WordSize (D : Notes tr) (i : ℕ) (μ : Fin 4) (K : Label → ℕ) (b : ℕ) : Prop :=
  ∀ L : SeriesWord, Gain tr (b + costOf K L) (depth L) (readingAt D i μ L)

theorem reading_size (q : Reference tr i M) (p : Powers D i M K) (μ : Fin 4) :
    ∃ b, WordSize D i μ K b := by
  obtain ⟨b,g⟩ := q.partition
  refine ⟨b,fun L => ⟨1,zero_le_one,?_⟩⟩
  filter_upwards [g,q.mass,p.words μ L] with N h m a j
  rw [readingAt,inserted_expect,one_mul,pow_add,mul_assoc]
  have e := expectation_envelope (tr.lattice i N).even (inserted_good D i N _)
    m.1 m.2 (tr.β i N) (a j)
  have s := scale_pos tr N
  have t := tr.a_pos N
  exact e.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (by positivity))

theorem shift_identity (D : Notes tr) (i : ℕ) (μ : Fin 4) (L : SeriesWord) :
    firstDiff (readingAt D i μ L) = readingAt D i μ (progressed L) - readingAt D i μ L := by
  funext N j
  simp only [firstDiff,readingAt,Pi.sub_apply,progress_eval]

#print axioms BoundaryWords.readingAt
#print axioms BoundaryWords.WordSize
#print axioms BoundaryWords.reading_size
#print axioms BoundaryWords.shift_identity

end BoundaryWords
end

import NativeDelay.Alphabet

/-! Only the finite alphabet is needed for preservation of the existing iterated lattice limit. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit GoT
variable {D₀ D₁ : Renormalization (massless tr)}

open LatticeGap (Vacua IsLatticeLimit)

theorem Alphabet.corr (e : Alphabet D D') {k : ℕ} (V : Fin k → Label) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ f, D.corr i N V f = D'.corr i N V f := by
  classical
  filter_upwards [e (Finset.univ.image V)] with i p
  filter_upwards [p] with N h
  exact fun f => same_corr f fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem Alphabet.transfer (a : Alphabet D D')
    {v : Vacua} (e : IsLatticeLimit D v) : IsLatticeLimit D' v := by
  refine ⟨?_,e.continues,e.onto,e.dim,e.star,e.bounded,e.null⟩
  obtain ⟨box,m⟩ := e.converges
  refine ⟨box,fun k V f o => ?_⟩
  obtain ⟨l,z⟩ := m k V f o
  refine ⟨?_,z⟩
  filter_upwards [l,a.corr V] with i t p
  exact t.congr' (p.mono fun N q => q f)

theorem Implements.limit_iff (a : Implements D E J) (c : Implements D' E J)
    (e : WeightTurn.Release E) (v : Vacua) : IsLatticeLimit D v ↔ IsLatticeLimit D' v :=
  ⟨(a.alphabet c e).transfer,(c.alphabet a e).transfer⟩

end NativeDelay

#print axioms NativeDelay.Alphabet.corr
#print axioms NativeDelay.Alphabet.transfer
#print axioms NativeDelay.Implements.limit_iff

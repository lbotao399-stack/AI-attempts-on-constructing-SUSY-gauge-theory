import ReadingFit.Short
import ReadingFit.Failure

/-! A complete concrete model of the spinor test map. It uses all ordered component rows on the flat cover, before imposing invariant-subspace relations. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

abbrev BasisAt (d : ℕ) := {l : Word // weight l = d}
abbrev DataAt (d : ℕ) := BasisAt d → ℂ

def readFlat (P : Symbol) (d : ℕ) : ArrayRow →ₗ[ℂ] DataAt d :=
  LinearMap.pi fun l => (LinearMap.proj l.val).comp (tensor P)

def spinFlat (d : ℕ) : Module.End ℂ (DataAt d) :=
  LinearMap.pi fun l => phase l.val • LinearMap.proj l

def flat (P : Symbol) (h : AtOrigin P) : Tests ArrayRow DataAt where
  probes := Unit
  orders := fun _ => []
  symbol := P
  origin := h
  sample := fun _ => LinearMap.id
  read := readFlat P
  turn := rho
  spin := spinFlat
  component := fun n _ l e => LinearMap.proj (⟨l, by simpa [curvature] using e⟩ : BasisAt n)
  separate := by
    intro d _ x p
    funext l
    exact p () l.val (by simp [curvature,l.property])
  evaluate := by intros; rfl
  before := by intros; rfl
  after := by intros; rfl

theorem flat_coincide (P Q : Symbol) (h : AtOrigin P) (k : AtOrigin Q) :
    (flat P h).samplesIn (flat Q k) := fun _ => ⟨(),rfl,rfl⟩

open scoped Classical

def flatColumn : Family DataAt ArrayRow := fun d =>
  LinearMap.pi fun α => LinearMap.pi fun l =>
    if e : weight l = d then if α=0 then LinearMap.proj ⟨l,e⟩ else 0 else 0

theorem flat_at {d : ℕ} (v : DataAt d) (α : Multi) (l : Word) :
    flatColumn d v α l = if e : weight l = d then if α=0 then v ⟨l,e⟩ else 0 else 0 := by
  classical
  by_cases e : weight l = d <;> by_cases a : α=0 <;> simp [flatColumn,e,a]

end ReadingFit

#print axioms ReadingFit.flat_coincide
#print axioms ReadingFit.flat_at

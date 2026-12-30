import SectorFourth.Maps
import SectorFourth.Factor

/-! Observations of finite linear combinations of ordered monomials. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {α β : Type} {K : α → α → ℂ}
variable {ι : Type} [Fintype ι]

structure Probe (α ι : Type) where
  coeff : ι → ℂ
  word : ι → List α

abbrev Double (α : Type) := Sum α α

def direct (P : Probe α ι) (K : α → α → ℂ) : ℂ :=
  ∑ i, P.coeff i * wickValue K (P.word i)

def left (P : Probe α ι) (i : ι) : List (Double α) := (P.word i).map Sum.inl

def right (P : Probe α ι) (i : ι) : List (Double α) := (P.word i).map Sum.inr

def reflected (P : Probe α ι) (G : Double α → Double α → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (P.coeff i) * P.coeff j * wickValue G (left P i ++ right P j)

def separate (K : α → α → ℂ) : Double α → Double α → ℂ
  | .inl a, .inl b => conj (K a b)
  | .inr a, .inr b => K a b
  | _, _ => 0

omit [Fintype ι] in
theorem cut (P : Probe α ι) (K : α → α → ℂ) (i j : ι) :
    wickValue (separate K) (left P i ++ right P j) =
      conj (wickValue K (P.word i)) * wickValue K (P.word j) := by
  have h : ∀ a ∈ left P i, ∀ b ∈ right P j, separate K a b = 0 := by
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rfl
  rw [wick_append _ _ _ h,left,right,wick_map,wick_map,← wick_conj]
  rfl

theorem reflected_split (P : Probe α ι) (K : α → α → ℂ) :
    reflected P (separate K) = conj (direct P K) * direct P K := by
  rw [reflected, direct, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [cut]
  ring

#print axioms SectorFourth.Probe
#print axioms SectorFourth.Double
#print axioms SectorFourth.direct
#print axioms SectorFourth.left
#print axioms SectorFourth.right
#print axioms SectorFourth.reflected
#print axioms SectorFourth.separate
#print axioms SectorFourth.cut
#print axioms SectorFourth.reflected_split

end SectorFourth
end

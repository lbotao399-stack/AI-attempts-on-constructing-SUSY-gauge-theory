import ReadingFit.OffDiagonal

/-! A supported column in measured coordinates. In bare coordinates it has nonzero entries at higher order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable (K : Kernel) (M : ℕ) [NeZero M]

def delta (j : Spin) (a : Fin 3) (p : Atom) : ℂ :=
  if p = (0,j,a) then 1 else 0

def seed (j : Spin) (a : Fin 3) : Atom → ℂ :=
  solve degree (slot (table K M)) (delta j a)

theorem seed_read (j : Spin) (a : Fin 3) :
    slot (table K M) (seed K M j a) = delta j a :=
  (physical_origin K M).tri.solved _

theorem bare_constant (P : Symbol) (h : AtOrigin P) (x : Atom → ℂ) (i : Spin) (c : Fin 3) :
    slot P x (0,i,c) = x (0,i,c) := by
  apply h.tri
  intro j v
  simp [degree,mass_zero] at v

theorem seed_constant (j i : Spin) (a c : Fin 3) :
    seed K M j a (0,i,c) = if i=j ∧ c=a then 1 else 0 := by
  rw [← bare_constant _ (physical_origin K M) (seed K M j a) i c,seed_read]
  simp [delta]

theorem read_one (x : Atom → ℂ) (c : Fin 3) (z : ℂ)
    (h : ∀ i : Spin, x (0,i,c) = if i=0 then z else 0) :
    slot (table K M) x (query c) = x (query c) - (cost K M:ℂ)*z := by
  rw [(physical_origin K M).expansion,sub_eq_add_neg]
  congr 1
  simp only [query,first_lower,Finset.sum_singleton,term,lowerIndex,tsub_self,h]
  rw [Finset.sum_eq_single (0:Spin),mixed,if_pos rfl,neg_mul]
  · intro i _ hi
    rw [if_neg hi,mul_zero]
  · simp

end ReadingFit

#print axioms ReadingFit.seed_read
#print axioms ReadingFit.bare_constant
#print axioms ReadingFit.seed_constant
#print axioms ReadingFit.read_one

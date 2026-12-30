import SelectedSector.RecurringClass
import SelectedSector.PlateauDecay

/-! The finite delays may depend on the entire earlier list of
cutoffs, most recent first. The recovery length may also depend on
the chosen cutoff. There is no bound on later delays. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


structure Delays where
  first : ℕ
  onset : List Mesh → ℕ → ℕ → ℕ → ℕ
  recovery : List Mesh → ℕ → ℕ → ℕ → ℕ → ℕ

structure Entrance (P : Plateaus) (S : Set ℕ) (j : ℕ) where
  earlier : List Mesh
  b : ℕ
  s : ℕ
  frequent : Recurs S b (P.k j)

variable {P : Plateaus} {S : Set ℕ} {j : ℕ}

structure Passage (B : Entrance P S j) (D : Delays) where
  n : ℕ
  length : ℕ
  inside : 0 < n ∧ n < length
  onset : D.onset B.earlier j B.b B.s ≤ n
  recovery : n + D.recovery B.earlier j B.b B.s n ≤ length
  chosen : B.b + P.k j*n ∈ S
  frequent : Recurs S (B.b + P.k j*length) (P.k (j+1))
  height : (j:ℝ) ≤ ((B.s+n:ℕ):ℝ)^(P.θ j)
  small : ∀ r ∈ Finset.range (j+1), (P.cut j B.b B.s n).logCost r < 1 / ((j:ℝ)+1)

variable (D : Delays) (B : Entrance P S j)

theorem Entrance.exists_passage : Nonempty (Passage B D) := by
  obtain ⟨n,hn,h₁,h₂,h₃,h₄⟩ := (B.frequent.points.and_eventually
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop (D.onset B.earlier j B.b B.s)).and
      (P.affordable j B.b B.s)))).exists
  obtain ⟨m,hm,h₅,h₆⟩ := ((B.frequent.next (P.pos (j+1))).and_eventually
    ((eventually_gt_atTop n).and
      (eventually_ge_atTop (n + D.recovery B.earlier j B.b B.s n)))).exists
  exact ⟨⟨n,m,⟨h₁,h₅⟩,h₂,h₆,hn,hm,h₃,h₄⟩⟩

def Entrance.pass : Passage B D := Classical.choice (B.exists_passage D)

def Entrance.mesh := P.cut j B.b B.s (B.pass D).n

def Entrance.next : Entrance P S (j+1) where
  earlier := B.mesh D :: B.earlier
  b := B.b + P.k j*(B.pass D).length
  s := B.s + (B.pass D).length
  frequent := (B.pass D).frequent

theorem Entrance.before_next : (B.mesh D).oldDepth < (B.next D).b :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (B.pass D).inside.2 (P.pos j)) B.b

theorem Entrance.before_next_new : (B.mesh D).N < (B.next D).s :=
  Nat.add_lt_add_left (B.pass D).inside.2 B.s

#print axioms XuGap.SelectedSector.Delays
#print axioms XuGap.SelectedSector.Entrance
#print axioms XuGap.SelectedSector.Passage
#print axioms XuGap.SelectedSector.Entrance.exists_passage
#print axioms XuGap.SelectedSector.Entrance.pass
#print axioms XuGap.SelectedSector.Entrance.mesh
#print axioms XuGap.SelectedSector.Entrance.next
#print axioms XuGap.SelectedSector.Entrance.before_next
#print axioms XuGap.SelectedSector.Entrance.before_next_new
end XuGap.SelectedSector

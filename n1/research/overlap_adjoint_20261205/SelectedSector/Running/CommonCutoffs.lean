import SelectedSector.PlateauChoice

/-! One original subsequence for all powers. The selected spacings
can also meet the additional finite requirements in Delays. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


structure Diagonal (P : Plateaus) (S : Set ℕ) (D : Delays) where
  start : ∀ j, Entrance P S j
  first : D.first ≤ (start 0).b
  zero : (start 0).s = 0
  initial : (start 0).earlier = []
  advance : ∀ j, start (j+1) = (start j).next D

theorem Plateaus.select (P : Plateaus) (S : Set ℕ) (hS : ∃ᶠ m in atTop, m ∈ S) (D : Delays) :
    Nonempty (Diagonal P S D) := by
  obtain ⟨b,⟨_,hb⟩,hd⟩ :=
    ((recurring_points hS (P.pos 0)).and_eventually (eventually_ge_atTop D.first)).exists
  let z : Entrance P S 0 := ⟨[],b,0,hb⟩
  let chain (j : ℕ) : Entrance P S j :=
    Nat.rec (motive := fun l => Entrance P S l) z (fun _ B => B.next D) j
  have hzero : chain 0 = z := by unfold chain; rfl
  refine ⟨⟨chain,?_,?_,?_,?_⟩⟩
  · rw [hzero]
    exact hd
  · rw [hzero]
  · rw [hzero]
  · intro j
    unfold chain
    rfl

variable {P : Plateaus} {S : Set ℕ} {D : Delays} (A : Diagonal P S D)

def Diagonal.cut (j : ℕ) := (A.start j).mesh D

theorem Diagonal.visit (j : ℕ) : (A.cut j).oldDepth ∈ S :=
  ((A.start j).pass D).chosen

theorem Diagonal.constant (j l : ℕ) :
    (A.cut j).n₀ = (A.cut l).n₀ ∧ (A.cut j).oldRatio = (A.cut l).oldRatio :=
  ⟨rfl,rfl⟩

theorem Diagonal.increasing : StrictMono (fun j => (A.cut j).oldDepth) ∧
    StrictMono (fun j => (A.cut j).N) := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro j
    have h : (A.cut j).oldDepth < (A.start (j+1)).b := by
      rw [A.advance]
      exact (A.start j).before_next D
    exact h.trans_le (Nat.le_add_right _ _)
  · apply strictMono_nat_of_lt_succ
    intro j
    have h : (A.cut j).N < (A.start (j+1)).s := by
      rw [A.advance]
      exact (A.start j).before_next_new D
    exact h.trans_le (Nat.le_add_right _ _)

theorem Diagonal.onset :
    Tendsto (fun j => ((A.cut j).N:ℝ)^(A.cut j).θ) atTop atTop :=
  tendsto_atTop_mono (fun j => ((A.start j).pass D).height) tendsto_natCast_atTop_atTop

theorem Diagonal.rapid (r : ℕ) :
    Tendsto (fun j => (A.cut j).logCost r) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j => ((A.cut j).logCost_pos r).le) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop r] with j hj
  exact (((A.start j).pass D).small r (Finset.mem_range.mpr (by omega))).le

#print axioms XuGap.SelectedSector.Diagonal
#print axioms XuGap.SelectedSector.Plateaus.select
#print axioms XuGap.SelectedSector.Diagonal.cut
#print axioms XuGap.SelectedSector.Diagonal.visit
#print axioms XuGap.SelectedSector.Diagonal.constant
#print axioms XuGap.SelectedSector.Diagonal.increasing
#print axioms XuGap.SelectedSector.Diagonal.onset
#print axioms XuGap.SelectedSector.Diagonal.rapid
end XuGap.SelectedSector

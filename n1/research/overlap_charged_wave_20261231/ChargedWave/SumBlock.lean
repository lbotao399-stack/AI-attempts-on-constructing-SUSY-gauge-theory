import ChargedWave.SumPrice
import ChargedWave.Menu

/-! Upper prices at all offsets and one positive reading at the start of the block. There is no price or reading for the odd column. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} {R : Renormalization tr} {n : Names}
  {f g : Test} {h : ℝ}

def Single (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ)
    (p e : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ b B K : ℝ, 0 < b ∧ ∃ k : ℕ,
    ∀ D : ℝ, 0 < D → ∀ A : ℕ, ∃ m ≥ A, ∃ᶠ i in atTop, ∃ᶠ N in atTop,
      ∀ j : ℕ, j = 0 ∨ j < d → ∃ u ≥ D,
        ‖scalar R n f g h (m+j) (p i) (e N) u‖ ≤ B ∧
        (j = 0 → u ≤ K * ((m:ℝ)+1)^k ∧ b ≤ ‖scalar R n f g h (m+j) (p i) (e N) u‖)

theorem single_tests (s : Selection R) (z : Shift) {d : ℕ}
    (v : Single R n f g h s.p s.c d) :
    rawBlocks s z (total n) (total n) f g h d ∧ rawHigh s z (total n) (total n) f g h := by
  obtain ⟨b,B,K,pos,k,w⟩ := v
  constructor
  · intro ε hp M
    obtain ⟨D,p,t⟩ := threshold hp B
    obtain ⟨m,y,y'⟩ := w D p M
    refine ⟨m,y,y'.mono fun _ r => r.mono fun _ a j => ?_⟩
    obtain ⟨u,o,l,_⟩ := a j.val (Or.inr j.isLt)
    exact sum_small z l (t u o)
  intro ρ p q C r
  obtain ⟨M,t⟩ := eventually_atTop.mp (beat p q (C/4) K k pos)
  obtain ⟨m,y,y'⟩ := w 1 one_pos M
  refine ⟨m,y'.mono fun _ a => a.mono fun _ u => ?_⟩
  obtain ⟨x,xp,_,s'⟩ := u 0 (Or.inl rfl)
  obtain ⟨xl,xv⟩ := s' rfl
  have e : C * ρ^m * x^2 < b := by
    have hp : 0 ≤ x := zero_le_one.trans xp
    apply lt_of_le_of_lt _ (show C * ρ^m * (K * ((m:ℝ)+1)^k)^2 < b by linarith only [t m y])
    gcongr
  exact sum_large z xv e

def SingleTest (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ f g : Test, TimeOrdered ![f,g] ∧
    ∃ h : ℝ, 0 < h ∧ Single P.R n f g h s.p s.c (window (P.limit s).T)

theorem pair_of_single {P : Programme} (v : SingleTest P n) : Pair P n := by
  intro s e
  obtain ⟨f,g,o,h,q,z⟩ := v s e
  exact ⟨f,g,o,total n,total n,total_mem n,total_mem n,h,q,single_tests s 0 z⟩

end ChargedWave

#print axioms ChargedWave.single_tests
#print axioms ChargedWave.pair_of_single

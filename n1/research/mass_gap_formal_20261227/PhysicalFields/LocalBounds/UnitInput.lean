import LocalBounds.RawSix
import LocalBounds.UniformProducts

/-!
# The genuine cutoff below the unit band

The energy pieces may be constructed in any way that gives the same
closed integer projections. The input and output use the very same
physical energy e, including at the upper endpoint e = 1.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {E : EnergyPieces D H}

def Compose.aligned (s : Sector D) (E : EnergyPieces D H) : Prop :=
  ∀ v : D, ∀ n : ℕ, 0 < n → E.read n v = s.P n v

theorem Compose.first_piece (h : aligned s E) (he : e ∈ Ioc (0:ℝ) 1) (k : ℕ) (x : H) :
    E.piece k (s.cut.core he.1.le x) = if k = 0 then s.P e x else 0 := by
  have eq (n : ℕ) (hn : 0 < n) : E.read n (s.cut.core he.1.le x) = s.P e x := by
    rw [h _ n hn]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact s.nest he.1.le (he.2.trans hn') x
  have a := eq (k+1) (by omega)
  rw [EnergyPieces.read,Finset.sum_range_succ,LinearMap.add_apply] at a
  by_cases hk : k = 0
  · subst k
    simpa using a
  · have b := eq k (Nat.pos_of_ne_zero hk)
    rw [EnergyPieces.read] at b
    rw [b] at a
    rw [if_neg hk]
    exact add_left_cancel (a.trans (add_zero _).symm)

def Compose.firstInput (h : aligned s E) (he : e ∈ Ioc (0:ℝ) 1) : EnergyInput E 1 where
  includeBand := s.cut.core he.1.le
  outside k hk x := by rw [first_piece h he,if_neg (by omega)]
  contract k x := by
    rw [first_piece h he]
    split
    · exact s.cut.core_contract he.1.le x
    · rw [norm_zero]; exact norm_nonneg _

theorem Compose.low_whole_word (h : aligned s E) (he : e ∈ Ioc (0:ℝ) 1)
    (A : Ops D) (v : H) :
    cutAt s e A v = s.P e (E.read 1 (A.act ((firstInput h he).includeBand v))) := by
  rw [h _ _ one_pos,cutAt,dif_pos he.1]
  change s.P e (A.act (s.cut.core he.1.le v) : H) =
    s.P e (s.P (1:ℕ) (A.act (s.cut.core he.1.le v) : H))
  rw [Nat.cast_one]
  apply ext_inner_left ℂ
  intro u
  rw [← s.cut.hermitian e he.1.le,← s.cut.hermitian e he.1.le,
    ← s.cut.hermitian 1 zero_le_one,s.nest he.1.le he.2]

variable {W ι : Type*} {n : ℕ} {C : ℝ} {b : ContDiffBump (0:ℝ)}

theorem Compose.unit_words (h : aligned s E)
    (S : W → SeparatedFields ι E n C b) (hc : 0 ≤ C)
    (l : List ι) (hl : l.Nodup) (c : ι → ContDiffBump (0:ℝ))
    (R : W → ℕ → SeparatedFields ι E n C b)
    (avg : ∀ w j i, TimeAverageOf ((R w j).field i) ((S w).field i)
      (timeDilate (timeBump (c i)) (2^j)))
    (F : W → ℕ → Ops D)
    (value : ∀ w j, (F w j).act = (S w).smoothWord
      (fun i => timeDilate (timeBump (c i)) (2^j)) l) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w, ∀ e ∈ Ioc (0:ℝ) 1,
      CauchySeq (fun j => cutAt s e (F w j)) ∧ ∀ j, ‖cutAt s e (F w j)‖ ≤ M := by
  obtain ⟨r,M,hM,H0⟩ := uniform_products (E := fun _ : W => E) S hc l hl c R avg
  refine ⟨M,hM,fun w e he => ?_⟩
  have a := H0 w 0 le_rfl
  rw [show ⌊(0:ℝ)⌋₊ + 1 = 1 by norm_num] at a
  simp only [add_zero,one_pow,mul_one] at a
  obtain ⟨⟨U,_,ht⟩,bound⟩ := a (firstInput h he) (s.P e) (s.cut.contract e he.1.le)
    (fun j => cutAt s e (F w j)) (by
      intro j v
      rw [low_whole_word h he,value])
  exact ⟨ht.cauchySeq,bound⟩

#print axioms XuGap.Compose.first_piece
#print axioms XuGap.Compose.low_whole_word
#print axioms XuGap.Compose.unit_words
end XuGap

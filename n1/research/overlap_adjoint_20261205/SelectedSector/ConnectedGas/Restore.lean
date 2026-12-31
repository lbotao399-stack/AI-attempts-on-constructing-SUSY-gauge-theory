import ConnectedGas.Packing
import ConnectedGas.Joint
import CanonicalBlocks.Table
import PhysicalKeys.Decoration

/-! Sum the signed joint table at a fixed original word. The repeated-key test acts on the entire word, independently of the individual assignments. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N) (u : Fin n → I)
open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {B : ℝ}
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (sq : squareRows C.price q)

def plain (h : ℝ) (x : Ω) (y : Finset Y) :=
  actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
    (A.read x) (fun i j => C.read x i j / (h:ℂ)^2) (incoming u key) y

theorem plain_word (ok : (incoming u key).Nodup) (x : Ω) (y : Finset Y) :
    plain A C key u h x y = wordRead (A.read x) (C.read x) (combined u key ok) h y := by
  rw [plain,← combined_order u key ok,CanonicalBlocks.pull_table]
  rfl

theorem duplicate (bad : ¬(incoming u key).Nodup) (x : Ω) (y : Finset Y)
    (τ : perVertex A C k key u s q h) :
    joint A C k key (atWord A C k key u τ) x y = 0 := by
  have e : ¬ admissible A C k (concatenate A C k key (atWord A C k key u τ)) := by
    rw [admissible,incoming_keys]
    exact bad
  rw [joint,reduced,if_neg e,map_zero]

include ha hh hs o p sq in
theorem recover_read (x : Ω) (y : Finset Y) :
    HasSum (fun τ : perVertex A C k key u s q h =>
        joint A C k key (atWord A C k key u τ) x y)
      (if (incoming u key).Nodup then plain A C key u h x y else 0) := by
  by_cases ok : (incoming u key).Nodup
  · rw [if_pos ok,plain_word A C key u ok]
    have e := (packed A C k key u ok s q h).hasSum_iff.mpr
      (independent_sum A C k (combined u key ok) ha hh zero_le_one hs o p sq x y)
    refine e.congr_fun fun τ => ?_
    rw [joint,packed_word A C k key u ok τ,reduced,if_pos (allowed _ _ _ _ _),state_read _ _ _ _ hh]
    rfl
  · simp only [if_neg ok,duplicate A C k key u ok]
    exact hasSum_zero

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.plain
#print axioms XuGap.ConnectedGas.plain_word
#print axioms XuGap.ConnectedGas.duplicate
#print axioms XuGap.ConnectedGas.recover_read

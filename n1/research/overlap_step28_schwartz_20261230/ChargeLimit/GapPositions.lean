import ChargeLimit.GapAxis
import Paper.Target

/-! The n-1 spatial gaps in actual four-space.
The coordinate at the first insertion is held fixed. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps
abbrev Tuple4 (n : ℕ) := Fin n → Space
variable {n k : ℕ} {χ : Fin 3} {X Y : Tuple4 n} {u : Points n} {j : Slot n}

def start (χ : Fin 3) (X : Tuple4 n) :=
  if h : 0 < n then X ⟨0,h⟩ χ.castSucc else 0

def walk (u : Points n) (k : ℕ) :=
  ∑ i ∈ Finset.range k, if h : i < n-1 then u ⟨i,h⟩ else 0

def gaps (χ : Fin 3) (X : Tuple4 n) (j : Slot n) :=
  X ⟨j.val+1,by omega⟩ χ.castSucc - X ⟨j.val,by omega⟩ χ.castSucc

def place (χ : Fin 3) (X : Tuple4 n) (u : Points n) (i : Fin n) : Space :=
  WithLp.toLp 2 fun μ => if μ = χ.castSucc then start χ X + walk u i.val else X i μ

lemma place_time (χ : Fin 3) (X : Tuple4 n) (u : Points n) (i : Fin n) :
    place χ X u i 3 = X i 3 := by
  have h : (3:Fin 4) ≠ χ.castSucc := (Fin.castSucc_ne_last χ).symm
  simp [place,h]

lemma place_plane (χ : Fin 3) (X : Tuple4 n) (i : Fin n) :
    place χ X 0 i χ.castSucc = start χ X := by simp [place,walk]

lemma walk_succ (j : Slot n) (u : Points n) :
    walk u (j.val+1) = walk u j.val + u j := by
  rw [walk,Finset.sum_range_succ,dif_pos j.isLt]
  rfl

lemma recover_gaps (χ : Fin 3) (X : Tuple4 n) (u : Points n) :
    gaps χ (place χ X u) = u := by
  ext1 j
  simp [gaps,place,walk_succ]

lemma walk_position (χ : Fin 3) (X : Tuple4 n) (i : Fin n) :
    start χ X + walk (gaps χ X) i.val = X i χ.castSucc := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => simp [walk,start,show 0 < n from hi]
  | succ i ih =>
    have h := ih (Nat.lt_of_succ_lt hi)
    have e := walk_succ (n := n) ⟨i,by omega⟩ (gaps χ X)
    change start χ X + walk (gaps χ X) (i+1) = _
    change walk (gaps χ X) (i+1) = walk (gaps χ X) i + _ at e
    rw [e,← add_assoc,h]
    simp [gaps]

theorem recover_points (χ : Fin 3) (X : Tuple4 n) :
    place χ X (gaps χ X) = X := by
  ext i μ
  by_cases h : μ = χ.castSucc
  · subst μ
    simp [place,walk_position]
  · simp [place,h]

end ChargeLimit.Heat.Gaps

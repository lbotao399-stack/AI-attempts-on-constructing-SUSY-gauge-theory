import ChargeLimit.GapOrdered
import ChargeLimit.GapTurn
import ChargeLimit.GapDisplace
import ChargeLimit.GapInduction

/-! Only one proper signed permutation is used to reach the
initial plane. It may mix a finite set of spin or derivative labels. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps
variable {n k : ℕ} {χ : Fin 3} {X Y : Tuple4 n} {u : Points n} {j : Slot n}
variable {R : Readings} {f : Tuple4 n → ℂ}

def Turns (R : Readings) (χ : Fin 3) :=
  ∀ n, ∀ f ∈ R n, ∃ k, ∃ g : Fin k → Tuple4 n → ℂ, (∀ i, g i ∈ R n) ∧
    ∃ c : Fin k → ℂ, ∀ X : Tuple4 n, Function.Injective X → f X = ∑ i, c i * g i (turn χ ∘ X)

def SliceZero (R : Readings) :=
  ∀ n, ∀ f ∈ R n, ∀ X : Tuple4 n, Function.Injective X → ∀ t : ℝ, (∀ i, X i 3 = t) → f X = 0

def family (R : Readings) (χ : Fin 3) : Family := fun n =>
  {g | ∃ f ∈ R n, ∃ X, OrderedTimes X ∧ g = fun u => f (place χ X u)}

lemma lines_place (f : Tuple4 n → ℂ) (χ : Fin 3) (X : Tuple4 n)
    (j : Slot n) (u : Points n) :
    sectionAt j u (fun v => f (place χ X v)) =
      fun r => f (suffix χ j r (place χ X (Function.update u j 0))) := by
  ext1 r
  rw [sectionAt,place_line]

theorem Turns.plane (h : Turns R χ) (z : SliceZero R) : Plane (family R χ) := by
  rintro n _ ⟨f,hf,X,ho,rfl⟩
  obtain ⟨k,g,hg,c,hc⟩ := h n f hf
  have hx := (ho.place χ 0).injective
  change f (place χ X 0) = 0
  rw [hc _ hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he := z n (g i) (hg i) _ ((turn_injective χ).comp hx) (start χ X)
    (fun j => (turn_time χ _).trans (place_plane χ X j))
  rw [he,mul_zero]

theorem Vanishes.distinct (h : Vanishes (family R χ))
    (c : Separate R) (p : Permutes R) : DistinctZero R := by
  refine Gaps.distinct c p (fun n f hf X ho => ?_)
  have e := h n (gaps χ X) (fun u => f (place χ X u)) ⟨f,hf,X,ho,rfl⟩
  rwa [recover_points] at e

end ChargeLimit.Heat.Gaps

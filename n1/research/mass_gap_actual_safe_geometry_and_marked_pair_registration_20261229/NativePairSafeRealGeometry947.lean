import XuGap.NativePairSafeGeometry947
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace XuGap.NativePairSafeRealGeometry947
noncomputable section
open XuGap.NativePairTorusCount947 XuGap.NativePairSafeGeometry947

/-- The actual integer floor margin has the fixed real clearance needed by
the physical finite short-chart roster, without changing the grid. -/
theorem floor_margin (n:ℕ) (δ:ℝ) (_hδ:0≤δ) (h2:2≤δ*n):
    δ*(n:ℝ)/2≤(Nat.floor (δ*(n:ℝ)):ℝ) ∧
    (Nat.floor (δ*(n:ℝ)):ℝ)≤δ*n:=by
  have h₁:=Nat.floor_le (show 0≤δ*(n:ℝ) by positivity)
  have h₃:=Nat.lt_floor_add_one (δ*(n:ℝ))
  constructor
  · linarith
  · exact h₁

theorem safePair_real_clearance (n:ℕ) [NeZero n] (δ:ℝ)
    (hn:0<(n:ℝ)) (hδ:0≤δ) (h2:2≤δ*n)
    (x y:Grid n) (hs:safePair n (Nat.floor (δ*(n:ℝ))) x y=true):
    (∃ j:Fin 4, δ/2≤((min ((y-x) j).val (n-((y-x) j).val):ℕ):ℝ)/n) ∧
    (∀ j:Fin 4, ((min ((y-x) j).val (n-((y-x) j).val):ℕ):ℝ)/n≤1/2-δ/2):=by
  obtain ⟨hr,_⟩:=floor_margin n δ hδ h2
  obtain ⟨⟨i,hi⟩,hall⟩:=safePair_integer_clearance n _ x y hs
  have hh : (2:ℝ)*(↑(n/2):ℝ)≤(n:ℝ):=by
    exact_mod_cast (show 2*(n/2)≤n by omega)
  refine ⟨⟨i,?_⟩,?_⟩
  · apply (le_div_iff₀ hn).2
    have ht : (Nat.floor (δ*(n:ℝ)):ℝ)≤
        ((min ((y-x) i).val (n-((y-x) i).val):ℕ):ℝ):=by exact_mod_cast hi
    linarith
  · intro j
    apply (div_le_iff₀ hn).2
    have ht : ((min ((y-x) j).val (n-((y-x) j).val):ℕ):ℝ)+
        (Nat.floor (δ*(n:ℝ)):ℝ)≤(↑(n/2):ℝ):=by exact_mod_cast hall j
    linarith
end
end XuGap.NativePairSafeRealGeometry947
#print axioms XuGap.NativePairSafeRealGeometry947.floor_margin
#print axioms XuGap.NativePairSafeRealGeometry947.safePair_real_clearance

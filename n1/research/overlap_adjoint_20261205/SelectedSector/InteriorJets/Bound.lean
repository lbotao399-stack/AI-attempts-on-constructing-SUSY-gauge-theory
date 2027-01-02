import InteriorJets.Array

/-! The integrated sum will need a uniform bound on each simultaneous-event subarray. First take the larger sum over every output and every branch. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {ι χ J T Seed E : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K n : ℕ}
    (blocked : Seed → Finset T) (g : Fin n → Record T J)
    {R d : ℝ} (pr : 0 < R) (lo : 1 < d) (hi : d < 2)
    {chart : Set (ι → ℝ)} (Z : chart → E → ι → ℝ) (x : E)
    (dz : ∀ z, ContDiff ℝ K (Z z)) (mz : ∀ y, Measurable (fun z => Z z y))
    (center : ∀ z, Z z x = z.val)
    {Y : Type} [Fintype Y] (f : Y → chart → E → ℂ)
    (df : ∀ y z, ContDiff ℝ K (f y z)) (mf : ∀ y u, Measurable (fun z => f y z u))
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)

def controls (χ : Type) [Fintype χ] (K : ℕ) (d H : ℝ) : Prop :=
  ∀ {ι E J : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (coord : J × χ ↪ ι) {R D : ℝ}, 0 < R → 0 ≤ D →
      ∀ (Z : E → ι → ℝ) (x : E), ContDiff ℝ K Z →
        (∀ k : ℕ, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Z x‖ ≤ R * D^k) →
        ∀ j k, k ≤ K →
          ‖iteratedFDeriv ℝ k (fun y => radial coord (2*R) (8*R) j (Z y)) x‖ ≤ (H*D)^k ∧
          ‖iteratedFDeriv ℝ k (fun y => radial coord R (d*R) j (Z y)) x‖ ≤ (H*D)^k

theorem before_scale (χ : Type) [Fintype χ] (K : ℕ) (d : ℝ) (hd : 1 < d) :
    ∃ H : ℝ, 1 ≤ H ∧ controls χ K d H :=
  paired χ K hd

variable {D H C P : ℝ} (hd : 0 ≤ D) (hh : 1 ≤ H) (loss : controls χ K d H)
    (bz : ∀ z k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k (Z z) x‖ ≤ R * D^k)
    (price : ∀ z k, k ≤ K → ∑ y, ‖iteratedFDeriv ℝ k (f y z) x‖ ≤ C^k * P)

include pr lo hi dz df hm hv hd hh loss bz price in
theorem entry_price (z : chart) :
    (∑ p : picks g, ∑ y, ‖entry coord blocked g Z x f v R d p y z‖) ≤
       (4*(H*D)*(∑ i, ((g i).guards.length:ℝ)) + C)^m * P := by
  refine le_trans ?_ (held_price coord blocked g pr lo hi (Z z) x (dz z) hd hh
    (loss coord pr hd (Z z) x (dz z) (bz z)) (fun y => f y z)
    (fun y => df y z) (price z) m hm)
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun y _ =>
    on_unit v hv (split coord blocked g R d (Z z) (f y z) p) x

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.controls
#print axioms XuGap.InteriorJets.before_scale
#print axioms XuGap.InteriorJets.entry_price

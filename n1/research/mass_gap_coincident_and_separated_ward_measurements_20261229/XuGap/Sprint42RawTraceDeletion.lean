import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Trace action (7)-(9), constant profile. Work at fixed links in centered
operator order. K = (1-D) C⁻¹, P is the undivided two-letter coefficient.
Every input is in the same history. There is no inverse vacuum amplitude.
-/
namespace XuGap.Sprint42.Deletion
variable {k ι : Type*} [CommRing k]

/-- Both deletions (1), with the equation at the front of three letters. -/
def front (K P : ι → ι → k) (i a b c : ι) : k :=
  K i a * P b c - K i b * P a c + K i c * P a b

/-- Trace action (9) replaces each letter by X-DX. Moving each DX to the
front gives signs +,-,+,- before the subtraction. q is the four-letter
coefficient with the original order. -/
def hit (K P : ι → ι → k) (q : k) (a b c d : ι) : k :=
  (q - front K P a b c d) + (q + front K P b a c d) +
  (q - front K P c a b d) + (q + front K P d a b c)

/-- Both orientations of each cross contraction are included after the
factor two. The remaining letters stay in the original order. -/
def cross (K P : ι → ι → k) (a b c d : ι) : k :=
  K a c * P b d - K a d * P b c - K b c * P a d + K b d * P a c

theorem ordered_hit (K P : ι → ι → k) (skew : ∀ i j, K j i = -K i j)
    (q : k) (a b c d : ι) :
    hit K P q a b c d = 4*q + 2*(cross K P a b c d - K a b * P c d - K c d * P a b) := by
  unfold hit front cross
  rw [skew a b, skew a c, skew a d, skew b c, skew b d, skew c d]
  ring

/-- ch is the two-valued chirality of an original letter. The exact charge
selection on the undivided two-letter coefficient is the only input on P. -/
theorem charged_hit (K P : ι → ι → k) (skew : ∀ i j, K j i = -K i j)
    (ch : ι → Bool) (charge : ∀ i j, ch i = ch j → P i j = 0)
    (q : k) {a b c d : ι} (ab : ch a = ch b) (cd : ch c = ch d) :
    hit K P q a b c d = 4*q + 2*cross K P a b c d := by
  rw [ordered_hit K P skew, charge a b ab, charge c d cd]
  simp

theorem common_chirality (K P : ι → ι → k) (ch : ι → Bool)
    (charge : ∀ i j, ch i = ch j → P i j = 0)
    {a b c d : ι} (ab : ch a = ch b) (cd : ch c = ch d) (ac : ch a = ch c) :
    cross K P a b c d = 0 := by
  have bc := ab.symm.trans ac
  simp [cross, charge b d (bc.trans cd), charge b c bc,
    charge a d (ac.trans cd), charge a c ac]

/-- Equal chirality on the *literal* two mass stencils suffices at arbitrary
overlap. The inputs are complete ordered pairs, so no extra half is applied. -/
theorem smeared_equal_chirality {α : Type*}
    (K P : ι → ι → k) (skew : ∀ i j, K j i = -K i j)
    (ch : ι → Bool) (charge : ∀ i j, ch i = ch j → P i j = 0)
    (s : Finset α) (w q : α → k) (a b c d : α → ι) (u : k)
    (ab : ∀ i ∈ s, ch (a i) = ch (b i)) (cd : ∀ i ∈ s, ch (c i) = ch (d i))
    (ac : ∀ i ∈ s, ch (a i) = ch (c i)) :
    u * (∑ i ∈ s, w i * hit K P (q i) (a i) (b i) (c i) (d i)) =
      4*u * ∑ i ∈ s, w i * q i := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [charged_hit K P skew ch charge _ (ab i hi) (cd i hi),
    common_chirality K P ch charge (ab i hi) (cd i hi) (ac i hi)]
  ring

/-- When an ordinary pair is replaced by the corrected one, the subtracted
scalar S must be restored here. The cross sum Z has no distance cutoff. -/
theorem corrected_pair (u G S Z : k) :
    u * (4*G + 2*Z) = 4*u*(G-S) + 4*u*S + 2*u*Z := by
  ring

end XuGap.Sprint42.Deletion

#print axioms XuGap.Sprint42.Deletion.ordered_hit
#print axioms XuGap.Sprint42.Deletion.charged_hit
#print axioms XuGap.Sprint42.Deletion.common_chirality
#print axioms XuGap.Sprint42.Deletion.smeared_equal_chirality
#print axioms XuGap.Sprint42.Deletion.corrected_pair

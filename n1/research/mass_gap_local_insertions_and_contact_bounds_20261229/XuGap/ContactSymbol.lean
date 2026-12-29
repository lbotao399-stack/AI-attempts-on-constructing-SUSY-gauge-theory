import XuGap.ContactRoots

/-! The central difference, the negative displaced face, and coordinate
reflections before the fourfold average. -/
namespace XuGap.ContactSymbol
noncomputable section
open XuGap.ContactClover XuGap.ContactRoots Finset
open scoped ComplexConjugate

theorem central (z Z : ℂ) (h : z * Z = 1) :
    (z - Z) * (1 + Z) / 4 = ((2 + z + Z) / 4) * (1 - Z) := by
  linear_combination h / 2

theorem negative_face (z Z y Y : ℂ) (hz : z * Z = 1) (hy : y * Y = 1) :
    (1 + Z) * (z*y*(1-Y)) = (1+z) * (y-1) := by
  linear_combination (y - 1) * hz - ((1 + Z) * z) * hy

theorem two_bonds (z Z y Y x b c d w u v : ℂ)
    (hz : z * Z = 1) (hy : y * Y = 1) (hx : (z-1)*(1-Z) = -x) :
    (-(1+Z)/2 * (w*b + u*c + v*d)) * (z*y*(1-Y)) +
    (-(1+Z)/2 * w * (1-Y) * (z-1)) * (-(z*y*(1-Z))) =
    -(1+z)*(y-1) * (w*(x+b) + u*c + v*d) / 2 := by
  have hn := negative_face z Z y Y hz hy
  linear_combination -(w*(x+b) + u*c + v*d)/2 * hn +
    (1+Z)*z*y*(1-Y)*w/2 * hx

def freq (z : ℂ) : ℝ := 2 - 2 * z.re

def phase (z y : ℂ) : ℂ := -(1+z)*(y-1)/2

theorem reflect (z y : ℂ) :
    phase z y + phase (conj z) y + phase z (conj y) + phase (conj z) (conj y) =
      4 * ((q (freq z) * freq y / 2 : ℝ) : ℂ) := by
  unfold phase q freq
  push_cast
  have e (u : ℂ) : conj u = 2 * (u.re : ℂ) - u := by
    apply Complex.ext <;> simp
    ring
  rw [e z, e y]
  ring

variable {ι : Type*} [Fintype ι]

theorem avg_two (τ : Equiv.Perm ι) (f : ι → ι → ℂ) :
    ∑ i, ∑ j, (f i j + f (τ i) j + f i (τ j) + f (τ i) (τ j)) =
      4 * (∑ i, ∑ j, f i j) := by
  have h (i : ι) : (∑ j, f i (τ j)) = ∑ j, f i j := Equiv.sum_comp τ (f i)
  have g : (∑ i, ∑ j, f (τ i) j) = ∑ i, ∑ j, f i j := by
    exact Equiv.sum_comp τ (fun i => ∑ j, f i j)
  simp only [sum_add_distrib, h, g]
  ring

def multiplier (w : ℝ → ℝ) (x b c d : ℝ) : ℝ :=
  (w b * (x+b) + w c * c + w d * d) / (x+b+c+d)

def complexTotal (z : ι → ℂ) (w : ℝ → ℝ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, phase (z i) (z j) *
    (multiplier w (freq (z i)) (freq (z j)) (freq (z k)) (freq (z l)) : ℂ)

theorem reduction (z : ι → ℂ) (τ : Equiv.Perm ι) (ht : ∀ i, z (τ i) = conj (z i))
    (w : ℝ → ℝ) : complexTotal z w = (total (fun i => freq (z i)) w : ℂ) := by
  let f (i j : ι) := ∑ k, ∑ l, phase (z i) (z j) *
    (multiplier w (freq (z i)) (freq (z j)) (freq (z k)) (freq (z l)) : ℂ)
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  change 4 * (∑ i, ∑ j, f i j) = _
  rw [← avg_two τ f]
  have h (i : ι) : freq (conj (z i)) = freq (z i) := by simp [freq]
  unfold total
  simp only [Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [f, ht, h, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [← add_mul, ← add_mul, ← add_mul, reflect]
  unfold multiplier kernel
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem sharp (z : ι → ℂ) (τ σ : Equiv.Perm ι) (r : ℂ)
    (ht : ∀ i, z (τ i) = conj (z i)) (hs : ∀ i, z (σ i) = r * z i)
    (hr : r ≠ 1) (hr2 : r ^ 2 ≠ 1)
    (hz : ∀ i, (z i).re ^ 2 + (z i).im ^ 2 = 1) :
    complexTotal z q = (Fintype.card ι : ℂ)^4 / 8 ∧
    complexTotal z (fun _ => 1) = (Fintype.card ι : ℂ)^4 / 2 ∧
    complexTotal z q = complexTotal z (fun _ => 1) / 4 := by
  have h := exact_ratio z σ r hs hr hr2 hz
  dsimp only at h
  rw [reduction z τ ht q, reduction z τ ht (fun _ => 1)]
  unfold freq
  rw [h.1, h.2.1]
  push_cast
  constructor
  · rfl
  constructor
  · rfl
  · ring

end
end XuGap.ContactSymbol

#print axioms XuGap.ContactSymbol.central
#print axioms XuGap.ContactSymbol.negative_face
#print axioms XuGap.ContactSymbol.two_bonds
#print axioms XuGap.ContactSymbol.freq
#print axioms XuGap.ContactSymbol.phase
#print axioms XuGap.ContactSymbol.reflect
#print axioms XuGap.ContactSymbol.avg_two
#print axioms XuGap.ContactSymbol.multiplier
#print axioms XuGap.ContactSymbol.complexTotal
#print axioms XuGap.ContactSymbol.reduction
#print axioms XuGap.ContactSymbol.sharp

import XuGap.Sprint30AxialRegister

/-! One spin entry of a direct double hit with actual common-site
adjoint colour pairing. The remaining field has its own site sum. -/

noncomputable section
open MeasureTheory
namespace XuGap.Sprint30
namespace Ordered

abbrev Spin := Fin 4
abbrev Color := Fin 3 → ℂ
abbrev Row (S : Type*) := S → Color

/-- Field-order spin matrix Γ = (C⁻¹)ᵀ B_N(v) C⁻¹. -/
def gamma (K B : Spin → Spin → ℂ) (i j : Spin) : ℂ :=
  ∑ k, ∑ l, K k i * B k l * K l j

theorem gamma_skew (K B : Spin → Spin → ℂ) (hs : ∀ k l, B l k = -B k l) (i j : Spin) :
    gamma K B j i = -gamma K B i j := by
  unfold gamma
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [hs k l]
  ring

/-- No complex conjugation in the transpose pairing. -/
def metric (x y : Color) : ℂ := ∑ k, x k * y k

theorem metric_symm (x y : Color) : metric y x = metric x y :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {S : Type*} [Fintype S]

/-- Extract i then j from the half form with two distinct source tags.
Their odd interchange gives the minus on the reversed term. -/
def ordered (a u v : ℂ) (Γ : Spin → Spin → ℂ) (i j : Spin) (f : S → ℂ)
    (X Y : Row S) : ℂ :=
  ∑ x, (a * f x / 2) * (u * v * Γ i j * metric (X x) (Y x) -
    v * u * Γ j i * metric (Y x) (X x))

def contraction (g : ℂ) (f : S → ℂ) (X Y : Row S) : ℂ :=
  ∑ x, f x * g * metric (X x) (Y x)

theorem coefficient (a u v : ℂ) {Γ : Spin → Spin → ℂ} (hs : ∀ i j, Γ j i = -Γ i j)
    (i j : Spin) (f : S → ℂ) (X Y : Row S) :
    ordered a u v Γ i j f X Y = a * u * v * contraction (Γ i j) f X Y := by
  unfold ordered contraction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hs i j, metric_symm (X x)]
  ring

/-- With z = √a each local equation has scale z³. -/
theorem equations {a z : ℂ} (hz : z ^ 2 = a)
    {Γ : Spin → Spin → ℂ} (hs : ∀ i j, Γ j i = -Γ i j)
    (i j : Spin) (f : S → ℂ) (X Y : Row S) :
    ordered a (z ^ 3) (z ^ 3) Γ i j f X Y =
      a ^ 4 * contraction (Γ i j) f X Y := by
  rw [coefficient _ _ _ hs, ← hz]
  ring

/-- Y is now an actual unscaled component of the copied column, which
does not introduce an extra site-weight factor. -/
theorem raw (a z : ℂ) {Γ : Spin → Spin → ℂ} (hs : ∀ i j, Γ j i = -Γ i j)
    (i j : Spin) (f : S → ℂ) (X Y : Row S) :
    ordered a (z ^ 3) 1 Γ i j f X Y =
      a * (z ^ 3 * contraction (Γ i j) f X Y) := by
  rw [coefficient _ _ _ hs]
  ring

/-- Unit frames exhibit an actual obstruction to dropping the *mean*
along with the fluctuation. Valid on their full-rank event. -/
theorem unit_contact {a z : ℂ} (hz : z ^ 2 = a) (ha : a ≠ 0)
    {Γ : Spin → Spin → ℂ} (hs : ∀ i j, Γ j i = -Γ i j)
    {i j : Spin} (hg : Γ i j ≠ 0) {f : S → ℂ} (hf : ∑ x, f x ≠ 0)
    {X : Row S} (hu : ∀ x, metric (X x) (X x) = 1) :
    ordered a (z ^ 3) (z ^ 3) Γ i j f X X ≠ 0 := by
  rw [equations hz hs]
  unfold contraction
  simp_rw [hu, mul_one, ← Finset.sum_mul]
  exact mul_ne_zero (pow_ne_zero _ ha) (mul_ne_zero hf hg)

/-- Twice the weight budget in FE (18), odd current channel.
b is the number of bilinear labels in the local subset. All further
labels cost at most dimension four. -/
theorem odd_subset {w n b : ℕ} (hfirst : 7 ≤ w) (hcap : w + 2 * n + 2 * b ≤ 9)
    (hb : 0 < b) : b = 1 ∧ w = 7 ∧ n = 0 := by
  omega

end Ordered
end XuGap.Sprint30

#print axioms XuGap.Sprint30.Ordered.gamma_skew
#print axioms XuGap.Sprint30.Ordered.metric_symm
#print axioms XuGap.Sprint30.Ordered.coefficient
#print axioms XuGap.Sprint30.Ordered.equations
#print axioms XuGap.Sprint30.Ordered.raw
#print axioms XuGap.Sprint30.Ordered.unit_contact
#print axioms XuGap.Sprint30.Ordered.odd_subset

import Std

/-! Finite Hilbert–Schmidt contraction and total variation at two cuts.
Flattening a rectangle of bins into a list permits arbitrary finite partitions. -/
namespace D10.TwoCuts
open Std Lean.Grind

variable {R ι : Type} [CommRing R]

def total {V : Type} [Zero V] [Add V] (f : ι → V) : List ι → V
  | [] => 0
  | i :: tail => f i + total f tail

/-- The contraction uses the product of entries, as in `trace (A B)` with
`a_(s,t) = A_(s,t)` and `b_(s,t) = B_(t,s)`. -/
def energy (u : R × R) := u.1^2 + u.2^2
def reProd (u v : R × R) := u.1*v.1 - u.2*v.2
def imProd (u v : R × R) := u.1*v.2 + u.2*v.1

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem bin_cross (u v w z : R × R) :
    0 ≤ energy u * energy z + energy w * energy v -
      2 * reProd u v * reProd w z - 2 * imProd u v * imProd w z := by
  have hr := OrderedRing.sq_nonneg (a := u.1*z.1+u.2*z.2 - w.1*v.1-w.2*v.2)
  have hi := OrderedRing.sq_nonneg (a := u.2*z.1-u.1*z.2 - w.2*v.1+w.1*v.2)
  unfold energy reProd imProd
  grind only

private theorem row_cross (u v : R × R) (a b : ι → R × R) (xs : List ι) :
    0 ≤ energy u * total (fun i => energy (b i)) xs +
      energy v * total (fun i => energy (a i)) xs -
      2 * reProd u v * total (fun i => reProd (a i) (b i)) xs -
      2 * imProd u v * total (fun i => imProd (a i) (b i)) xs := by
  induction xs with
  | nil => simp only [total]; grind only
  | cons i xs ih =>
    have h := bin_cross u v (a i) (b i)
    simp only [total]
    grind only

/-- Complex Cauchy–Schwarz for a finite trace contraction. The real/imaginary
coordinate representation works over any linearly ordered commutative ring. -/
theorem complex_trace_cs (a b : ι → R × R) (xs : List ι) :
    (total (fun i => reProd (a i) (b i)) xs)^2 +
      (total (fun i => imProd (a i) (b i)) xs)^2 ≤
      total (fun i => energy (a i)) xs * total (fun i => energy (b i)) xs := by
  induction xs with
  | nil => simp only [total]; grind only
  | cons i xs ih =>
    have h := row_cross (a i) (b i) a b xs
    have diag : reProd (a i) (b i) ^ 2 + imProd (a i) (b i) ^ 2 =
        energy (a i) * energy (b i) := by unfold reProd imProd energy; grind only
    simp only [total]
    grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem total_zero (xs : List ι) : total (fun _ : ι => (0 : R)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total, ih]; grind only

/-- The outer Cauchy–Schwarz inequality on the rectangular bin indices. -/
theorem finite_cs (a b : ι → R) (xs : List ι) :
    (total (fun i => a i*b i) xs)^2 ≤
      total (fun i => (a i)^2) xs * total (fun i => (b i)^2) xs := by
  have h := complex_trace_cs (fun i => (a i, 0)) (fun i => (b i, 0)) xs
  simpa [energy, reProd, imProd, total_zero, Semiring.mul_zero, Semiring.zero_mul,
    Semiring.add_zero, AddCommMonoid.zero_add, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.pow_two] using h

omit [LawfulOrderLT R] in
private theorem total_mono (f g : ι → R) (xs : List ι)
    (h : ∀ i ∈ xs, f i ≤ g i) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact le_refl _
  | cons i xs ih =>
    exact OrderedAdd.add_le_add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- Given the Hilbert–Schmidt square budgets and each bin's trace bound,
the sum of moduli on the partition has squared price A₂ B₂. -/
theorem two_cut_variation (a b variation : ι → R) (xs : List ι) (A₂ B₂ : R)
    (hpos : ∀ i ∈ xs, 0 ≤ variation i)
    (hbin : ∀ i ∈ xs, variation i ≤ a i * b i)
    (hsA : total (fun i => (a i)^2) xs = A₂)
    (hsB : total (fun i => (b i)^2) xs = B₂) :
    (total variation xs)^2 ≤ A₂*B₂ := by
  have h0 := total_mono (fun _ => 0) variation xs hpos
  rw [total_zero] at h0
  have hv := total_mono variation (fun i => a i * b i) xs hbin
  have hc := finite_cs a b xs
  rw [hsA, hsB] at hc
  have h := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hv)
    (show 0 ≤ total (fun i => a i*b i) xs + total variation xs by grind)
  grind only

/-- Multiplying each bin price by any modulus weight in [0,1] introduces
no bin-count factor. The coefficient arrays may already include bulk marks. -/
theorem weighted_two_cuts (a b w : ι → R) (xs : List ι)
    (ha : ∀ i ∈ xs, 0 ≤ a i) (hb : ∀ i ∈ xs, 0 ≤ b i)
    (hw : ∀ i ∈ xs, 0 ≤ w i ∧ w i ≤ 1) :
    (total (fun i => w i * (a i * b i)) xs)^2 ≤
      total (fun i => (a i)^2) xs * total (fun i => (b i)^2) xs := by
  apply two_cut_variation a b _ xs _ _ _ _ rfl rfl
  · intro i hi
    exact OrderedRing.mul_nonneg (hw i hi).1 (OrderedRing.mul_nonneg (ha i hi) (hb i hi))
  · intro i hi
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hw i hi).2 (OrderedRing.mul_nonneg (ha i hi) (hb i hi))
    grind only

/-- Combine the inner complex trace estimate with the outer partition
estimate. `entries` enumerates the matrix indices in each rectangular bin.
`p,q` give the nonnegative square roots of the entry-square totals and `v`
is the modulus of the trace in that bin. Thus no separate per-bin trace
inequality is an assumption. Orthogonal projection theory supplies these
coordinates when applying this finite calculation to Hilbert–Schmidt blocks. -/
theorem trace_partition_variation {κ : Type} (bins : List ι) (entries : ι → List κ)
    (a b : ι → κ → R × R) (p q v : ι → R)
    (hp : ∀ i ∈ bins, 0 ≤ p i ∧ (p i)^2 = total (fun k => energy (a i k)) (entries i))
    (hq : ∀ i ∈ bins, 0 ≤ q i ∧ (q i)^2 = total (fun k => energy (b i k)) (entries i))
    (hv : ∀ i ∈ bins, 0 ≤ v i ∧ (v i)^2 =
      (total (fun k => reProd (a i k) (b i k)) (entries i))^2 +
      (total (fun k => imProd (a i k) (b i k)) (entries i))^2) :
    (total v bins)^2 ≤ total (fun i => (p i)^2) bins * total (fun i => (q i)^2) bins := by
  apply two_cut_variation p q v bins _ _ (fun i hi => (hv i hi).1) _ rfl rfl
  intro i hi
  have cs := complex_trace_cs (a i) (b i) (entries i)
  rw [← (hv i hi).2, ← (hp i hi).2, ← (hq i hi).2] at cs
  have hprod := OrderedRing.mul_nonneg (hp i hi).1 (hq i hi).1
  by_cases h : v i ≤ p i*q i
  · exact h
  · have h1 : 0 < v i - p i*q i := by grind
    have h2 : 0 < v i + p i*q i := by grind
    have h3 := OrderedRing.mul_pos h1 h2
    grind only

omit [LawfulOrderLT R] in
/-- A finite sum of complex tests is bounded by its variation whenever the
modulus is subadditive. No multiplicativity assumption on this modulus. -/
theorem test_modulus_le_variation {V : Type} [Add V] [Zero V]
    (modulus : V → R) (zeroMod : modulus 0 = 0)
    (triangle : ∀ x y, modulus (x+y) ≤ modulus x + modulus y)
    (test : ι → V) (variation : ι → R) (bins : List ι)
    (h : ∀ i ∈ bins, modulus (test i) ≤ variation i) :
    modulus (total test bins) ≤ total variation bins := by
  induction bins with
  | nil => rw [total, total, zeroMod]; exact le_refl _
  | cons i bins ih =>
    apply Std.le_trans (triangle _ _)
    exact OrderedAdd.add_le_add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

#print axioms complex_trace_cs
#print axioms finite_cs
#print axioms two_cut_variation
#print axioms weighted_two_cuts
#print axioms trace_partition_variation
#print axioms test_modulus_le_variation
end D10.TwoCuts

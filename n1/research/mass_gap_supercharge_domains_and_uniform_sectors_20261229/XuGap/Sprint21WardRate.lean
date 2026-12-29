import XuGap.Sprint21CriticalRadius
import XuGap.SpectralBands

/-!
# One transfer order and one starting test for the spectral hook

Quantification over l in the original SmearedFamily allows testing
l = base k + (a-2)n separately at each n. The high sum is still taken
with one order N > 2m, before estimating the derivative at the point.
-/

noncomputable section
namespace XuGap.Sprint21

theorem schedule {a : ℕ} (ha : 2 ≤ a) {e : ℝ} (he : 0 < e) (k n : ℕ) :
    radius e (base k + (a-2)*n) n = size a k n / e ∧
    size a k n / e * (band e n - band e (n+1)) = separation a k n / 4 := by
  have r : radius e (base k + (a-2)*n) n = size a k n / e := by
    unfold radius size
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel ha]
  refine ⟨r, ?_⟩
  rw [← r, radius_gap he, Nat.add_assoc, ← Nat.succ_mul, show (a-2).succ = a-1 by omega, separation]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Only the bounded top-band point reading A is needed. -/
def block (J : JointSpectrum H) (A : ι → H →L[ℂ] H) (i : ι) (x : ℝ) : H →L[ℂ] H :=
  J.cut x * A i * J.cut x

omit [Fintype ι] [Nonempty ι] in
theorem nested_block (J : JointSpectrum H) (A : ι → H →L[ℂ] H)
    (i : ι) {x y : ℝ} (hxy : x ≤ y) :
    block J A i x = (J.cut x).comp ((block J A i y).comp (J.cut x)) := by
  have rev : J.cut y * J.cut x = J.cut x := by
    unfold JointSpectrum.cut
    rw [← J.mul (energySymbol_bounded y) (energySymbol_bounded x),
      show (fun p => energySymbol y p * energySymbol x p) =
        (fun p => energySymbol x p * energySymbol y p) from funext fun _ => mul_comm _ _,
      J.mul (energySymbol_bounded x) (energySymbol_bounded y)]
    exact J.nested hxy
  change J.cut x * A i * J.cut x = J.cut x * (J.cut y * A i * J.cut y * J.cut x)
  rw [mul_assoc (J.cut y * A i), rev, ← mul_assoc, ← mul_assoc, J.nested hxy]

/-- An order-specific test on the original smeared intermediate states.
Only the indicated pairs (l,n) will be queried in the proof. -/
def Tests [CompleteSpace H] (D : ι → ℝ → H →L[ℂ] H) (G : κ → ℝ → H →L[ℂ] H)
    (e : ℝ) (C : ℕ → ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∀ l : ℕ, 2 ≤ l → ∀ n : ℕ, ∀ i,
    SmearedWard C m (radius e l n) (magnitude D (band e n)) (K*e^5)
      (band e n - band e (n+1)) (G i (band e (n+1)))

/-- No large-order weakening of the high term. This invokes the pinned
point-limit theorem directly with the requested N. -/
theorem quadratic_of_tests [CompleteSpace H]
    {D : ι → ℝ → H →L[ℂ] H} {G : κ → ℝ → H →L[ℂ] H}
    {e K : ℝ} {C : ℕ → ℝ} {a m N : ℕ} (k : ℕ)
    (he : 0 < e) (hk : 0 ≤ K) (hc : 0 ≤ C N) (ha : 2 ≤ a) (hm : 2*m < N)
    (hw : Tests D G e C m K) :
    Quadratic (magnitude D) (magnitude G) e (2*C 0) (4*C N*K^2*4^N) a k N := by
  intro n
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
  intro i _
  have h := hw (base k + (a-2)*n) (by unfold base; omega) n i
  obtain ⟨r, gap⟩ := schedule ha he k n
  rw [r] at h
  obtain ⟨p,F,A,low,high,h0,ht,hb,hward⟩ := h
  have hr : 0 < size a k n / e := by unfold size; positivity
  have hh : 0 < band e n - band e (n+1) := by rw [band_gap]; positivity
  rw [← h0]
  refine (point_commutator p low high hr hh (by positivity) hc hm ht hb hward).2.2.trans_eq ?_
  rw [gap, div_pow (separation a k n)]
  have hv : 0 < separation a k n := by unfold separation; positivity
  field_simp
  ring

/-- Constants are shared across the good fibers. S bounds the dyadic
split. The original C(k) records test derivatives and K bounds the high
intermediate blocks with growth order m. -/
structure Costs where
  S : ℝ
  C : ℕ → ℝ
  m : ℕ
  K : ℝ
  split_nonneg : 0 ≤ S
  test_nonneg : ∀ j, 0 ≤ C j
  high_nonneg : 0 ≤ K

def Costs.Large (c : Costs) (a N k : ℕ) : Prop :=
  ((2:ℝ)^a)^12 * c.S * (1 + 2*(2*c.C 0 + 4*c.C N*c.K^2*4^N)) ≤ 2^k

theorem Costs.choose_base (c : Costs) (a N : ℕ) : ∃ k, c.Large a N k := by
  unfold Large
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt
    (((2:ℝ)^a)^12 * c.S * (1 + 2*(2*c.C 0 + 4*c.C N*c.K^2*4^N)))
    (by norm_num : (1:ℝ) < 2)
  exact ⟨k,h.le⟩

/-- A one-energy bound. No limit or individual sector threshold enters. -/
def Initial (D : ι → ℝ → H →L[ℂ] H) (e : ℝ) (k : ℕ) : Prop :=
  magnitude D e ≤ e^5 / (((2:ℝ)^k)^5 * ((2:ℝ)^(base k))^12)

theorem hook_rate [CompleteSpace H] (J : JointSpectrum H)
    (A : ι → H →L[ℂ] H) (G : κ → ℝ → H →L[ℂ] H)
    {e : ℝ} {c : Costs} {a N k : ℕ}
    (he : 0 < e) (ha : 2 ≤ a) (hN : 25 ≤ N) (hm : 2*c.m < N)
    (hr : 24*a ≤ (a-1)*N) (large : c.Large a N k)
    (split : Split (magnitude (block J A)) (magnitude G) e c.S)
    (tests : Tests (block J A) G e c.C c.m c.K)
    (start : Initial (block J A) e k) :
    (∀ n, magnitude (block J A) (band e n) ≤ e^5 / (((2:ℝ)^k)^5 * size a k n ^ 12)) ∧
    (∀ i, block J A i (e/2) = 0) := by
  have quad := quadratic_of_tests k he c.high_nonneg (c.test_nonneg N) ha hm tests
  have hc := c.test_nonneg 0
  have ht := c.test_nonneg N
  have rate := critical_rate he (by positivity) (by positivity) c.split_nonneg
    (magnitude_nonneg _) (magnitude_nonneg _) hN hr large split quad
    (by simpa only [size, Nat.mul_zero, Nat.add_zero] using start)
  refine ⟨rate, magnitude_zero _ _ (limit_zero ha (magnitude_nonneg _ _) ?_ rate)⟩
  intro n
  exact magnitude_mono _ J.cut (fun x _ => (J.cut_band x).contraction)
    (fun i _ _ _ h => nested_block J A i h) (by positivity) (band_range he n).1

end XuGap.Sprint21

#print axioms XuGap.Sprint21.schedule
#print axioms XuGap.Sprint21.nested_block
#print axioms XuGap.Sprint21.quadratic_of_tests
#print axioms XuGap.Sprint21.Costs.choose_base
#print axioms XuGap.Sprint21.hook_rate

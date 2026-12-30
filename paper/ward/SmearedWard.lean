import Paper.Step03
import Paper.Step24

/-!
The two-current Ward identity on the finite lattice of Paper.Target.
The link and gluino variations are independent. The Wilson weight is held fixed.
A finite identity for arbitrary coefficients gives no smallness of the remainder.
-/
namespace Paper.SmearedWard
open Matrix Complex MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+}

/-- The two Euclidean current structures in the order of QuantumTheory.supercurrent.
The coefficients include the prefactor: the bare pair is (β/4, 0). -/
def mixed (z y : ℂ) (x : Lattice N) (μ α : Fin 4) (U : GaugeField (N*2)) : Grassmann N :=
  z • current x μ α U + y • (∑ ρ, ∑ σ, ∑ s,
    (gamma μ * gamma ρ * gamma σ) α s • latticeField x U (.strength ρ σ s))

/-- 'a' multiplies the link variation, 'b' multiplies the gluino shift at β.
The input 0 turns off the shift only. In both terms the weight is w. -/
def remainder (β : ℝ) (w : Weight N) (a b z y : ℂ) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) : Grassmann N :=
  ((a-b) • response (opposite N) w 0 x α U + b • response (opposite N) w β x α U) -
    ∑ μ, (mixed z y x μ α U - mixed z y (x - unitStep μ) μ α U)

theorem bare (β : ℝ) (w : Weight N) (x : Lattice N) (α : Fin 4) :
    remainder β w 1 1 (β/4) 0 x α = breaking β w x α := by
  funext U
  simp only [remainder, mixed, breaking, sub_self, zero_smul, one_smul, zero_add, add_zero,
    Finset.smul_sum, Finset.sum_const_zero, smul_sub]

lemma mixed_smooth (z y : ℂ) (x : Lattice N) (μ α : Fin 4) :
    Smooth (mixed z y x μ α) := by
  refine ((smooth_const z).smul (current_smooth x μ α)).add ((smooth_const y).smul ?_)
  exact Smooth.sum _ fun ρ => Smooth.sum _ fun σ => Smooth.sum _ fun s =>
    (field_smooth x (.strength ρ σ s)).map ((gamma μ * gamma ρ * gamma σ) α s • LinearMap.id)

/-- The normalization is legitimate even though individual fermion matrices can be singular. -/
theorem denominator (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0 := by
  have p := ((step03 (N:=N)).2.2.1 β c hc).2.1
  intro e
  rw [e, zero_div] at p
  exact (lt_irrefl _ p)

/-- The contact terms of a general observable. No interchange of odd factors. -/
def contact (β : ℝ) (c : SU2 → ℝ) (a b : ℂ) (x : Lattice N) (α : Fin 4)
    (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  (a-b) * expectation β c (variation 0 x α O) + b * expectation β c (variation β x α O)

/-- Exact Ward identity at a site, with the actual Grassmann insertion under the integral. -/
theorem localWard (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (a b z y : ℂ)
    (x : Lattice N) (α : Fin 4) {O : GaugeField (N*2) → Grassmann N} (hO : Smooth O) :
    expectation β c (fun U => O U * remainder β (wilsonFamily N β hc) a b z y x α U) =
      contact β c a b x α O -
      ∑ μ, (expectation β c (fun U => O U * mixed z y x μ α U) -
             expectation β c (fun U => O U * mixed z y (x - unitStep μ) μ α U)) := by
  let w := wilsonFamily N β hc
  let R := fun (t : ℝ) => integrand (opposite N) w fun U => O U * response (opposite N) w t x α U
  let J := fun (p : Lattice N) μ => integrand (opposite N) w fun U => O U * mixed z y p μ α U
  have vi := fun t : ℝ => variation_identity (opposite N) w (wilson_smooth β hc) hO
    (fun s a x α β => shift_smooth s a x α β) t x α
  have ir : ∀ t, Integrable (R t) (gaugeMeasure (N*2)) := fun t => (vi t).2.1
  have ij : ∀ p μ, Integrable (J p μ) (gaugeMeasure (N*2)) := fun p μ =>
    integrand_integrable _ _ (hO.mul (mixed_smooth z y p μ α)).tame
  have idiv : ∀ μ, Integrable (fun U => J x μ U - J (x - unitStep μ) μ U) (gaugeMeasure (N*2)) :=
    fun μ => (ij x μ).sub (ij _ μ)
  have e : ∀ U, integrand (opposite N) w (fun V => O V * remainder β w a b z y x α V) U =
      ((a-b)*R 0 U + b*R β U) - ∑ μ, (J x μ U - J (x - unitStep μ) μ U) := by
    intro U
    simp only [R, J, integrand, remainder, mul_sub, mul_add, map_sub, map_add, mul_smul_comm,
      map_smul, smul_eq_mul, Finset.mul_sum, map_sum]
    ring
  have i : ∀ F : GaugeField (N*2) → Grassmann N,
      latticeIntegral β c F = ∫ U, integrand (opposite N) w F U ∂gaugeMeasure (N*2) := fun _ => rfl
  unfold contact expectation
  simp only [i, show wilsonFamily N β hc = w from rfl, e]
  rw [(vi 0).2.2, (vi β).2.2]
  have leftInt : Integrable (fun U => (a-b)*R 0 U + b*R β U) (gaugeMeasure (N*2)) :=
    ((ir 0).const_mul (a-b)).add ((ir β).const_mul b)
  rw [integral_sub leftInt
        (integrable_finsetSum _ fun μ _ => idiv μ),
      integral_add ((ir 0).const_mul (a-b)) ((ir β).const_mul b),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun μ _ => idiv μ]
  simp only [integral_sub (ij x _) (ij _ _), sub_div, add_div, Finset.sum_div,
    R, J, mul_div_assoc]

/-- Summation by parts on the torus. The change of variables moves the test,
never the external insertions. -/
theorem shift (f : Lattice N → ℂ) (J : Lattice N → Fin 4 → ℂ) :
    -(∑ x, f x * ∑ μ, (J x μ - J (x - unitStep μ) μ)) =
    ∑ μ, ∑ x, (f (x + unitStep μ) - f x) * J x μ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have e := Equiv.sum_comp (Equiv.subRight (unitStep (N:=N) μ))
    (fun p => f (p + unitStep μ) * J p μ)
  simp only [Equiv.subRight_apply, sub_add_cancel] at e
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, neg_sub, e]

/-- The exact tested identity, including coincident insertions. -/
theorem tested (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (a b z y : ℂ)
    (α : Fin 4) {O : GaugeField (N*2) → Grassmann N} (hO : Smooth O) (f : Lattice N → ℂ) :
    ∑ x, f x * expectation β c (fun U => O U * remainder β (wilsonFamily N β hc) a b z y x α U) =
      (∑ x, f x * contact β c a b x α O) +
      ∑ μ, ∑ x, (f (x + unitStep μ) - f x) *
        expectation β c (fun U => O U * mixed z y x μ α U) := by
  rw [← shift f (fun x μ => expectation β c fun U => O U * mixed z y x μ α U)]
  rw [← sub_eq_add_neg]
  simp only [localWard β hc a b z y _ α hO, mul_sub, Finset.sum_sub_distrib]

/-- One external field in the basis of latticeCorrelation. No invertibility or
parity assumption on Z is needed for the support calculation. -/
def atSite (Z : Matrix Field Field ℂ) (p : Lattice N × Field)
    (U : GaugeField (N*2)) : Grassmann N :=
  ∑ m, Z p.2 m • latticeField p.1 U m

/-- The product order is the list order, including repeated insertions. -/
def word (Z : Matrix Field Field ℂ) (ps : List (Lattice N × Field))
    (U : GaugeField (N*2)) : Grassmann N :=
  (ps.map fun p => atSite Z p U).prod

theorem word_eq {k : ℕ} (Z : Matrix Field Field ℂ) (x : Fin k → Lattice N)
    (l : Fin k → Field) (U : GaugeField (N*2)) :
    word Z (List.ofFn fun j => (x j, l j)) U =
    (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod := by
  rw [word, List.map_ofFn]
  rfl

/-- Including the external quadrature and the ordered product in the target. -/
theorem correlation {k : ℕ} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (l : Fin k → Field) (f : (Fin k → Space) → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
        expectation β c (word Z (List.ofFn fun j => (x j, l j))) := by
  unfold latticeCorrelation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [funext (word_eq Z x l)]

private lemma smooth_site (Z : Matrix Field Field ℂ) (p : Lattice N × Field) :
    Smooth (atSite Z p) :=
  Smooth.sum _ fun m => (field_smooth p.1 m).map (Z p.2 m • LinearMap.id)

lemma smooth_word (Z : Matrix Field Field ℂ) (ps : List (Lattice N × Field)) :
    Smooth (word Z ps) := by
  induction ps with
  | nil => exact smooth_const _
  | cons p ps ih => exact (smooth_site Z p).mul ih

set_option maxHeartbeats 650000 in
private lemma site_far (Z : Matrix Field Field ℂ) (p : Lattice N × Field)
    (t : ℝ) (x : Lattice N) (α : Fin 4) (hx : x ≠ p.1) (U : GaugeField (N*2)) :
    variation t x α (atSite Z p) U = 0 := by
  have dl : ∀ e a, linkSlope e a (atSite Z p) U =
      ∑ m, Z p.2 m • linkSlope e a (fun V => latticeField p.1 V m) U := by
    intro e a
    exact (smooth_site Z p).slope_eq (Slope.sum _ fun m =>
      ((field_smooth p.1 m).slope e a U).map (Z p.2 m • LinearMap.id))
  calc
    _ = ∑ m, Z p.2 m • variation t x α (fun V => latticeField p.1 V m) U := by
      unfold variation
      simp only [dl]
      simp only [atSite, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
        Finset.smul_sum, smul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact roll3 _
      · conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => smul_comm _ _ _
    _ = 0 := Finset.sum_eq_zero fun m _ => by rw [variation_far hx, smul_zero]
where
  roll3 {Y A B C : Type} [AddCommMonoid Y] [Fintype A] [Fintype B] [Fintype C]
      (f : A → B → C → Y) : ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- No contact off the support, for any number of even and odd fields. -/
theorem word_far (Z : Matrix Field Field ℂ) (ps : List (Lattice N × Field))
    (t : ℝ) (x : Lattice N) (α : Fin 4) (hx : ∀ p ∈ ps, x ≠ p.1) (U : GaugeField (N*2)) :
    variation t x α (word Z ps) U = 0 := by
  induction ps with
  | nil =>
    change variation t x α (fun _ => 1) U = 0
    simp only [variation, linkSlope_const, zero_mul, deriv_one, smul_zero, Finset.sum_const_zero,
      add_zero]
  | cons p ps ih =>
    change variation t x α (fun V => atSite Z p V * word Z ps V) U = 0
    rw [variation_mul (smooth_site Z p) (smooth_word Z ps),
      ih (fun q h => hx q (List.mem_cons_of_mem _ h)), site_far Z p t x α (hx p (by simp)),
      zero_mul, mul_zero, add_zero]

/-- Away from the insertions, the tested remainder is exactly the forward
difference of the test paired with the corrected current. -/
theorem separated (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (a b z y : ℂ)
    (α : Fin 4) (Z : Matrix Field Field ℂ) (ps : List (Lattice N × Field))
    (f : Lattice N → ℂ) (hf : ∀ p ∈ ps, f p.1 = 0) :
    ∑ x, f x * expectation β c (fun U =>
      word Z ps U * remainder β (wilsonFamily N β hc) a b z y x α U) =
    ∑ μ, ∑ x, (f (x + unitStep μ) - f x) *
      expectation β c (fun U => word Z ps U * mixed z y x μ α U) := by
  rw [tested β hc a b z y α (smooth_word Z ps)]
  suffices ∑ x, f x * contact β c a b x α (word Z ps) = 0 by rw [this, zero_add]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : f x = 0
  · rw [h, zero_mul]
  have hx : ∀ p ∈ ps, x ≠ p.1 := fun p hp e => h (e.symm ▸ hf p hp)
  have v : ∀ t, variation t x α (word Z ps) = fun _ => 0 :=
    fun t => funext (word_far Z ps t x α hx)
  simp [contact, v, expectation, latticeIntegral]

end
end Paper.SmearedWard

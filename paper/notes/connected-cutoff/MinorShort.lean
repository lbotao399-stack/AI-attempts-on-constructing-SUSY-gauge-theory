import Mathlib.Algebra.QuadraticDiscriminant
import MassPacket
import MinorPrefix
import MarkedPolynomial
import MinorRatio

/-! # Short mass prefixes for the physical fields

The Gram estimate is applied before integration.  We keep track of the
number of gluino generators in each mixed row and retain the scalar
subtraction.  Odd gluino words vanish in the original Berezin orientation.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Polynomial MeasureTheory ConnectedCutoff
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section

variable {N : ℕ+} {k : ℕ}
section Fiber
variable (cut : Lattice N) (U : GaugeField N) (h : Regular U)
include h

theorem quant_mass_geometric (s : Finset (Component N)) {r : ℕ}
    (hr : Fintype.card (Component N) - s.card ≤ 2*r) :
    (quant (star (overlap cut U) * overlap cut U) s s).re ≤
      (massPrefix (massPoly cut U) r * massPrefix (massPoly cut U) (r+1))^2 := by
  let X := star (overlap cut U) * overlap cut U
  have h0 : 0 ≤ X := star_mul_self_nonneg _
  have h1 : X ≤ 1 := overlap_gram_le cut U h
  obtain ⟨V,d,hX⟩ := spectral_exists X (IsSelfAdjoint.of_nonneg h0)
  have hd0 : 0 ≤ d := (spectral_le V 0 d).mp (by rw [spectral_zero, ← hX]; exact h0)
  have hd1 : d ≤ 1 := (spectral_le V d 1).mp (by rw [spectral_one, ← hX]; exact h1)
  have hp := mass_frame_polynomial cut U h V d hd0 hd1 hX
  have hu : (∑ t : Finset (Component N), Complex.normSq (quant V.val s t)) = 1 := by
    simpa only [spectral_one,quant_one,Matrix.one_apply_eq,Complex.one_re,
      Pi.one_apply,Finset.prod_const_one,mul_one] using (quant_spectral_diag_re V 1 s).symm
  change (quant X s s).re ≤ _
  rw [hX,quant_spectral_diag_re]
  calc
    _ ≤ ∑ t : Finset (Component N), Complex.normSq (quant V.val s t) *
        (massPrefix (massPoly cut U) r * massPrefix (massPoly cut U) (r+1))^2 := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases he : s.card = t.card
      · exact mul_le_mul_of_nonneg_left
          (subset_gram_geometric d hd0 hd1 (mass_polynomial cut U).choose_spec.1 hp t (he ▸ hr))
          (Complex.normSq_nonneg _)
      · simp [quant_grade V.val s t he]
    _ = _ := by rw [← Finset.sum_mul,hu,one_mul]

theorem quant_mass_short (s : Finset (Component N)) {r : ℕ}
    (hr : Fintype.card (Component N) - s.card + 2 ≤ 2*r) :
    (quant (star (overlap cut U) * overlap cut U) s s).re ≤
      (massPrefix (massPoly cut U) r)^4 := by
  have he := quant_mass_geometric cut U h s (r:=r-1) (by omega)
  rw [show r - 1 + 1 = r by omega] at he
  refine he.trans ?_
  have hp := massPoly_nonneg cut U h
  rw [show 4 = 2 * 2 from rfl,pow_mul]
  refine pow_le_pow_left₀ (mul_nonneg (massPrefix_nonneg hp _) (massPrefix_nonneg hp _)) ?_ _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (massPrefix_mono hp (Nat.sub_le _ _)) (massPrefix_nonneg hp _)

theorem amplitude_odd_word (w : List (Component N)) (hw : Odd w.length) :
    amplitude cut U (word w) = 0 := by
  have hg (p : Component N) : subst (-1 : FieldOp N) (gen p) = - gen p := by
    rw [subst_gen]
    simp [Matrix.one_apply]
  have hs (v : List (Component N)) : subst (-1 : FieldOp N) (word v) =
      (-1:ℂ)^v.length • word v := by
    induction v with
    | nil => simp [word]
    | cons p v ih =>
      rw [show word (p::v)=gen p * word v by simp [word],map_mul,hg,ih,
        List.length_cons,pow_succ,mul_neg_one,neg_smul,neg_mul,mul_smul_comm]
  have he := marked_berezin_parity (onSpin chargeConj * overlap cut U) (word w)
  rw [hs,hw.neg_one_pow,neg_one_smul,mul_neg,map_neg] at he
  apply (mul_eq_zero.mp (show amplitude cut U (word w) * massIntegral N = 0 from ?_)).resolve_right mass_ne
  rw [physical_reading cut U h]
  linear_combination (-1/2:ℂ)*he

theorem amplitude_mass_geometric (w : List (Component N)) {r : ℕ}
    (hr : w.length / 2 ≤ r) :
    ‖amplitude cut U (word w)‖ ≤
      Real.sqrt (massPrefix (massPoly cut U) r * massPrefix (massPoly cut U) (r+1)) := by
  rcases Nat.even_or_odd w.length with he | ho
  · rcases amplitude_minor cut U h w with hz | ⟨s,hs,hsq⟩
    · rw [hz]; exact Real.sqrt_nonneg _
    have hp := massPoly_nonneg cut U h
    apply Real.le_sqrt_of_sq_le
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
      (mul_nonneg (massPrefix_nonneg hp _) (massPrefix_nonneg hp _))
    rw [← pow_mul]
    rw [Nat.even_iff] at he
    exact hsq.trans (quant_mass_geometric cut U h s (by omega))
  · rw [amplitude_odd_word cut U h w ho,norm_zero]
    exact Real.sqrt_nonneg _

theorem amplitude_mass_short (w : List (Component N)) {r : ℕ}
    (hr : w.length / 2 + 1 ≤ r) :
    ‖amplitude cut U (word w)‖ ≤ massPrefix (massPoly cut U) r := by
  have hp := massPoly_nonneg cut U h
  refine (amplitude_mass_geometric cut U h w le_rfl).trans ?_
  rw [Real.sqrt_le_iff,sq]
  exact ⟨massPrefix_nonneg hp _,mul_le_mul (massPrefix_mono hp (by omega))
    (massPrefix_mono hp hr) (massPrefix_nonneg hp _) (massPrefix_nonneg hp _)⟩
end Fiber

/-- Number of gluino generators in the highest homogeneous term. -/
def minorDegree : Field → ℕ
  | .bilinear _ => 2
  | .strength _ _ _ => 1

section Degree
variable {C : ℝ}

private theorem minor_field_degree (f : Grassmann N →ₗ[ℂ] ℂ)
    (U : GaugeField (N*2)) (x : Lattice N) (m : Field) (w : List (Component N))
    (hf : ∀ v : List (Component N), v.length ≤ w.length + minorDegree m → ‖f (word v)‖ ≤ C) :
    ‖f (latticeField x U m * word w)‖ ≤ minorFieldFactor 1 m * C := by
  cases m with
  | bilinear u =>
    let A := chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))
    have hp (p q : Component N) : ‖f (gluino p * gluino q * word w)‖ ≤ C := by
      rw [mul_assoc]
      exact hf (p :: q :: w) le_rfl
    have hs : (∑ α, ∑ β, ∑ _a : Fin 3, ‖A α β‖ * C) = 6 * C := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.sum_mul,← Finset.mul_sum]
      rw [show (∑ α, ∑ β, ‖A α β‖) = 2 from chiral_sum u]
      push_cast
      ring
    simp only [latticeField,sub_mul,Finset.sum_mul,smul_mul_assoc,one_mul,
      map_sub,map_sum,map_smul,map_nsmul]
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_nsmul ℂ]
    refine (add_le_add (b := 6 * C) ?_
      (nsmul_le_nsmul_right (hf w (Nat.le_add_right _ _)) 6)).trans ?_
    · rw [← hs]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hp _ _) (norm_nonneg _)
    · rw [minorFieldFactor,nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring)
  | strength ρ σ α =>
    simp only [latticeField,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a : Fin 3, C := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (fieldStrength_bound U x ρ σ a)).trans
          (hf ((x,α,a) :: w) (le_refl _))
      _ = _ := by
        simp [minorFieldFactor,nsmul_eq_mul]

theorem minor_column_degree (f : Grassmann N →ₗ[ℂ] ℂ) (U : GaugeField (N*2))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (d : Fin k → ℕ) (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    (hf : ∀ w : List (Component N), w.length ≤ ∑ i, d i → ‖f (word w)‖ ≤ C) :
    ‖f (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) * C := by
  induction k generalizing f C with
  | zero => simpa [column,word] using hf [] (Nat.zero_le _)
  | succ k ih =>
    let A := ∑ m, Z (l 0) m • latticeField (x 0) U m
    let B := ∑ m, ‖Z (l 0) m‖ * minorFieldFactor 1 m
    simp only [Fin.sum_univ_succ] at hf
    have hs (w : List (Component N)) (hw : w.length ≤ ∑ i : Fin k, d i.succ) :
        ‖(f ∘ₗ LinearMap.mulLeft ℂ A) (word w)‖ ≤ B * C := by
      change ‖f (A * word w)‖ ≤ _
      simp only [A,B,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      by_cases hZ : Z (l 0) m = 0
      · simp [hZ]
      rw [norm_smul,mul_assoc]
      have hm := hd 0 m hZ
      exact mul_le_mul_of_nonneg_left
        (minor_field_degree f U (x 0) m w (fun v hv => hf v (by omega))) (norm_nonneg _)
    have he := ih (C:=B*C) (f ∘ₗ LinearMap.mulLeft ℂ A)
      (fun i => x i.succ) (fun i => l i.succ) (fun i => d i.succ) (fun i => hd i.succ) hs
    rw [column,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact he.trans_eq (by unfold B; ring)

end Degree

variable (cut : Lattice N)
theorem column_mass_geometric (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (d : Fin k → ℕ) (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 ≤ r) :
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        Real.sqrt (massPrefix (massPoly cut (fermionLinks U)) r *
          massPrefix (massPoly cut (fermionLinks U)) (r+1)) := by
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut (fermionLinks U)) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  exact minor_column_degree f U x l Z d hd (fun w hw =>
    amplitude_mass_geometric cut _ h w (by omega))

theorem minorFactor_nonneg (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    0 ≤ ∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (minorFieldFactor_nonneg zero_le_one _)

theorem column_mass_short (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (d : Fin k → ℕ) (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 + 1 ≤ r) :
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        massPrefix (massPoly cut (fermionLinks U)) r := by
  have hp := massPoly_nonneg cut _ h
  refine (column_mass_geometric cut U h x l Z d hd le_rfl).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (minorFactor_nonneg l Z)
  rw [Real.sqrt_le_iff,sq]
  exact ⟨massPrefix_nonneg hp _,mul_le_mul (massPrefix_mono hp (by omega))
    (massPrefix_mono hp hr) (massPrefix_nonneg hp _) (massPrefix_nonneg hp _)⟩

theorem minorDegree_parity (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (i : Fin k) (m : Field) (hm : Z (l i) m ≠ 0) :
    minorDegree m ≤ minorDegree (l i) := by
  have he : (l i).fermionic ↔ m.fermionic := by_contra fun h => hm (hZ _ _ h)
  cases v : l i <;> cases m <;> simp [v,Field.fermionic,minorDegree] at he ⊢

theorem column_mass_geometric_mixed (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        Real.sqrt (massPrefix (massPoly cut (fermionLinks U)) k *
          massPrefix (massPoly cut (fermionLinks U)) (k+1)) :=
  column_mass_geometric cut U h x l Z (fun _ => 2)
    (fun _ m _ => by cases m <;> simp [minorDegree])
    (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; omega)

theorem column_mass_geometric_parity (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0) :
    let r := (∑ i, minorDegree (l i))/2
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        Real.sqrt (massPrefix (massPoly cut (fermionLinks U)) r *
          massPrefix (massPoly cut (fermionLinks U)) (r+1)) :=
  column_mass_geometric cut U h x l Z (fun i => minorDegree (l i))
    (minorDegree_parity l Z hZ) le_rfl

theorem column_mass_short_mixed (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        massPrefix (massPoly cut (fermionLinks U)) (k+1) :=
  column_mass_short cut U h x l Z (fun _ => 2)
    (fun _ m _ => by cases m <;> simp [minorDegree])
    (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; omega)

theorem column_mass_short_parity (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0) :
    ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        massPrefix (massPoly cut (fermionLinks U)) ((∑ i, minorDegree (l i))/2 + 1) :=
  column_mass_short cut U h x l Z (fun i => minorDegree (l i))
    (minorDegree_parity l Z hZ) le_rfl

/-- Cauchy–Schwarz for an integrand dominated by a geometric mean.
The two envelopes may vanish on different sectors. -/
theorem integral_geometric_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g u : α → ℝ} {D : ℝ} (hD : 0 ≤ D) (hf : Integrable f ν) (hg : Integrable g ν)
    (hu : Integrable u ν) (hf' : 0 ≤ᵐ[ν] f) (hg' : 0 ≤ᵐ[ν] g) (hu' : 0 ≤ᵐ[ν] u)
    (hp : ∀ᵐ x ∂ν, u x ≤ D * Real.sqrt (f x * g x)) :
    (∫ x, u x ∂ν) ≤ D * Real.sqrt ((∫ x, f x ∂ν) * (∫ x, g x ∂ν)) := by
  have he (t : ℝ) :
      0 ≤ (∫ x, f x ∂ν) * (t*t) + (-2 * (∫ x, u x ∂ν)) * t + D^2 * (∫ x, g x ∂ν) := by
    have hi : Integrable (fun x => f x * (t*t) + -2 * u x * t) ν :=
      (hf.mul_const _).add ((hu.const_mul _).mul_const _)
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,← integral_const_mul,
      ← integral_add (hf.mul_const _) ((hu.const_mul _).mul_const _),
      ← integral_add hi (hg.const_mul _)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf',hg',hu',hp] with x hx hy hz h
    change 0 ≤ f x at hx
    change 0 ≤ g x at hy
    change 0 ≤ u x at hz
    change 0 ≤ f x * (t*t) + -2 * u x * t + D^2 * g x
    rcases le_total 0 t with ht|ht
    · have hs := sq_nonneg (t * Real.sqrt (f x) - D * Real.sqrt (g x))
      rw [sub_sq,mul_pow,Real.sq_sqrt hx,mul_pow,Real.sq_sqrt hy] at hs
      rw [Real.sqrt_mul hx] at h
      nlinarith only [hs,mul_le_mul_of_nonneg_left h ht]
    · exact add_nonneg (add_nonneg (mul_nonneg hx (mul_self_nonneg t))
        (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hz) ht))
        (mul_nonneg (sq_nonneg _) hy)
  have hd := discrim_le_zero he
  rw [discrim] at hd
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hD (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (integral_nonneg_of_ae hf') (integral_nonneg_of_ae hg'))]
  nlinarith only [hd]

section Law
variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

/-- Integrate against the original gauge law before taking either
square root. No regularizing mass or spectral gap is needed. -/
theorem moment_mass_geometric (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (d : Fin k → ℕ)
    (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 ≤ r) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        Real.sqrt ((∑ j ∈ Finset.range (r+1), massCoeff cut μ j) *
                   (∑ j ∈ Finset.range (r+2), massCoeff cut μ j)) := by
  let F (s : ℕ) (U : GaugeField (N*2)) := massPrefix (massPoly cut (fermionLinks U)) s
  have hi (s : ℕ) : Integrable (F s) μ :=
    integrable_finsetSum _ fun j _ => massCoeff_integrable cut h j
  have he (s : ℕ) : (∑ j ∈ Finset.range (s+1), massCoeff cut μ j) = ∫ U, F s U ∂μ :=
    (integral_finsetSum _ (fun j _ => massCoeff_integrable cut h j)).symm
  have hp (s : ℕ) : 0 ≤ᵐ[μ] F s :=
    h.mono fun U hu => massPrefix_nonneg (massPoly_nonneg cut _ hu) _
  rw [he r,he (r+1)]
  exact integral_geometric_bound (minorFactor_nonneg l Z) (hi r) (hi (r+1))
    (amplitude_integrable cut h (column_tame x l Z)).norm (hp r) (hp (r+1))
    (ae_of_all _ fun _ => norm_nonneg _)
    (h.mono fun U hu => column_mass_geometric cut U hu x l Z d hd hr)

theorem baseMoment_mass_geometric (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (d : Fin k → ℕ)
    (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 ≤ r) :
    ‖baseMoment cut μ (column x l Z) / baseMoment cut μ (fun _ => 1)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        (Real.sqrt ((∑ j ∈ Finset.range (r+1), massCoeff cut μ j) *
                    (∑ j ∈ Finset.range (r+2), massCoeff cut μ j)) / massCoeff cut μ 0) := by
  have h0 := massCoeff_nonneg cut h 0
  rw [norm_div,base_vacuum cut h,Complex.norm_real,mass_partition_zero cut h,
    Real.norm_of_nonneg h0,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((norm_integral_le_integral_norm _).trans (moment_mass_geometric cut h x l Z d hd hr)) h0

theorem moment_mass_short (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (d : Fin k → ℕ)
    (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 + 1 ≤ r) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        ∑ j ∈ Finset.range (r+1), massCoeff cut μ j := by
  unfold massCoeff
  rw [← integral_finsetSum _ (fun j _ => massCoeff_integrable cut h j),← integral_const_mul]
  apply integral_mono_ae (amplitude_integrable cut h (column_tame x l Z)).norm
    ((integrable_finsetSum _ (fun j _ => massCoeff_integrable cut h j)).const_mul _)
  filter_upwards [h] with U hu
  exact column_mass_short cut U hu x l Z d hd hr

theorem baseMoment_mass_short (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (d : Fin k → ℕ)
    (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 + 1 ≤ r) :
    ‖baseMoment cut μ (column x l Z) / baseMoment cut μ (fun _ => 1)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        ((∑ j ∈ Finset.range (r+1), massCoeff cut μ j) / massCoeff cut μ 0) := by
  have h0 := massCoeff_nonneg cut h 0
  rw [norm_div,base_vacuum cut h,Complex.norm_real,mass_partition_zero cut h,
    Real.norm_of_nonneg h0,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((norm_integral_le_integral_norm _).trans (moment_mass_short cut h x l Z d hd hr)) h0

end Law

end
end Paper.Occupied

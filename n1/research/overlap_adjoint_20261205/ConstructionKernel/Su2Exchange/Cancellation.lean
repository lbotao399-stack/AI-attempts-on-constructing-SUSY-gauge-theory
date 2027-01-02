import Su2Exchange.Bilinear

/-! All partial replica exchanges are exact product measure symmetries. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

abbrev Pair (I Y : Type) := (I → Y) × (I → Y)

def select (z : Pair I Y) (a : Mask I) (i : I) :=
  if a i then z.2 i else z.1 i

def exchange (a : Mask I) : I ⊕ I → I ⊕ I
  | .inl i => if a i then .inr i else .inl i
  | .inr i => if a i then .inl i else .inr i

omit [DecidableEq I] [Fintype I] in
theorem exchange_exchange (a : Mask I) : Function.Involutive (exchange a) := by
  rintro (i|i) <;> cases h : a i <;> simp [exchange,h]

def changeSide (a : Mask I) : Equiv.Perm (I ⊕ I) :=
  ⟨exchange a,exchange a,exchange_exchange a,exchange_exchange a⟩

def orient (Y : Type) [MeasurableSpace Y] (a : Mask I) : Pair I Y ≃ᵐ Pair I Y :=
  let pack := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => Y)
  (pack.symm.trans (MeasurableEquiv.piCongrLeft (fun _ => Y) (changeSide a))).trans pack

def reference (I : Type) [Fintype I] (γ : Measure Y) : Measure (I → Y) :=
  Measure.pi fun _ => γ

def two (I : Type) [Fintype I] (γ : Measure Y) : Measure (Pair I Y) :=
  (reference I γ).prod (reference I γ)

omit [DecidableEq I] in
theorem orient_preserves (γ : Measure Y) [SigmaFinite γ] (a : Mask I) :
    MeasurePreserving (orient Y a) (two I γ) (two I γ) := by
  let ν := fun _ : I ⊕ I => γ
  exact ((measurePreserving_sumPiEquivProdPi_symm ν).trans
    (measurePreserving_piCongrLeft ν (changeSide a))).trans
      (measurePreserving_sumPiEquivProdPi ν)

theorem orient_value (z : Pair I Y) (a : Mask I) :
    orient Y a z = (select z a,select z (toggle univ a)) := by
  apply Prod.ext
  · funext i
    change ((MeasurableEquiv.piCongrLeft (fun _ : I ⊕ I => Y) (changeSide a))
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => Y)).symm z))
        (.inl i) = select z a i
    cases h : a i <;> simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,changeSide,
      exchange,h,select,MeasurableEquiv.sumPiEquivProdPi]
  · funext i
    change ((MeasurableEquiv.piCongrLeft (fun _ : I ⊕ I => Y) (changeSide a))
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => Y)).symm z))
        (.inr i) = select z (toggle univ a) i
    cases h : a i <;> simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,changeSide,
      exchange,h,select,toggle,MeasurableEquiv.sumPiEquivProdPi]

end XuGap.Su2Construction.Exchange
end

/-! The same orientation count multiplies the partition squared and the signed numerator. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

instance reference_sigmaFinite (γ : Measure Y) [SigmaFinite γ] : SigmaFinite (reference I γ) := by
  unfold reference
  infer_instance

def factors (b : E → (I → Y) → ℝ) (z : Pair I Y) (e : E) (a : Mask I) :=
  b e (select z a)

def full (b : E → (I → Y) → ℝ) (w : I → Y) := ∏ e, b e w

def observe (f : (I → Y) → ℂ) (z : Pair I Y) (a : Mask I) := f (select z a)

def donor (b : E → (I → Y) → ℝ) (z : Pair I Y) := full b z.1 * full b z.2

def numerator (b : E → (I → Y) → ℝ) (f g : (I → Y) → ℂ) (z : Pair I Y) :=
  (donor b z:ℂ) * (f z.1 - f z.2) * (g z.1 - g z.2)

theorem full_mass (b : E → (I → Y) → ℝ) (z : Pair I Y) (a : Mask I) :
    mass (factors b z) univ a = donor b (orient Y a z) := by
  simp [mass,donor,orient_value,full,doubled,factors,prod_mul_distrib]

theorem signed_identity (b : E → (I → Y) → ℝ) (f g : (I → Y) → ℂ) (z : Pair I Y) :
    paired (mass (factors b z) univ) (observe f z) (observe g z) univ =
      ∑ a, numerator b f g (orient Y a z) := by
  unfold paired
  apply sum_congr rfl
  intro a _
  rw [full_mass,numerator,orient_value]
  rfl

theorem average_orientations {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u : Pair I Y → H} (h : Integrable u (two I γ)) :
    Integrable (fun z => ∑ a, u (orient Y a z)) (two I γ) ∧
    (∫ z, ∑ a, u (orient Y a z) ∂two I γ) =
      Fintype.card (Mask I) • ∫ z, u z ∂two I γ := by
  have hint (a : Mask I) : Integrable (fun z => u (orient Y a z)) (two I γ) :=
    ((orient_preserves γ a).integrable_comp h.aestronglyMeasurable).mpr h
  refine ⟨integrable_finset_sum _ (fun a _ => hint a),?_⟩
  rw [integral_finset_sum _ (fun a _ => hint a)]
  simp only [fun a => (orient_preserves γ a).integral_comp' u,sum_const,card_univ]

theorem total_integral (h : Integrable (full b) (reference I γ)) :
    Integrable (fun z => total (factors b z)) (two I γ) ∧
    (∫ z, total (factors b z) ∂two I γ) =
      Fintype.card (Mask I) * (∫ w, full b w ∂reference I γ)^2 := by
  have hd : Integrable (donor b) (two I γ) := h.mul_prod h
  have hh := average_orientations hd
  unfold total
  simp_rw [full_mass]
  rw [← show Fintype.card (Mask I) • (∫ w, full b w ∂reference I γ)^2 =
      (Fintype.card (Mask I) : ℝ) * (∫ w, full b w ∂reference I γ)^2 by rw [nsmul_eq_mul]]
  refine ⟨hh.1,hh.2.trans ?_⟩
  unfold donor two
  rw [integral_prod_mul,sq]

theorem signed_integral (h : Integrable (numerator b f g) (two I γ)) :
    (∫ z, paired (mass (factors b z) univ) (observe f z) (observe g z) univ ∂two I γ) =
      Fintype.card (Mask I) • ∫ z, numerator b f g z ∂two I γ := by
  simp_rw [signed_identity]
  exact (average_orientations h).2

end XuGap.Su2Construction.Exchange
end

/-! Exact partition cancellation on product reference fields. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable [DecidableEq E] {U : Pair I Y → Finset E} {V : Pair I Y → Finset I}
    {X : E → Finset I} {B : I → Finset I} {q : E → ℝ} {p : I → ℝ}
    {ρ : I → I → ℝ} {t M : ℝ}
    {r : Pair I Y → I → ℝ} {d c : I → ℝ}

def scaledMass (γ : Measure Y) (b : E → (I → Y) → ℝ) :=
  (Fintype.card (Mask I):ℝ) * (∫ w, full b w ∂reference I γ)^2

/-- Keep the exact complex numerator even when the product vanishes
on hybrid pairs. The square of the partition cancels only at the end. -/
theorem normalized
    (hc : Comparison (two I γ) (factors b) U V X B (scaledMass γ b) q p)
    (hm : Moments (two I γ) (factors b) r (scaledMass γ b) M)
    (hz : 0 < ∫ w, full b w ∂reference I γ)
    (hint : Integrable (numerator b f g) (two I γ))
    (ht : 0 ≤ t) (hρ : ∀ i, ρ i i = 0) (htri : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hrow : ∀ i, Row (Sum.elim X B) (Sum.elim q p) ρ (2*t) i ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hc' : ∀ i, 0 ≤ c i)
    (hf : ∀ z, Oscillation (observe f z) (fun i => d i * r z i))
    (hg : ∀ z, Oscillation (observe g z) (fun i => c i * r z i)) :
    ‖(∫ z, numerator b f g z ∂two I γ) / (Complex.ofReal (∫ w, full b w ∂reference I γ))^2‖ ≤
      (2*M+1) * ∑ i, ∑ j, d i * c j * Real.exp (-t * ρ i j) := by
  have h := bilinear hc hm ht hρ htri hrow hd hc' hf hg
  rw [signed_integral hint,nsmul_eq_mul,norm_mul,Complex.norm_natCast,scaledMass] at h
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  apply (div_le_iff₀ (pow_pos hz 2)).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Mask I) by positivity)
  exact h.trans_eq (by ring)

end XuGap.Su2Construction.Exchange
end

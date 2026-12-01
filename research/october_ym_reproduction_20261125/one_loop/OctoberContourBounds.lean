import OctoberFineStrip

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary Matrix
open scoped Matrix Topology BigOperators

/-- The physical cubic and ghost vertices have no constant term. The two
fee records and the Taylor data are the ones selected in FullPlanned.pouring. -/
theorem bare_vertices_at_zero {G : Gauge} {U V : Jar G} {σ A B : ℝ}
    (hs : 0 < σ) (paid : U.fees σ A) (fees : V.fees σ B)
    (soft : U.soft 3) (wilson : V.grey) (b : Fslot G) :
    (granary G (U.combine V).cast).spot b 0 0 = 0 ∧ (quarry G).spot b 0 0 = 0 := by
  constructor
  · ext i j
    have play : Play (granary G (U.combine V).cast) σ :=
      (paid.pay fees).live.plus (matina_green.pay matina_green.rear)
    have zero := (rays_at_zero ((Barter.windowR (play.spot b) hs 0 i j).sub
      ((herr_cont b i j).contDiffAt.analyticAt))).mp
      ((inflamed soft wilson fees hs b i j).weaker (by decide : 1 ≤ 2))
    simpa [herr,vectorC,ghostC,tachy,axes] using zero
  · ext ⟨i,x⟩ ⟨j,y⟩
    obtain ⟨a,ha⟩ := axisEquiv.surjective b.1
    obtain ⟨t,v⟩ := b
    change coord a = t at ha
    subst t
    rw [vac_only i,vac_only j, recordStand]
    simp [Exterior.q]

/-- The outer mass factor and the inner inverse factors bound the three
two-insertion terms separately, including the intermediate momentum. -/
theorem opposite_regulator_weights {y a b : ℝ} (hy : 0 < y) (ha : y ≤ a) (hb : y ≤ b) :
    y^4 / a^4 ≤ 1 ∧ y^4 * (a+b)^2 / (a^4*b^2) ≤ 4 ∧
    y^6 * (a+b)^2 / (a^4*b^4) ≤ 4 := by
  have pa := hy.trans_le ha
  have pb := hy.trans_le hb
  have h₁ : y^4 ≤ a^4 := pow_le_pow_left₀ hy.le ha _
  have h₂ : y^4 ≤ a^2*b^2 := by calc
    y^4 = y^2*y^2 := by ring
    _ ≤ a^2*b^2 := by gcongr
  have h₃ : y^6 ≤ a^2*b^4 := by calc
    y^6 = y^2*y^4 := by ring
    _ ≤ a^2*b^4 := by gcongr
  have h₄ : y^6 ≤ a^4*b^2 := by calc
    y^6 = y^4*y^2 := by ring
    _ ≤ a^4*b^2 := by gcongr
  have hS : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  refine ⟨(div_le_one (by positivity)).mpr h₁,(div_le_iff₀ (by positivity)).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hS (pow_nonneg hy.le 4),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg a),mul_le_mul_of_nonneg_right h₁ (sq_nonneg b)]
  · nlinarith only [mul_le_mul_of_nonneg_left hS (pow_nonneg hy.le 6),
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg a),mul_le_mul_of_nonneg_right h₄ (sq_nonneg b)]

private theorem norm_product {α : Type} [Fintype α] [DecidableEq α]
    {M N : CompM α α} {A B : ℝ} (h : vflux M ≤ A) (k : vflux N ≤ B) :
    vflux (M*N) ≤ A*B :=
  (flux_power M N).trans (mul_le_mul h k (flux_nonneg _) ((flux_nonneg _).trans h))

set_option maxHeartbeats 650000 in
/-- The full ordered trace supplied by the determinant. The direct and
subtracted terms have different momentum routings. -/
theorem figure_endpoint_bound {α ι : Type} [Fintype α] [DecidableEq α]
    (F : Film ι α α) (i j : ι) (p q : Momentum) {a b C A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (left : vflux (F.coupon q) ≤ C/a^2)
    (right : vflux (F.coupon (q+p)) ≤ C/b^2)
    (outgoing : vflux (F.spot i (-p) (q+p)) ≤ A*(a+b))
    (incoming : vflux (F.spot j p q) ≤ A*(a+b))
    (both : vflux (F.arch i j (-p) p q) ≤ B) :
    ‖F.figure i j p q‖ ≤ (Fintype.card α : ℝ)*(C*B+2*C^2*A^2)*(1/a^2+1/b^2) := by
  let direct := F.coupon q * F.arch i j (-p) p q
  let crossed := ((F.coupon q * F.spot i (-p) (q+p)) * F.coupon (q+p)) * F.spot j p q
  have d : vflux direct ≤ C/a^2 * B := norm_product left both
  have e : vflux crossed ≤ (C/a^2 * (A*(a+b)) * (C/b^2)) * (A*(a+b)) :=
    norm_product (norm_product (norm_product left outgoing) right) incoming
  have H := (flux_sub direct crossed).trans (add_le_add d e)
  have idn : F.figure i j p q = (direct-crossed).trace := by
    simp only [Film.figure,Film.framePay,neg_add_cancel,add_zero,direct,crossed]
  rw [idn,mul_assoc]
  apply (flux_trace _).trans
  apply mul_le_mul_of_nonneg_left (H.trans ?_) (Nat.cast_nonneg _)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hC hB) (sq_nonneg a),
    mul_nonneg (sq_nonneg (C*A)) (sq_nonneg (a-b))]

#print axioms bare_vertices_at_zero
#print axioms opposite_regulator_weights
#print axioms figure_endpoint_bound
end YM.OctoberShell

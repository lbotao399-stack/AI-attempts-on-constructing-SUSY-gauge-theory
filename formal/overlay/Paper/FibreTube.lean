import Paper.Readings
import Paper.TraceShift
import Paper.Marked

/-! # A lower bound at fixed gluino transports with a sharp lift

The product of link balls lies around the chosen lift in the
auxiliary integration variables. Overwriting the first links preserves
the chord bound. The Boltzmann cost of high total curvature then beats
the explicit volume of this neighbourhood. -/

namespace Paper.Readings
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

theorem chord_difference (u v : SU2) : ‖u.val-v.val‖ = size (u*v⁻¹) := by
  have h : v.val * (v⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel v)
  unfold size
  change _ = ‖u.val*(v⁻¹).val-1‖
  rw [← h,← sub_mul,CStarRing.norm_mul_mem_unitary _ (unitary_su v⁻¹)]

theorem chord_product (u v y z : SU2) :
    ‖(u*y).val-(v*z).val‖ ≤ ‖u.val-v.val‖ + ‖y.val-z.val‖ := by
  have h : (u*y).val-(v*z).val = (u.val-v.val)*y.val+v.val*(y.val-z.val) := by
    change u.val*y.val-v.val*z.val=_
    noncomm_ring
  rw [h]
  refine (norm_add_le ..).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ (unitary_su y),
    CStarRing.norm_mem_unitary_mul _ (unitary_su v)]

theorem chord_inverse (u v : SU2) : ‖(u⁻¹).val-(v⁻¹).val‖ = ‖u.val-v.val‖ := by
  change ‖star u.val-star v.val‖ = _
  rw [← star_sub,norm_star]

theorem chord_plaquette (U W : GaugeField N) {r : ℝ}
    (h : ∀ e, ‖(U e).val-(W e).val‖ ≤ r) (x : Lattice N) (i j : Fin 4) :
    size (plaquette U x i j) ≤ size (plaquette W x i j) + 4*r := by
  have z := dist_triangle (plaquette U x i j).val (plaquette W x i j).val 1
  simp only [dist_eq_norm] at z
  refine z.trans ?_
  rw [add_comm]
  apply add_le_add (le_refl _)
  unfold plaquette
  refine (chord_product ..).trans ?_
  rw [chord_inverse,show 4*r=r+r+(r+r) by ring]
  exact add_le_add ((chord_product ..).trans (add_le_add (h _) (h _)))
    ((chord_product ..).trans (add_le_add (h _) (h _)))

/-- Restoring the prescribed two-link products does not amplify the
largest link error around a field that already has these products. -/
theorem restore_chord (U Y : GaugeField (N*2)) {r : ℝ} (h : ∀ e, size (Y e) ≤ r)
    (e : Lattice (N*2) × Fin 4) :
    ‖(Retained.insert (fermionLinks U) (Y * U) e).val-(U e).val‖ ≤ r := by
  rcases e with ⟨z,i⟩
  by_cases b : ∃ x : Lattice N, fineSite x = z
  · obtain ⟨x,rfl⟩ := b
    rw [Retained.first,Pi.mul_apply,chord_difference]
    have a : fermionLinks U (x,i) *
        (Y (fineSite x + unitStep i,i) * U (fineSite x + unitStep i,i))⁻¹ *
        (U (fineSite x,i))⁻¹ =
      U (fineSite x,i) * (Y (fineSite x + unitStep i,i))⁻¹ * (U (fineSite x,i))⁻¹ := by
      unfold fermionLinks
      group
    rw [a,size_conj,size_inv]
    exact h _
  rw [Retained.remaining _ _ _ _ b,Pi.mul_apply,chord_difference,mul_inv_cancel_right]
  exact h _

/-- A product neighbourhood in the auxiliary Haar variables around
any sharp lift of the specified transports. -/
theorem restore_mask (U Y : GaugeField (N*2)) {t r : ℝ}
    (k : U ∈ Occupied.hardSet _ t) (h : ∀ e, size (Y e) ≤ r) :
    Retained.insert (fermionLinks U) (Y * U) ∈ Occupied.hardSet _ (t+4*r) := by
  rw [Occupied.hard_condition] at k ⊢
  exact fun x i j p => (chord_plaquette _ _ (restore_chord U Y h) x i j).trans
    (add_le_add (k x i j p) le_rfl)

/-- The one-link volume is independent of the period and the background. -/
def ballVolume (r : ℝ) := haar.real {g | size g < r}

theorem ball_positive {r : ℝ} (h : 0 < r) : 0 < ballVolume r := by
  have z : IsOpen {g : SU2 | size g < r} :=
    isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const
  exact ENNReal.toReal_pos (z.measure_pos haar ⟨1,by simpa [size] using h⟩).ne'
    (measure_ne_top _ _)

def ballProduct (N : ℕ+) (r : ℝ) : Set (GaugeField (N*2)) :=
  Set.univ.pi (fun _ => {g : SU2 | size g < r})

theorem ball_measurable (N : ℕ+) (r : ℝ) : MeasurableSet (ballProduct N r) := by
  have z : IsOpen {g : SU2 | size g < r} :=
    isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const
  exact MeasurableSet.univ_pi (fun _ => z.measurableSet)

theorem fine_edges (N : ℕ+) : Fintype.card (Lattice (N*2) × Fin 4) = 64*N.val^4 := by
  unfold Lattice
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,PNat.mul_coe]
  norm_num
  ring

theorem ball_mass (N : ℕ+) (r : ℝ) :
    (gaugeMeasure (N*2)).real (ballProduct N r) = ballVolume r ^ (64*N.val^4) := by
  rw [Measure.real_def,gaugeMeasure,ballProduct,Measure.pi_pi,Finset.prod_const,
    Finset.card_univ,fine_edges,ENNReal.toReal_pow]
  rfl

theorem translate_fine (U : GaugeField N) :
    MeasurePreserving (fun Y => Y * U) (gaugeMeasure N) (gaugeMeasure N) :=
  measurePreserving_pi (fun _ => haar) (fun _ => haar)
    (f:=fun i g => g * U i) fun _ => haar_right _

/-- For the smooth theory at fixed two-link transports, the inner gauge
integral has a lower bound as soon as these transports admit one sharp lift. -/
theorem fibre_lower {r t L : ℝ} (U : GaugeField (N*2))
    (u : U ∈ Occupied.hardSet _ t) (w : GaugeField (N*2) → ℝ)
    (s : Continuous w) (h : ∀ W, 0 ≤ w W)
    (l : ∀ W ∈ Occupied.hardSet _ (t+4*r), L ≤ w W) :
    ballVolume r ^ (64*N.val^4) * L ≤
    ∫ Y, w (Retained.insert (fermionLinks U) Y) ∂gaugeMeasure (N*2) := by
  let A := fun Y => w (Retained.insert (fermionLinks U) (Y*U))
  have p : Continuous A :=
    s.comp (Retained.insert_continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have b := p.integrable_of_hasCompactSupport (μ:=gaugeMeasure (N*2))
    (HasCompactSupport.of_compactSpace _)
  have j : (∫ Y in ballProduct N r, L ∂gaugeMeasure (N*2)) ≤
      ∫ Y in ballProduct N r, A Y ∂gaugeMeasure (N*2) := by
    refine setIntegral_mono_on (integrable_const _).integrableOn b.integrableOn
      (ball_measurable _ _) ?_
    intro Y y
    exact l _ (restore_mask U Y u (fun e => (show size (Y e) < r from y e trivial).le))
  rw [setIntegral_const,ball_mass,smul_eq_mul] at j
  refine j.trans ?_
  rw [← (translate_fine U).integral_comp (Homeomorph.mulRight U).measurableEmbedding
    (fun Y => w (Retained.insert (fermionLinks U) Y))]
  exact setIntegral_le_integral b (ae_of_all _ fun _ => h _)

open YM.Lattice (Face Per)

/-- Total squared chord, each positive face counted once. -/
def curvatureSum (U : GaugeField N) : ℝ :=
  ∑ p : Face (Per N), size (plaquette U p.1 p.2.val.1 p.2.val.2)^2

theorem curvature_continuous : Continuous (curvatureSum (N:=N)) := by
  apply continuous_finsetSum
  intro p _
  exact (((continuous_subtype_val.comp (plaquette_continuous ..)).sub continuous_const).norm).pow 2

theorem curvature_max {U : GaugeField (N*2)} {t : ℝ} (a : U ∈ Occupied.hardSet _ t) :
    curvatureSum U ≤ 96*(N.val:ℝ)^4*t^2 := by
  have h := (Occupied.hard_condition U t).mp a
  unfold curvatureSum
  refine (Finset.sum_le_card_nsmul _ _ _ (fun p _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h _ _ _ p.2.property.ne) 2)).trans_eq ?_
  rw [Finset.card_univ,Occupied.face_count,nsmul_eq_mul]
  push_cast
  rfl

theorem weight_product (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    wilsonWeight β c U =
      Real.exp (96*(N.val:ℝ)^4*β - β/2*curvatureSum U) *
      ∏ p : Face (Per (N*2)), c (plaquette U p.1 p.2.val.1 p.2.val.2) := by
  rw [Occupied.wilson_faces]
  dsimp only
  rw [Finset.prod_mul_distrib,← Real.exp_sum]
  congr 2
  simp_rw [Wilson.trace_loss,mul_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Occupied.face_count,
    nsmul_eq_mul,← Finset.mul_sum]
  unfold curvatureSum
  push_cast
  ring

theorem weight_upper {c : SU2 → ℝ} (hc : IsCutoff c)
    {β d C : ℝ} (b : 0 ≤ β) (h : ∀ g, c g ≤ C)
    {U : GaugeField (N*2)} (k : (N.val:ℝ)^4*d^2/2 ≤ curvatureSum U) :
    wilsonWeight β c U ≤ (Real.exp (96*β-β*d^2/4) * C^96)^(N.val^4) := by
  rw [weight_product,mul_pow,← Real.exp_nat_mul,← pow_mul]
  apply mul_le_mul _ _ (Finset.prod_nonneg (fun _ _ => hc.nonneg _)) (Real.exp_pos _).le
  · rw [Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left k b]
  convert Finset.prod_le_prod (s:=Finset.univ)
    (f:=fun p : Face (Per (N*2)) => c (plaquette U p.1 p.2.val.1 p.2.val.2))
    (g:=fun _ => C) (fun _ _ => hc.nonneg _) (fun _ _ => h _) using 1
  rw [Finset.prod_const,Finset.card_univ,Occupied.face_count]

theorem weight_lower {c : SU2 → ℝ} (hc : IsCutoff c)
    {β d r : ℝ} (b : 0 ≤ β) (z : 0 ≤ r) (a : r ≤ d/32)
    (h : ∀ g, size g ≤ d → c 1 / 2 ≤ c g)
    {U : GaugeField (N*2)} (k : U ∈ Occupied.hardSet _ r) :
    (Real.exp (96*β-β*d^2/16) * (c 1 / 2)^96)^(N.val^4) ≤ wilsonWeight β c U := by
  rw [weight_product,mul_pow,← Real.exp_nat_mul,← pow_mul]
  apply mul_le_mul _ _ (pow_nonneg (half_pos hc.one).le _) (Real.exp_pos _).le
  · rw [Real.exp_le_exp]
    push_cast
    have e := (curvature_max k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z a 2) (by positivity))
    have l : curvatureSum U ≤ (N.val:ℝ)^4*d^2/8 := by
      linarith only [e,show 0 ≤ (N.val:ℝ)^4*d^2 by positivity]
    linarith only [mul_le_mul_of_nonneg_left l b]
  have e := (Occupied.hard_condition _ _).mp k
  convert Finset.prod_le_prod (s:=Finset.univ)
    (g:=fun p : Face (Per (N*2)) => c (plaquette U p.1 p.2.val.1 p.2.val.2))
    (f:=fun _ => c 1 / 2) (fun _ _ => (half_pos hc.one).le)
    (fun p _ => h _ ((e _ _ _ p.2.property.ne).trans (by linarith))) using 1
  rw [Finset.prod_const,Finset.card_univ,Occupied.face_count]

theorem entropy_price {c : SU2 → ℝ} (hc : IsCutoff c) {d : ℝ} (u : 0 < d)
    (C : ℝ) : ∀ᶠ β : ℝ in atTop,
    Real.exp (96*β-β*d^2/4) * C^96 ≤
      (1/2:ℝ) * (ballVolume (d/256)^64 * (Real.exp (96*β-β*d^2/16) * (c 1/2)^96)) := by
  have a := ball_positive (by positivity : 0 < d/256)
  have h := hc.one
  have t : Tendsto (fun β : ℝ => Real.exp (-(β*(3*d^2/16))) * C^96) atTop (𝓝 0) := by
    have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (by positivity : 0 < 3*d^2/16))
    simpa using e.mul_const (C^96)
  filter_upwards [t.eventually (ge_mem_nhds
    (by positivity : 0 < (1/2:ℝ) * (ballVolume (d/256)^64 * (c 1/2)^96)))] with β e
  have q := mul_le_mul_of_nonneg_left e (Real.exp_pos (96*β-β*d^2/16)).le
  rw [← mul_assoc,← Real.exp_add,
    show 96*β-β*d^2/16+-(β*(3*d^2/16))=96*β-β*d^2/4 by ring] at q
  exact q.trans_eq (by ring)

theorem continuous_cutoff {c : SU2 → ℝ} (hc : IsCutoff c) : Continuous c := by
  obtain ⟨k,h,e⟩ := hc.smooth
  rw [show c = (fun g => k (trace g.val).re) from funext e]
  exact h.continuous.comp (Complex.continuous_re.comp
    (continuous_subtype_val.matrix_trace))

/-- Suppression on every fibre admitting a sharp lift. The comparison
constant is independent of the volume, the transports and the lift. -/
theorem rough_weight {c : SU2 → ℝ} (hc : IsCutoff c) {d : ℝ} (u : 0 < d)
    (h : ∀ g, size g ≤ d → c 1 / 2 ≤ c g) :
    ∀ᶠ β : ℝ in atTop, ∀ N : ℕ+, ∀ t : ℝ, 0 < t → t ≤ d/256 →
    ∀ U ∈ Occupied.hardSet (N*2) t, ∀ W : GaugeField (N*2),
    (N.val:ℝ)^4*d^2/2 ≤ curvatureSum W →
    wilsonWeight β c W ≤ (1/2:ℝ)^(N.val^4) *
      ∫ Y, wilsonWeight β c (Retained.insert (fermionLinks U) Y) ∂gaugeMeasure (N*2) := by
  obtain ⟨C,p⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_cutoff hc).continuousOn
  filter_upwards [entropy_price hc u C,eventually_ge_atTop (0:ℝ)] with β e b N t v j U k W a
  have w : Continuous (wilsonWeight (N:=N*2) β c) := (wilsonFamily N β hc).continuous
  have l := fibre_lower (r:=d/256) U k _ w (Wilson.nonnegative hc.nonneg β)
    (fun _ H => weight_lower hc b (by positivity) (by linarith) h H)
  have upper := weight_upper hc b (fun g => (le_abs_self (c g)).trans (p g trivial)) a
  have z := pow_le_pow_left₀ (show 0 ≤ Real.exp (96*β-β*d^2/4) * C^96 by positivity) e (N.val^4)
  rw [mul_pow (1/2:ℝ),mul_pow (ballVolume _ ^ 64),← pow_mul] at z
  exact upper.trans (z.trans (mul_le_mul_of_nonneg_left l (by positivity)))

end
end Paper.Readings

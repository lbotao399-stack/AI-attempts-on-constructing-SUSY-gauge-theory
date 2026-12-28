import XuGap
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Xu v2, Appendix D.1, second paragraph (1921–1942)

We use the current and both charge variations instead of classifying
symmetric tensors. The spectral reference measure can be singular. The
little-group comparison below is derived from integrated covariance for
each *constant* transformation. No simultaneous exceptional set in the
momentum variable or continuity of a spectral density is presupposed.
-/
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal InnerProductSpace
namespace XuGap.D2

abbrev V := Fin 4 → ℝ

section Transport
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Quadratic spectral densities for a fixed transformation, before
and after transport. All test functions are nonnegative. -/
def Transport (μ : Measure X) (t : X → X) (f F : X → ℝ) : Prop :=
  ∀ w : X → ℝ≥0∞, Measurable w →
    (∫⁻ p, w (t p) * ENNReal.ofReal (f p) ∂μ) = ∫⁻ p, w p * ENNReal.ofReal (F p) ∂μ

omit [SigmaFinite μ] in
/-- A vanishing target cannot mask a nonzero source. -/
theorem transport_zero {t : X → X} (ht : Measurable t) {f F : X → ℝ}
    (hf : Measurable f) (hF : Measurable F) (hp : ∀ p, 0 ≤ f p)
    (h : Transport μ t f F) :
    ∀ᵐ p ∂μ, F (t p) ≠ 0 ∨ f p = 0 := by
  let s := {p | F p = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun hF measurable_const
  let w := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hw : Measurable w := measurable_const.indicator hs
  have z := h w hw
  have rhs : (fun p => w p * ENNReal.ofReal (F p)) = (fun _ => 0) := by
    funext p
    by_cases e : F p = 0 <;> simp [w, s, e]
  rw [rhs, lintegral_zero] at z
  filter_upwards [(lintegral_eq_zero_iff ((hw.comp ht).mul hf.ennreal_ofReal)).mp z] with p e
  by_cases ep : F (t p) = 0
  · right
    have hz : ENNReal.ofReal (f p) = 0 := by simpa [Function.comp, w, s, ep] using e
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (hp p)
  · exact Or.inl ep

/-- Cancel the unspecified change of scalar reference measure by
cross-testing the two quadratic forms. -/
theorem transport_cross {t u : X → X} (ht : Measurable t) (hu : Measurable u)
    (inv : ∀ p, u (t p) = p) {f F h H : X → ℝ}
    (mf : Measurable f) (mF : Measurable F) (mh : Measurable h) (mH : Measurable H)
    (nf : ∀ p, 0 ≤ f p) (nF : ∀ p, 0 ≤ F p) (nh : ∀ p, 0 ≤ h p) (nH : ∀ p, 0 ≤ H p)
    (a : Transport μ t f F) (b : Transport μ t h H) :
    ∀ᵐ p ∂μ, f p * H (t p) = h p * F (t p) := by
  have e : (fun p => ENNReal.ofReal (H (t p)) * ENNReal.ofReal (f p)) =ᵐ[μ]
      (fun p => ENNReal.ofReal (F (t p)) * ENNReal.ofReal (h p)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((mH.comp ht).ennreal_ofReal.mul mf.ennreal_ofReal)
      ((mF.comp ht).ennreal_ofReal.mul mh.ennreal_ofReal) ?_
    intro s hs _
    let w := fun p => s.indicator (fun _ => (1 : ℝ≥0∞)) (u p)
    have hw : Measurable w := (measurable_const.indicator hs).comp hu
    have ha := a (fun p => w p * ENNReal.ofReal (H p)) (hw.mul mH.ennreal_ofReal)
    have hb := b (fun p => w p * ENNReal.ofReal (F p)) (hw.mul mF.ennreal_ofReal)
    have eq := ha.trans ((lintegral_congr (fun p =>
      mul_right_comm (w p) (ENNReal.ofReal (H p)) (ENNReal.ofReal (F p)))).trans hb.symm)
    rw [← lintegral_indicator hs, ← lintegral_indicator hs]
    convert eq using 1 <;> apply lintegral_congr <;> intro p <;>
      by_cases hp : p ∈ s <;> simp [w, inv, hp]
  filter_upwards [e] with p ep
  change ENNReal.ofReal (H (t p)) * ENNReal.ofReal (f p) =
    ENNReal.ofReal (F (t p)) * ENNReal.ofReal (h p) at ep
  rw [← ENNReal.ofReal_mul (nH _), ← ENNReal.ofReal_mul (nF _)] at ep
  rw [mul_comm, mul_comm (h p)]
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (nH _) (nf _)) (mul_nonneg (nF _) (nh _))).mp ep

#print axioms XuGap.D2.transport_zero
#print axioms XuGap.D2.transport_cross
end Transport

section Cone
variable {X G W : Type*} [MeasurableSpace X] [Group G] [MeasurableSpace G]
  [MulAction G X] [MeasurableSMul₂ G X]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {μ : Measure X} [SigmaFinite μ]

/-- Real test directions suffice for a real current with complex amplitudes. -/
def quad (J : V →L[ℝ] W) (v : V) := ‖J v‖ ^ 2

/-- R acts on test vectors, hence reverses multiplication. -/
structure Covariant (μ : Measure X) (R : G → V ≃L[ℝ] V) (J : X → V →L[ℝ] W) : Prop where
  comp : ∀ g n v, R (g * n) v = R n (R g v)
  meas : ∀ v, Measurable (fun p => quad (J p) v)
  joint : ∀ v, Measurable (fun z : G × X => quad (J z.2) (R z.1 v))
  cov : ∀ g v, Transport μ (fun p => g • p)
    (fun p => quad (J p) (R g v)) (fun p => quad (J p) v)

variable {R : G → V ≃L[ℝ] V} {J : X → V →L[ℝ] W}

theorem Covariant.comparison (a : Covariant μ R J) (ν : Measure G) [SFinite ν]
    (v w : V) : ∀ᵐ p ∂μ, ∀ᵐ g ∂ν,
    (quad (J p) (R g v) * quad (J (g • p)) w =
      quad (J p) (R g w) * quad (J (g • p)) v) ∧
    (quad (J (g • p)) v ≠ 0 ∨ quad (J p) (R g v) = 0) := by
  have m (x : V) : Measurable (fun z : G × X => quad (J (z.1 • z.2)) x) :=
    (a.meas x).comp (measurable_fst.smul measurable_snd)
  apply (Measure.ae_ae_comm (μ := ν) (ν := μ) _).mp
  · filter_upwards with g
    have mt : Measurable (fun p : X => g • p) := measurable_const.smul measurable_id
    have mi : Measurable (fun p : X => g⁻¹ • p) := measurable_const.smul measurable_id
    have mg (x : V) : Measurable (fun p => quad (J p) (R g x)) := a.meas _
    exact (transport_cross mt mi (inv_smul_smul g) (mg v) (a.meas v) (mg w) (a.meas w)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (fun _ => sq_nonneg _) (a.cov g v) (a.cov g w)).and
      (transport_zero mt (mg v) (a.meas v) (fun _ => sq_nonneg _) (a.cov g v))
  · exact (measurableSet_eq_fun ((a.joint v).mul (m w)) ((a.joint w).mul (m v))).inter
      ((measurableSet_eq_fun (m v) measurable_const).compl.union
        (measurableSet_eq_fun (a.joint v) measurable_const))

#print axioms XuGap.D2.Covariant.comparison

variable [MeasurableMul G]

/-- Haar right translation is applied only after fixing p. For each
stabilizer element n we may pick a different good pair g, gn. -/
theorem Covariant.stabilizer (a : Covariant μ R J) (ν : Measure G) [SFinite ν]
    [NeZero ν] [ν.IsMulRightInvariant] :
    ∀ᵐ p ∂μ, ∀ n : G, n • p = p → ∀ v w : V,
      quad (J p) (R n v) * quad (J p) w = quad (J p) (R n w) * quad (J p) v := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq V
  have hall : ∀ᵐ p ∂μ, ∀ i j : ℕ, ∀ᵐ g ∂ν,
      (quad (J p) (R g (d i)) * quad (J (g • p)) (d j) =
       quad (J p) (R g (d j)) * quad (J (g • p)) (d i)) ∧
      (quad (J (g • p)) (d i) ≠ 0 ∨ quad (J p) (R g (d i)) = 0) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => a.comparison ν _ _
  filter_upwards [hall] with p hp
  intro n hn v w
  simp only [← ae_all_iff] at hp
  obtain ⟨g,hg,hgn⟩ := (hp.and ((measurePreserving_mul_right ν n).quasiMeasurePreserving.ae hp)).exists
  simp only [mul_smul, hn, a.comp] at hgn
  have cc (L : V →L[ℝ] W) : Continuous (quad L) := L.continuous.norm.pow 2
  by_cases h : ∃ i, quad (J (g • p)) (d i) ≠ 0
  · obtain ⟨k,hk⟩ := h
    let b := quad (J (g • p)) (d k)
    let c := quad (J p) (R g (d k))
    let e := quad (J p) (R n (R g (d k)))
    have h1 : (fun x => quad (J p) (R g x) * b) =
        (fun x => c * quad (J (g • p)) x) :=
      hd.equalizer (((cc _).comp (R g).continuous).mul continuous_const)
        (continuous_const.mul (cc _)) (funext fun i => (hg i k).1)
    have h2 : (fun x => quad (J p) (R n (R g x)) * b) =
        (fun x => e * quad (J (g • p)) x) :=
      hd.equalizer ((((cc _).comp (R n).continuous).comp (R g).continuous).mul continuous_const)
        (continuous_const.mul (cc _)) (funext fun i => (hgn i k).1)
    obtain ⟨x,rfl⟩ := (R g).surjective v
    obtain ⟨y,rfl⟩ := (R g).surjective w
    apply mul_right_cancel₀ (show b*b ≠ 0 from mul_ne_zero hk hk)
    rw [mul_mul_mul_comm, mul_mul_mul_comm (quad _ (R n (R g y))) _ b b,
        congrFun h2 x, congrFun h1 y, congrFun h2 y, congrFun h1 x]
    ring
  · push_neg at h
    have hz : (fun x => quad (J p) (R g x)) = (fun _ => (0 : ℝ)) :=
      hd.equalizer ((cc _).comp (R g).continuous) continuous_const
        (funext fun i => (hg i i).2.resolve_left (not_not.mpr (h i)))
    obtain ⟨x,rfl⟩ := (R g).surjective v
    obtain ⟨y,rfl⟩ := (R g).surjective w
    rw [congrFun hz x, congrFun hz y, mul_zero, mul_zero]

/-- If a shear fixes its increment in the image of J, projective
invariance forces the increment to have norm zero. -/
theorem shear_zero (L : V →L[ℝ] W) (A : V ≃L[ℝ] V)
    (rel : ∀ v w, quad L (A v) * quad L w = quad L (A w) * quad L v)
    (x u : V) (step : L (A x) = L x + L u) (fix : L (A u) = L u) : L u = 0 := by
  by_contra ne
  have hp : quad L u ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ne)
  have eq (y : V) : ‖L (A y)‖^2 = ‖L y‖^2 := by
    have hh := rel y u
    rw [show quad L (A u) = quad L u by simp [quad, fix], mul_comm (quad L u)] at hh
    exact mul_right_cancel₀ hp hh
  have ep := eq x
  have em := eq (x-u)
  rw [step] at ep
  rw [map_sub, map_sub, step, fix, add_sub_cancel_right, map_sub] at em
  have hn := parallelogram_law_with_norm ℂ (L x) (L u)
  simp only [← sq] at hn
  have : ‖L u‖^2 = 0 := by linarith
  exact hp this

/-- Standard null frame. The test components are in the order
momentum, two transverse vectors, dual null vector. Only the two
unit shear matrices are needed. This contains no field data. -/
structure NullFrame (R : G → V ≃L[ℝ] V) (p : X) (k : V →ₗ[ℝ] ℝ) where
  e : V
  x : V
  y : V
  q : V
  span : ∀ v : V, ∃ a b c : ℝ, v = a • e + b • x + c • y + (k v) • q
  shear : ∀ u, u = x ∨ u = y → ∃ n : G, n • p = p ∧ R n e = e ∧
    R n u = u + e ∧ R n q = q + u + (1/2 : ℝ) • e

/-- Longitudinality relative to an arbitrary scalar spectral measure. -/
theorem Covariant.longitudinal (a : Covariant μ R J) (ν : Measure G) [SFinite ν]
    [NeZero ν] [ν.IsMulRightInvariant] (k : X → V →ₗ[ℝ] ℝ)
    (frame : ∀ p, NullFrame R p (k p)) :
    ∀ᵐ p ∂μ, ∃ z : W, ∀ v, J p v = k p v • z := by
  filter_upwards [a.stabilizer ν] with p hp
  let f := frame p
  have zero (u : V) (hu : u = f.x ∨ u = f.y) : J p f.e = 0 ∧ J p u = 0 := by
    obtain ⟨n,hn,he,hx,hq⟩ := f.shear u hu
    have h := shear_zero (J p) (R n) (hp n hn) u f.e (by rw [hx, map_add]) (by rw [he])
    refine ⟨h,shear_zero (J p) (R n) (hp n hn) f.q u ?_ ?_⟩
    · simp [hq, h]
    · simp [hx, h]
  obtain ⟨he,hx⟩ := zero f.x (Or.inl rfl)
  have hy := (zero f.y (Or.inr rfl)).2
  refine ⟨J p f.q,fun v => ?_⟩
  obtain ⟨r,s,t,h⟩ := f.span v
  conv_lhs => rw [h]
  simp [he,hx,hy]

#print axioms XuGap.D2.Covariant.stabilizer
#print axioms XuGap.D2.shear_zero
#print axioms XuGap.D2.Covariant.longitudinal
end Cone


/-! The spectral theorem at a finite energy cutoff. We only use quadratic
tests on sums of two differentiated current entries. The origin is kept
separate, with zero momentum. Directions can be complex and include the
conjugate polarizations. -/

abbrev Dir := V × V

def freq (k : V →ₗ[ℝ] ℝ) (v : Dir) : ℂ := k v.1 + Complex.I * (k v.2 : ℂ)

def amplitude {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J : V →L[ℝ] W) (v : Dir) : W := J v.1 + Complex.I • J v.2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

/-- The bounded blocks of momentum and shell-filtered current.
The origin/punctured null/timelike projections are O, N, T. -/
structure Block (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  M : Dir → Op H
  U : Dir → Op H

def Block.curl (b : Block H) (v w : Dir) : Op H :=
  (b.M v * b.U w - b.U w * b.M v) - (b.M w * b.U v - b.U v * b.M w)

structure Split (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  O : Op H
  N : Op H
  T : Op H
  resolve : ∀ x, O x + N x + T x = x

section Read
variable {X G W : Type*} [MeasurableSpace X] [Group G] [MeasurableSpace G]
  [MulAction G X] [MeasurableSMul₂ G X]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {μ : Measure X} [SigmaFinite μ] {R : G → V ≃L[ℝ] V}
  {J : X → V →L[ℝ] W} {k : X → V →ₗ[ℝ] ℝ}

/-- A2 spectral multiplier law. The profile includes the cutoff and
the transfer test; no condition on the spectral weight of the cone. -/
structure Read (μ : Measure X) (k : X → V →ₗ[ℝ] ℝ) (J : X → V →L[ℝ] W)
    (s : Split H) (Ω : H) (b : Block H) where
  profile : X → ℂ
  vacuum : ∀ v, b.M v Ω = 0
  origin : ∀ v x, s.O (b.M v x) = 0
  spectral : ∀ v w u t : Dir, ∀ c : ℂ,
    ENNReal.ofReal (‖s.N (b.M v (b.U w Ω) + c • b.M u (b.U t Ω))‖^2) =
      ∫⁻ p, ENNReal.ofReal (‖profile p •
        (freq (k p) v • amplitude (J p) w + c • freq (k p) u • amplitude (J p) t)‖^2) ∂μ

theorem complex_longitudinal {L : V →L[ℝ] W} {l : V →ₗ[ℝ] ℝ} {z : W}
    (h : ∀ v, L v = l v • z) (v : Dir) : amplitude L v = freq l v • z := by
  simp only [amplitude, freq, h, add_smul, mul_smul, Complex.coe_smul]

theorem Read.curl_projections [MeasurableMul G] (ν : Measure G) [SFinite ν] [NeZero ν]
    [ν.IsMulRightInvariant] (a : Covariant μ R J) (frame : ∀ p, NullFrame R p (k p))
    {s : Split H} {Ω : H} {b : Block H} (r : Read μ k J s Ω b) (v w : Dir) :
    s.O (b.curl v w Ω) = 0 ∧ s.N (b.curl v w Ω) = 0 := by
  have eq : b.curl v w Ω = b.M v (b.U w Ω) - b.M w (b.U v Ω) := by
    simp [Block.curl, r.vacuum]
  rw [eq]
  refine ⟨by simp [r.origin],?_⟩
  have hx := r.spectral v w w v (-1)
  have hz : ENNReal.ofReal (‖s.N (b.M v (b.U w Ω) - b.M w (b.U v Ω))‖^2) = 0 := by
    simp only [neg_one_smul, ← sub_eq_add_neg] at hx
    rw [hx, ← lintegral_zero (μ := μ)]
    apply lintegral_congr_ae
    filter_upwards [a.longitudinal ν k frame] with p hp
    obtain ⟨z,hz⟩ := hp
    rw [complex_longitudinal hz, complex_longitudinal hz, smul_comm (freq (k p) v),
      sub_self]
    simp
  exact norm_eq_zero.mp (by nlinarith [ENNReal.ofReal_eq_zero.mp hz])

#print axioms XuGap.D2.complex_longitudinal
#print axioms XuGap.D2.Read.curl_projections
end Read

section Charge
variable {D : Submodule ℂ H} {S : Superalgebra D} {P : ℝ → Op H}

/-- The odd curl is the dotted charge on the current curl, on each
common real test. In this identity the i is in the derivative. -/
theorem fz_current_curl (F : FZ S) :
    F.curl = F.c₁ • S.dotted 0 false
      (S.deriv 1 0 (F.J 0 0) - S.deriv 0 0 (F.J 1 0)) := by
  simp only [FZ.curl, FZ.a, map_smul, map_sub, S.dotted_deriv, smul_sub]

/-- The two chiralities. The cutoff is extended by zero for negative E. -/
def charge (S : Superalgebra D) (r : EnergyCut (S.P 0) P) (dotted : Bool) (i : Fin 2)
    (E : ℝ) : Op H :=
  if he : 0 ≤ E then
    if dotted then S.cutBar r he i else S.cutQ r he i
  else 0

theorem charge_bound (r : EnergyCut (S.P 0) P) (d : Bool) (i : Fin 2)
    {E : ℝ} (he : 0 ≤ E) : ‖charge S r d i E‖ ≤ 2 * Real.sqrt E := by
  unfold charge
  rw [dif_pos he]
  split
  · exact (S.op_norm r he i).2
  · exact (S.op_norm r he i).1

theorem charge_vacuum (r : EnergyCut (S.P 0) P) (Ω : D) (hΩ : S.P 0 Ω = 0)
    (fix : ∀ E, 0 < E → P E Ω = (Ω : H)) (d : Bool) (i : Fin 2)
    {E : ℝ} (he : 0 < E) : charge S r d i E Ω = 0 := by
  have eq : r.core he.le Ω = Ω := Subtype.ext (fix E he)
  unfold charge
  rw [dif_pos he.le]
  split
  · change (S.bar i (r.core he.le Ω) : H) = 0
    rw [eq, (S.vacuum Ω hΩ i).2, Submodule.coe_zero]
  · change (S.Q i (r.core he.le Ω) : H) = 0
    rw [eq, (S.vacuum Ω hΩ i).1, Submodule.coe_zero]

/-- A polarization of the direct or the adjoint identity. The inner
charge is a spinor combination; the outer index is free. Normalizations
and phases, including reversal on the adjoint, are fixed coefficients. -/
structure Channel where
  direct : Bool
  outer : Fin 2
  inner : Fin 2 → ℂ
  v : Dir
  w : Dir

def Channel.odd (t : Channel) (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (E : ℝ) (b : Block H) : Op H :=
  ∑ i, t.inner i • (charge S r t.direct i E * b.curl t.v t.w -
    b.curl t.v t.w * charge S r t.direct i E)

def Channel.last (t : Channel) (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (E : ℝ) (b : Block H) : Op H :=
  charge S r (!t.direct) t.outer E * t.odd S r E b +
    t.odd S r E b * charge S r (!t.direct) t.outer E

theorem Channel.odd_projection (t : Channel) (r : EnergyCut (S.P 0) P)
    (Ω : D) (hΩ : S.P 0 Ω = 0) (fix : ∀ E, 0 < E → P E Ω = (Ω : H))
    {E : ℝ} (he : 0 < E) (b : Block H) (A : Op H)
    (comm : ∀ i, Commute A (charge S r t.direct i E))
    (hz : A (b.curl t.v t.w Ω) = 0) : A (t.odd S r E b Ω) = 0 := by
  have eq (i : Fin 2) (x : H) : A (charge S r t.direct i E x) = charge S r t.direct i E (A x) :=
    DFunLike.congr_fun (comm i).eq x
  simp [Channel.odd, ContinuousLinearMap.sum_apply, charge_vacuum r Ω hΩ fix _ _ he, eq, hz]

#print axioms XuGap.D2.fz_current_curl
#print axioms XuGap.D2.charge_bound
#print axioms XuGap.D2.charge_vacuum
#print axioms XuGap.D2.Channel.odd_projection
end Charge

section Vacuum
variable {D : Submodule ℂ H} {S : Superalgebra D} {P : ℝ → Op H}

/-- A2/A3 spectral resolution on a vacuum sector. The commutation
here concerns all states, without a hypothesis about the fields. -/
structure Sector (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (Ω : D) (s : Split H) : Prop where
  ground : S.P 0 Ω = 0
  fixes : ∀ E, 0 < E → P E Ω = (Ω : H)
  comm : ∀ E, 0 < E → ∀ d i,
    Commute s.O (charge S r d i E) ∧ Commute s.N (charge S r d i E)

variable {r : EnergyCut (S.P 0) P} {Ω : D} {s : Split H}

theorem Channel.only_timelike (t : Channel) (a : Sector S r Ω s)
    {E : ℝ} (he : 0 < E) (b : Block H)
    (h : s.O (b.curl t.v t.w Ω) = 0 ∧ s.N (b.curl t.v t.w Ω) = 0) :
    t.odd S r E b Ω = s.T (t.odd S r E b Ω) ∧
    s.O (t.last S r E b Ω) = 0 ∧ s.N (t.last S r E b Ω) = 0 ∧
    t.last S r E b Ω = charge S r (!t.direct) t.outer E (s.T (t.odd S r E b Ω)) := by
  have ho := t.odd_projection r Ω a.ground a.fixes he b s.O
    (fun i => (a.comm E he _ i).1) h.1
  have hn := t.odd_projection r Ω a.ground a.fixes he b s.N
    (fun i => (a.comm E he _ i).2) h.2
  have ht := s.resolve (t.odd S r E b Ω)
  rw [ho, hn, zero_add, zero_add] at ht
  let B := charge S r (!t.direct) t.outer E
  have heq : t.last S r E b Ω = B (t.odd S r E b Ω) := by
    simp [Channel.last, B, charge_vacuum r Ω a.ground a.fixes _ _ he]
  have hc := a.comm E he (!t.direct) t.outer
  rw [heq]
  refine ⟨ht.symm,?_,?_,by rw [ht]⟩
  · change (s.O * B) _ = 0
    rw [hc.1.eq, ContinuousLinearMap.mul_apply, ho, map_zero]
  · change (s.N * B) _ = 0
    rw [hc.2.eq, ContinuousLinearMap.mul_apply, hn, map_zero]

/-- The C-estimate is for a single fixed shell, before the last
charge, and only for strictly timelike output. -/
theorem Channel.strict (t : Channel) (a : Sector S r Ω s) (b : ℝ → Block H)
    (h : ∀ᶠ E in 𝓝[>] (0 : ℝ),
      s.O ((b E).curl t.v t.w Ω) = 0 ∧ s.N ((b E).curl t.v t.w Ω) = 0)
    (timelike : (fun E => s.T (t.odd S r E (b E) Ω)) =o[𝓝[>] (0 : ℝ)]
      (fun E => E^4 * Real.sqrt E)) :
    (fun E => t.last S r E (b E) Ω) =o[𝓝[>] (0 : ℝ)] (fun E => E^5) := by
  refine isLittleO_iff.mpr ?_
  intro ε hε
  filter_upwards [h, self_mem_nhdsWithin, isLittleO_iff.mp timelike (half_pos hε)]
    with E hz he ht
  change 0 < E at he
  rw [(t.only_timelike a he (b E) hz).2.2.2]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ E^4 * Real.sqrt E)] at ht
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ E^5)]
  refine ((charge S r (!t.direct) t.outer E).le_of_opNorm_le
    (charge_bound r _ _ he.le) _).trans ?_
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.sqrt E)).trans ?_
  rw [show 2 * Real.sqrt E * (ε / 2 * (E^4 * Real.sqrt E)) =
    ε * (E^4 * (Real.sqrt E)^2) by ring, Real.sq_sqrt he.le]
  exact le_of_eq (by ring)

#print axioms XuGap.D2.Channel.only_timelike
#print axioms XuGap.D2.Channel.strict
end Vacuum

/-! The support of the outermost cutoff is justified on two finite
translation approximations. The total variation of the coefficients
does not have to stay bounded as the mesh goes to zero. -/

def phase (x : Spacetime) (p : Momentum) :=
  Complex.exp ((↑⟪coordinates.symm x, p⟫_ℝ : ℂ) * Complex.I)

theorem phase_norm (x : Spacetime) (p : Momentum) : ‖phase x p‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_mul (x : Spacetime) (p q : Momentum) :
    phase x p * phase x q = phase x (p + q) := by
  simp only [phase, ← Complex.exp_add, inner_add_right, Complex.ofReal_add, add_mul]

variable [CompleteSpace H]

theorem phase_cont (R : ℝ) (p : Momentum) :
    Continuous (fun x : Spacetime => phase (R • x) p) := by
  have hc : Continuous (fun x : Spacetime => coordinates.symm (R • x)) :=
    coordinates.symm.continuous.comp (continuous_const.smul continuous_id)
  unfold phase
  exact ((Complex.continuous_ofReal.comp (hc.inner continuous_const)).mul
    continuous_const).cexp

omit [CompleteSpace H] in
theorem wave_integrable (p : Momentum) (R : ℝ) (B : Op H) :
    Integrable (fun x => unitCut.f x • (phase (R • x) p • B)) := by
  refine scaled_integrable unitCut.integrable ?_ (M := ‖B‖) ?_
  · exact (phase_cont R p).smul continuous_const
  · intro x
    exact (norm_smul (phase (R • x) p) B).le.trans (by rw [phase_norm, one_mul])

theorem wave_plateau (p : Momentum) (R : ℝ) (B : Op H) (h : ‖R • p‖ ≤ 1) :
    (∫ x, unitCut.f x • (phase (R • x) p • B)) = B := by
  simp_rw [smul_smul]
  rw [integral_smul_const]
  have h₁ : (∫ x, unitCut.f x * phase (R • x) p) = 1 :=
    (transfer_phase p R).trans (multiplier_plateau _ h)
  rw [h₁, one_smul]

/-- Finite spectral simple functions for a translation on a cutoff.
For the right action the sign is already included in p. -/
structure Mesh (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (E : ℝ) where
  count : ℕ
  p : Fin count → Momentum
  B : Fin count → Op H
  band : ∀ j, ‖p j‖ ≤ 2*E

def Mesh.atX {E : ℝ} (u : Mesh H E) (x : Spacetime) : Op H :=
  ∑ i, phase x (u.p i) • u.B i

omit [CompleteSpace H] in
theorem mesh_product {E : ℝ} (u v : Mesh H E) (A : Op H) (x : Spacetime) :
    u.atX x * A * v.atX x =
      ∑ i, ∑ j, phase x (u.p i + v.p j) • (u.B i * A * v.B j) := by
  rw [Mesh.atX, Mesh.atX, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, phase_mul, add_comm (u.p i)]

theorem mesh_plateau {E : ℝ} (he : 0 < E) (u v : Mesh H E) (A : Op H) :
    unitCut.cut (fun x => u.atX x * A * v.atX x) (1/(4*E)) =
    u.atX 0 * A * v.atX 0 := by
  let R := 1/(4*E)
  have bound (i : Fin u.count) (j : Fin v.count) : ‖R • (u.p i + v.p j)‖ ≤ 1 := by
    have hr : 0 ≤ R := by unfold R; positivity
    rw [norm_smul, Real.norm_of_nonneg hr, show R = 1/(4*E) from rfl, one_div,
      inv_mul_le_iff₀ (by positivity : 0 < 4*E)]
    linarith [norm_add_le (u.p i) (v.p j), u.band i, v.band j]
  unfold LowPass.cut
  simp_rw [mesh_product, Finset.smul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    wave_integrable _ _ _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => wave_integrable _ _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [wave_plateau _ _ _ (bound i j)]
  simp [phase]

#print axioms XuGap.D2.phase_cont
#print axioms XuGap.D2.phase_norm
#print axioms XuGap.D2.phase_mul
#print axioms XuGap.D2.wave_integrable
#print axioms XuGap.D2.wave_plateau
#print axioms XuGap.D2.mesh_product
#print axioms XuGap.D2.mesh_plateau


/-- The scalar spectral theorem on both translation factors, on the
band, expressed by contractive finite sums converging in operator norm. -/
structure Resolution (T : Translations H) (E : ℝ) where
  left : ℕ → Mesh H E
  right : ℕ → Mesh H E
  boundL : ∀ n x, ‖(left n).atX x‖ ≤ 1
  boundR : ∀ n x, ‖(right n).atX x‖ ≤ 1
  limitL : ∀ x, Tendsto (fun n => (left n).atX x) atTop (𝓝 (T.L x))
  limitR : ∀ x, Tendsto (fun n => (right n).atX x) atTop (𝓝 (T.R x))

theorem Resolution.plateau {E : ℝ} (he : 0 < E) {T : Translations H}
    (r : Resolution T E) (A : Op H) :
    unitCut.cut (T.orbit A) (shellRadius (4*E) 0) = A := by
  let R := 1/(4*E)
  let F := fun n x => (r.left n).atX x * A * (r.right n).atX x
  have conv (x : Spacetime) : Tendsto (fun n => F n x) atTop (𝓝 (T.orbit A x)) :=
    ((r.limitL x).mul_const A).mul (r.limitR x)
  have c (n : ℕ) : Continuous (fun x : Spacetime => F n (R • x)) := by
    have cm (u : Mesh H E) : Continuous (fun x : Spacetime => u.atX (R • x)) :=
      continuous_finset_sum _ fun i _ => (phase_cont _ _).smul continuous_const
    exact ((cm _).mul continuous_const).mul (cm _)
  have h : Tendsto (fun n => unitCut.cut (F n) R) atTop (𝓝 (unitCut.cut (T.orbit A) R)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun n x => unitCut.f x • F n (R • x))
      (f := fun x => unitCut.f x • T.orbit A (R • x)) (fun x => ‖unitCut.f x‖ * ‖A‖)
      (fun n => (unitCut.cont.smul (c n)).aestronglyMeasurable)
      (unitCut.integrable.norm.mul_const ‖A‖) ?_ ?_
    · intro n
      filter_upwards with x
      rw [show ‖unitCut.f x • F n (R • x)‖ = ‖unitCut.f x‖ * ‖F n (R • x)‖ from
        norm_smul (unitCut.f x) (F n (R • x))]
      exact mul_le_mul_of_nonneg_left
        (block_norm _ _ _ (r.boundL n _) (r.boundR n _)) (norm_nonneg _)
    · filter_upwards with x
      exact (conv (R • x)).const_smul _
  have hx (n : ℕ) : unitCut.cut (F n) R = F n 0 :=
    mesh_plateau he (r.left n) (r.right n) A
  simp_rw [hx] at h
  have hh := tendsto_nhds_unique h (conv 0)
  simpa [shellRadius, R, T.origin] using hh

#print axioms XuGap.D2.Resolution.plateau


section Sum

omit [CompleteSpace H] in
theorem normalized_zero (U : ℝ → H) :
    U =o[𝓝[>] (0 : ℝ)] (fun E => E^5) ↔
    Tendsto (fun E => (E^5)⁻¹ • U E) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [isLittleO_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h (half_pos hε), self_mem_nhdsWithin] with E he hp
    change 0 < E at hp
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (E^5)⁻¹),
      inv_mul_lt_iff₀ (by positivity : 0 < E^5)]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ E^5)] at he
    exact he.trans_lt (by rw [mul_comm (E^5)]; gcongr; linarith)
  · intro h ε hε
    filter_upwards [h ε hε, self_mem_nhdsWithin] with E he hp
    change 0 < E at hp
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (E^5)⁻¹),
      inv_mul_lt_iff₀ (by positivity : 0 < E^5)] at he
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ E^5), mul_comm ε]
    exact he.le

/-- Absolute control is uniform in the shell index. Strictness is not.
The latter is used only at each fixed m in the dominated series. -/
theorem sum_strict (U : ℝ → ℕ → H) (C : ℝ)
    (maj : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ m : ℕ,
      ‖U E m - U E (m+1)‖ ≤ C * E^5 * (1/8:ℝ)^m)
    (hz : ∀ᶠ E in 𝓝[>] (0 : ℝ), Tendsto (U E) atTop (𝓝 0))
    (hs : ∀ m, (fun E => U E m - U E (m+1)) =o[𝓝[>] (0 : ℝ)] (fun E => E^5)) :
    (fun E => U E 0) =o[𝓝[>] (0 : ℝ)] (fun E => E^5) := by
  let f := fun (E : ℝ) (m : ℕ) => (E^5)⁻¹ • (U E m - U E (m+1))
  have hsum : Summable (fun m : ℕ => C * (1/8:ℝ)^m) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).mul_left C
  have hb : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ m : ℕ, ‖f E m‖ ≤ C * (1/8:ℝ)^m := by
    filter_upwards [maj, self_mem_nhdsWithin] with E h he
    change 0 < E at he
    intro m
    unfold f
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ (E^5)⁻¹), inv_mul_le_iff₀ (by positivity : 0 < E^5)]
    exact (h m).trans (le_of_eq (by ring))
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : H)) hsum
    (fun m => (normalized_zero _).mp (hs m)) hb
  rw [tsum_zero] at ht
  apply (normalized_zero _).mpr
  refine ht.congr' ?_
  filter_upwards [hb,hz] with E he h0
  have hn : Summable (fun m => ‖f E m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hsum
  apply HasSum.tsum_eq
  refine (hasSum_iff_tendsto_nat_of_summable_norm hn).mpr ?_
  simp only [f, ← Finset.smul_sum, Finset.sum_range_sub']
  simpa using ((tendsto_const_nhds (x := U E 0)).sub h0).const_smul ((E^5)⁻¹)

omit [CompleteSpace H] in
theorem kill_limit (U : ℕ → H) (A : Op H) (hz : Tendsto U atTop (𝓝 0))
    (h : ∀ m, A (U m - U (m+1)) = 0) : A (U 0) = 0 := by
  have he (m : ℕ) : A (U m) = A (U 0) := by
    induction m with
    | zero => rfl
    | succ m ih => exact (sub_eq_zero.mp ((map_sub A _ _).symm.trans (h m))).symm.trans ih
  have ht : Tendsto (fun m => A (U m)) atTop (𝓝 (A 0)) := (A.continuous.tendsto _).comp hz
  simp_rw [he, map_zero] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

#print axioms XuGap.D2.normalized_zero
#print axioms XuGap.D2.sum_strict
#print axioms XuGap.D2.kill_limit
end Sum

/-- The D1 annuli start at t = E. The larger band 4E will be
used only in the final restriction to the entire compression at E. -/
def low (T : Translations H) (A : Op H) (E : ℝ) (m : ℕ) :=
  unitCut.cut (T.orbit A) (shellRadius E m)

def annulus (T : Translations H) (A : Op H) (E : ℝ) (m : ℕ) :=
  low T A E m - low T A E (m+1)

variable {κ : Type*} [Fintype κ] [Nonempty κ]

omit [CompleteSpace H] in
/-- D1 supplies the tensor derivative presentation and shell inequality.
The zero-transfer limit, low-frequency bound and majorant are derived. -/
theorem band_estimates {E K : ℝ} (he : 0 < E) (hk : 0 ≤ K)
    {T : Translations H} {A : Op H} (grad : κ → ℝ → Op H)
    (b : TensorBand T A (fun j => grad j E) E K) (Ω : H) :
    Tendsto (fun m => low T A E m Ω) atTop (𝓝 0) ∧
    ‖low T A E 0‖ ≤ (8/7*K)*E^5 ∧
    ∀ m, ‖annulus T A E m Ω‖ ≤ (K*‖Ω‖)*E^5*(1/8:ℝ)^m := by
  let c : ShellControl unitCut A (magnitude grad E) E K :=
    TensorBand.control (grad := grad) b
  have hr (m : ℕ) : 0 < shellRadius E m := by unfold shellRadius; positivity
  have hz : Tendsto (low T A E) atTop (𝓝 0) :=
    divergence_vanishes c.terms c.primitive hr (radii_grow he)
  refine ⟨?_, ?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hs := hz.norm.mul_const ‖Ω‖
    rw [norm_zero, zero_mul] at hs
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (low T A E m).le_opNorm Ω) hs
  · have h : ‖low T A E 0‖ ≤ 8/7*(K*E^5)*(1/2:ℝ)^(3*0) :=
      low_interpolation hk he c 0
    exact h.trans (le_of_eq (by ring))
  · intro m
    have ha : ‖annulus T A E m‖ ≤ K*E^5*(1/2:ℝ)^(3*m) :=
      shell_units hk he m (b.shell m)
    refine ((annulus T A E m).le_of_opNorm_le ha Ω).trans ?_
    rw [pow_mul, show (1/2:ℝ)^3 = 1/8 by norm_num]
    exact le_of_eq (by ring)

#print axioms XuGap.D2.band_estimates

def truncated {ι : Type*} (A : ι → ℝ → Op H) (T : ℝ → Translations H)
    (i : ι) (E : ℝ) : Op H := low (T E) (A i E) E 0

section Tensor
variable {X G W : Type*} [MeasurableSpace X] [Group G] [MeasurableSpace G]
  [MulAction G X] [MeasurableSMul₂ G X] [MeasurableMul G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {μ : Measure X} [SigmaFinite μ] {R : G → V ≃L[ℝ] V}
  {J : X → V →L[ℝ] W} {k : X → V →ₗ[ℝ] ℝ}
  {D : Submodule ℂ H} {S : Superalgebra D} {P : ℝ → Op H}
  {r : EnergyCut (S.P 0) P} {Ω : D} {s : Split H}
  {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]

/-- An assembled D1 expansion on the same annulus as the shell bound.
The fixed coefficients perform the real tensor reconstruction, using
both the original variation and its conjugate with reversed transfer. -/
def Reconstruction (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (A : ι → ℝ → Op H) (T : ℝ → Translations H)
    (ch : α → Channel) (c : ι → α → ℂ) (b : α → ℕ → ℝ → Block H) : Prop :=
  ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i m,
    annulus (T E) (A i E) E m =
      ∑ j, c i j • (ch j).last S r E (b j m E)

/-- The strict vacuum display and both null projections on the low-pass part.
All indices, constants, projections and spectral data are fixed before
taking E down to zero. No hypothesis concerns the size of a full band. -/
theorem strict_low
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (cov : Covariant μ R J) (frame : ∀ p, NullFrame R p (k p))
    (sector : Sector S r Ω s)
    (A : ι → ℝ → Op H) (grad : κ → ℝ → Op H) (T : ℝ → Translations H)
    (ch : α → Channel) (c : ι → α → ℂ) (b : α → ℕ → ℝ → Block H)
    (spectral : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ j m, Nonempty (Read μ k J s Ω (b j m E)))
    (timelike : ∀ j m, (fun E => s.T ((ch j).odd S r E (b j m E) Ω))
      =o[𝓝[>] (0 : ℝ)] (fun E => E^4 * Real.sqrt E))
    (d1 : Reconstruction S r A T ch c b)
    (bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i,
      Nonempty (TensorBand (T E) (A i E) (fun j => grad j E) E K)) :
    (∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i, s.O (low (T E) (A i E) E 0 Ω) = 0 ∧ s.N (low (T E) (A i E) E 0 Ω) = 0) ∧
    (∀ i, (fun E => low (T E) (A i E) E 0 Ω) =o[𝓝[>] (0 : ℝ)] (fun E => E^5)) ∧
    magnitude (truncated A T) =O[𝓝[>] (0 : ℝ)] (fun E => E^5) := by
  obtain ⟨K,hk,hb⟩ := bound
  let U := fun i E m => low (T E) (A i E) E m Ω
  have est : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i,
      Tendsto (U i E) atTop (𝓝 0) ∧
      ‖low (T E) (A i E) E 0‖ ≤ (8/7*K)*E^5 ∧
      ∀ m, ‖U i E m - U i E (m+1)‖ ≤ (K*‖(Ω : H)‖)*E^5*(1/8:ℝ)^m := by
    filter_upwards [hb, self_mem_nhdsWithin] with E h he
    intro i
    obtain ⟨w⟩ := h i
    exact band_estimates he hk grad w Ω
  have curl : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ j m,
      s.O ((b j m E).curl (ch j).v (ch j).w Ω) = 0 ∧
      s.N ((b j m E).curl (ch j).v (ch j).w Ω) = 0 := by
    filter_upwards [spectral] with E h
    intro j m
    obtain ⟨a⟩ := h j m
    exact a.curl_projections ν cov frame _ _
  have expand : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i m, U i E m - U i E (m+1) =
      ∑ j, c i j • (ch j).last S r E (b j m E) Ω := by
    unfold Reconstruction at d1
    filter_upwards [d1] with E h
    intro i m
    change annulus (T E) (A i E) E m Ω = _
    rw [h i m, ContinuousLinearMap.sum_apply]
    rfl
  refine ⟨?_,?_,?_⟩
  · filter_upwards [est, curl, expand, self_mem_nhdsWithin] with E h hz heq he
    intro i
    have hp (j : α) (m : ℕ) :=
      ((ch j).only_timelike sector (E := E) he (b j m E) (hz j m)).2
    constructor
    · refine kill_limit (U i E) _ (h i).1 ?_
      intro m
      rw [heq i m, map_sum]
      exact Finset.sum_eq_zero (fun j _ => by rw [map_smul, (hp j m).1, smul_zero])
    · refine kill_limit (U i E) _ (h i).1 ?_
      intro m
      rw [heq i m, map_sum]
      exact Finset.sum_eq_zero (fun j _ => by rw [map_smul, (hp j m).2.1, smul_zero])
  · intro i
    have shell (m : ℕ) : (fun E => U i E m - U i E (m+1))
        =o[𝓝[>] (0 : ℝ)] (fun E => E^5) := by
      have hs (j : α) : (fun E => c i j • (ch j).last S r E (b j m E) Ω)
          =o[𝓝[>] (0 : ℝ)] (fun E => E^5) :=
        ((ch j).strict sector (b j m) (curl.mono fun _ h => h j m)
          (timelike j m)).const_smul_left (c i j)
      exact (IsLittleO.sum (s := Finset.univ) (fun j _ => hs j)).congr'
        (expand.mono fun _ h => (h i m).symm) .rfl
    exact sum_strict (U i) (K*‖(Ω : H)‖) (est.mono fun _ h => (h i).2.2)
      (est.mono fun _ h => (h i).1) shell
  · refine isBigO_iff.mpr ⟨8/7*K,?_⟩
    filter_upwards [est, self_mem_nhdsWithin] with E h he
    change 0 < E at he
    rw [Real.norm_of_nonneg (magnitude_nonneg (truncated A T) E), Real.norm_of_nonneg (by positivity : 0 ≤ E^5)]
    exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ => (h i).2.1

#print axioms XuGap.D2.strict_low

/-- Restrict the upper-band orbit *before* applying the outer cutoff.
Used to keep the D1 hypotheses at their original radii E / 4^m. -/
theorem cutoff_restrict (L U : Translations H) (A B P : Op H)
    (h : ∀ x, L.orbit A x = P * U.orbit B x * P) (R : ℝ) :
    unitCut.cut (L.orbit A) R = P * unitCut.cut (U.orbit B) R * P := by
  let F := fun x => unitCut.f x • U.orbit B (R • x)
  have hi : Integrable F := scaled_integrable unitCut.integrable
    ((U.differentiable B).continuous.comp (continuous_const.smul continuous_id))
    (fun _ => U.bound B _)
  let C : Op H →L[ℂ] Op H :=
    { toFun := fun B => P * B * P
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  have eq : unitCut.cut (L.orbit A) R = ∫ x, C (F x) := by
    apply integral_congr_ae
    filter_upwards with x
    change unitCut.f x • L.orbit A (R • x) = P * (unitCut.f x • U.orbit B (R • x)) * P
    rw [h, mul_smul_comm, smul_mul_assoc]
  rw [eq, C.integral_comp_comm hi]
  rfl

theorem four_tendsto : Tendsto (fun E : ℝ => 4*E) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : Tendsto (fun E : ℝ => E) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.const_mul (4:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with E he
    exact mul_pos (by norm_num : (0:ℝ) < 4) he

#print axioms XuGap.D2.cutoff_restrict
#print axioms XuGap.D2.four_tendsto

/-- Xu D.1, strict vacuum display. Recover the whole compression at E
by projecting the lowpass at 4E. This does not ask D1 or C to supply
shell estimates beyond the energy cutoff of the block being tested. -/
theorem real_tensor
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (cov : Covariant μ R J) (frame : ∀ p, NullFrame R p (k p))
    (sector : Sector S r Ω s)
    (A : ι → ℝ → Op H) (grad : κ → ℝ → Op H) (T : ℝ → Translations H)
    (ch : α → Channel) (c : ι → α → ℂ) (b : α → ℕ → ℝ → Block H)
    (resolution : ∀ᶠ E in 𝓝[>] (0 : ℝ), Nonempty (Resolution (T E) E))
    (nested : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i x, (T E).orbit (A i E) x =
      P E * (T (4*E)).orbit (A i (4*E)) x * P E)
    (joint : ∀ E, 0 < E → Commute s.N (P E) ∧ Commute s.O (P E))
    (spectral : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ j m, Nonempty (Read μ k J s Ω (b j m E)))
    (timelike : ∀ j m, (fun E => s.T ((ch j).odd S r E (b j m E) Ω))
      =o[𝓝[>] (0 : ℝ)] (fun E => E^4 * Real.sqrt E))
    (d1 : Reconstruction S r A T ch c b)
    (bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i,
      Nonempty (TensorBand (T E) (A i E) (fun j => grad j E) E K)) :
    (∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i, s.O (A i E Ω) = 0 ∧ s.N (A i E Ω) = 0) ∧
    (∀ i, (fun E => A i E Ω) =o[𝓝[>] (0 : ℝ)] (fun E => E^5)) ∧
    magnitude A =O[𝓝[>] (0 : ℝ)] (fun E => E^5) := by
  obtain ⟨hz,hs,hb⟩ := strict_low ν cov frame sector A grad T ch c b spectral timelike d1 bound
  have hcomp : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i, A i E =
      P E * truncated A T i (4*E) * P E := by
    filter_upwards [resolution, nested, self_mem_nhdsWithin] with E hr hn he
    intro i
    obtain ⟨res⟩ := hr
    exact (res.plateau he (A i E)).symm.trans
      (cutoff_restrict _ _ _ _ _ (hn i) (shellRadius (4*E) 0))
  have hv : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i, A i E Ω =
      P E (truncated A T i (4*E) Ω) := by
    filter_upwards [hcomp, self_mem_nhdsWithin] with E hc he
    intro i
    rw [hc, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, sector.fixes E he]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hv, four_tendsto.eventually hz, self_mem_nhdsWithin] with E h h0 he
    intro i
    rw [h i]
    change (s.O * P E) _ = 0 ∧ (s.N * P E) _ = 0
    rw [(joint E he).2.eq, (joint E he).1.eq, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply]
    change P E (s.O (low (T (4*E)) (A i (4*E)) (4*E) 0 Ω)) = 0 ∧
      P E (s.N (low (T (4*E)) (A i (4*E)) (4*E) 0 Ω)) = 0
    rw [(h0 i).1, (h0 i).2, map_zero]
    exact ⟨rfl,rfl⟩
  · intro i
    refine isLittleO_iff.mpr ?_
    intro ε hε
    have hx := four_tendsto.eventually (isLittleO_iff.mp (hs i)
      (show 0 < ε / 4^5 by positivity))
    filter_upwards [hv, hx, self_mem_nhdsWithin] with E h he hp
    change 0 < E at hp
    rw [h i]
    have hu := (P E).le_of_opNorm_le (r.contract E hp.le) (truncated A T i (4*E) Ω)
    rw [one_mul] at hu
    refine (hu.trans he).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (4*E)^5),
      Real.norm_of_nonneg (by positivity : 0 ≤ E^5)]
    exact le_of_eq (by ring)
  · obtain ⟨C,hC⟩ := isBigO_iff.mp hb
    refine isBigO_iff.mpr ⟨C*4^5,?_⟩
    filter_upwards [hcomp, four_tendsto.eventually hC, self_mem_nhdsWithin] with E h hx he
    change 0 < E at he
    rw [Real.norm_of_nonneg (magnitude_nonneg A E), Real.norm_of_nonneg (by positivity : 0 ≤ E^5)]
    rw [Real.norm_of_nonneg (magnitude_nonneg (truncated A T) (4*E)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (4*E)^5)] at hx
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
    intro i _
    change ‖A i E‖ ≤ _
    rw [h i]
    refine (block_norm _ _ _ (r.contract E he.le) (r.contract E he.le)).trans ?_
    exact ((le_magnitude _ _ i).trans hx).trans (le_of_eq (by ring))

#print axioms XuGap.D2.real_tensor
end Tensor

/-! One may supply the null-frame data just at a reference momentum.
The coordinates for this lemma are light-front coordinates. -/
section Orbit
variable {X G : Type*} [Group G] [MulAction G X]
  {R : G → V ≃L[ℝ] V} {k : X → V →ₗ[ℝ] ℝ}

/-- Only two group elements at one reference momentum are needed.
The group/representation premises here are independent of all fields,
measures, and projections. -/
theorem frames_from_one (p₀ : X)
    (transitive : ∀ p : X, ∃ g : G, g • p₀ = p)
    (comp : ∀ g n v, R (g * n) v = R n (R g v))
    (dual : ∀ (g : G) v, k (g • p₀) v = k p₀ (R g v))
    (base : NullFrame R p₀ (k p₀)) (p : X) : Nonempty (NullFrame R p (k p)) := by
  obtain ⟨g,rfl⟩ := transitive p
  have one (v : V) : R 1 v = v := by
    apply (R 1).injective
    rw [← comp, one_mul]
  have inv (v : V) : R g⁻¹ (R g v) = v := by rw [← comp, mul_inv_cancel, one]
  refine ⟨⟨R g⁻¹ base.e, R g⁻¹ base.x, R g⁻¹ base.y, R g⁻¹ base.q, ?_, ?_⟩⟩
  · intro v
    obtain ⟨a,b,c,h⟩ := base.span (R g v)
    refine ⟨a,b,c,?_⟩
    simpa only [inv, map_add, map_smul, dual] using congrArg (R g⁻¹) h
  · intro u hu
    obtain ⟨v,hv,rfl⟩ : ∃ v : V, (v = base.x ∨ v = base.y) ∧ u = R g⁻¹ v := by
      rcases hu with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    obtain ⟨n,hn,he,hv,hq⟩ := base.shear v hv
    have act (z : V) : R (g * n * g⁻¹) (R g⁻¹ z) = R g⁻¹ (R n z) := by
      rw [comp, comp, ← comp g⁻¹ g, inv_mul_cancel, one]
    refine ⟨g * n * g⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [mul_smul, inv_smul_smul, mul_smul, hn]
    · rw [act, he]
    · rw [act, hv, map_add]
    · rw [act, hq, map_add, map_add, map_smul]

def basisVec (i : Fin 4) : V := Pi.single i 1

/-- At the standard ray in adapted coordinates k(v) = v₃, use just
the indicated columns of the two unit null rotations. -/
theorem reference_frame (p₀ : X) (base : ∀ v, k p₀ v = v 3)
    (rot : ∀ i : Fin 4, i = 1 ∨ i = 2 → ∃ n : G, n • p₀ = p₀ ∧
      R n (basisVec 0) = basisVec 0 ∧
      R n (basisVec i) = basisVec i + basisVec 0 ∧
      R n (basisVec 3) = basisVec 3 + basisVec i + (1/2:ℝ) • basisVec 0) :
    Nonempty (NullFrame R p₀ (k p₀)) := by
  refine ⟨⟨basisVec 0, basisVec 1, basisVec 2, basisVec 3, ?_, ?_⟩⟩
  · intro v
    refine ⟨v 0, v 1, v 2, ?_⟩
    ext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl | rfl <;> simp [basisVec, Pi.single_apply, base]
  · intro u hu
    rcases hu with rfl | rfl
    · exact rot 1 (Or.inl rfl)
    · exact rot 2 (Or.inr rfl)

#print axioms XuGap.D2.frames_from_one
#print axioms XuGap.D2.reference_frame
end Orbit

/-! D1 may alternatively supply just a Hermitian part. Compute its
conjugate contribution instead of assuming the second expansion.
The scalar 1/2 of the Hermitian part is included in the coefficients. -/
section Adjoint
variable {D : Submodule ℂ H} {S : Superalgebra D} {P : ℝ → Op H}
  {ι α : Type*} [Fintype α]

def reflectDir (v : Dir) : Dir := (v.1,-v.2)

def Block.reverse (b : Block H) : Block H where
  M := fun v => star (b.M (reflectDir v))
  U := fun v => star (b.U (reflectDir v))

def Channel.conjugate (t : Channel) : Channel where
  direct := !t.direct
  outer := t.outer
  inner := fun i => star (t.inner i)
  v := reflectDir t.v
  w := reflectDir t.w

theorem charge_star (r : EnergyCut (S.P 0) P) (d : Bool) (i : Fin 2) (E : ℝ) :
    star (charge S r d i E) = charge S r (!d) i E := by
  unfold charge
  by_cases he : 0 ≤ E
  · have eq : star (S.cutQ r he i) = S.cutBar r he i := S.cut_adjoint r he i
    cases d <;> simp [he, ← eq]
  · simp [he]

theorem Block.curl_star (b : Block H) (v w : Dir) :
    star (b.curl v w) = -b.reverse.curl (reflectDir v) (reflectDir w) := by
  simp only [Block.curl, Block.reverse, reflectDir, neg_neg, star_sub, star_mul]
  abel

theorem Channel.odd_star (t : Channel) (r : EnergyCut (S.P 0) P) (E : ℝ) (b : Block H) :
    star (t.odd S r E b) = t.conjugate.odd S r E b.reverse := by
  simp only [Channel.odd, Channel.conjugate, star_sum, star_smul, star_sub, star_mul,
    charge_star, Block.curl_star, neg_mul, mul_neg, neg_sub_neg]

theorem Channel.last_star (t : Channel) (r : EnergyCut (S.P 0) P) (E : ℝ) (b : Block H) :
    star (t.last S r E b) = t.conjugate.last S r E b.reverse := by
  simp only [Channel.last, star_add, star_mul, charge_star, Channel.odd_star]
  rw [add_comm]
  rfl

def chiral (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (ch : α → Channel) (c : ι → α → ℂ) (b : α → ℕ → ℝ → Block H)
    (i : ι) (m : ℕ) (E : ℝ) : Op H := ∑ j, c i j • (ch j).last S r E (b j m E)

theorem reconstruction_of_real_part (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (A : ι → ℝ → Op H) (T : ℝ → Translations H)
    (ch : α → Channel) (c : ι → α → ℂ) (b : α → ℕ → ℝ → Block H)
    (part : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i m, annulus (T E) (A i E) E m =
      chiral S r ch c b i m E + star (chiral S r ch c b i m E)) :
    Reconstruction S r A T (Sum.elim ch (fun j => (ch j).conjugate))
      (fun i => Sum.elim (c i) (fun j => star (c i j)))
      (Sum.elim b (fun j m E => (b j m E).reverse)) := by
  unfold Reconstruction
  filter_upwards [part] with E h
  intro i m
  rw [h, Fintype.sum_sum_type]
  simp only [chiral, star_sum, star_smul, Channel.last_star, Sum.elim_inl, Sum.elim_inr]

#print axioms XuGap.D2.charge_star
#print axioms XuGap.D2.Block.curl_star
#print axioms XuGap.D2.Channel.odd_star
#print axioms XuGap.D2.Channel.last_star
#print axioms XuGap.D2.reconstruction_of_real_part
end Adjoint

end XuGap.D2

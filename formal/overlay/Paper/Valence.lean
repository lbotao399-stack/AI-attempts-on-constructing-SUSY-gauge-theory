import Paper.LowModes

/-! # A mass in the measured gluino inverse

The gauge integral, its support and the physical source polynomial
are unchanged. Both bounds allow massless zero modes. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section

section
variable {n : Type} [Fintype n]

/-- Integrate the distribution function of the inverse eigenvalues,
stopping the constant error at the actual norm bound. -/
theorem tail_layers (v : n → ℝ) {a b c L : ℝ} (ap : 0 < a) (bp : 0 ≤ b)
    (cp : 0 ≤ c) (lp : 0 ≤ L) (q : ∀ i, v i ≤ L)
    (h : ∀ r : ℝ, a < r → (Fintype.card {i // r ≤ v i} : ℝ) ≤ c/r^2+b) :
    ∑ i, max (v i-a) 0 ≤ c/a+b*L := by
  let f := fun i => (Set.Ioc a (v i)).indicator (fun _ => (1:ℝ))
  let g := (Set.Ioi a).indicator (fun r : ℝ => c * r^(-2:ℝ))
  let z := (Set.Ioc 0 L).indicator (fun _ : ℝ => b)
  have e (i) : Integrable (f i) :=
    continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  have t : Integrable g :=
    IntegrableOn.integrable_indicator
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ap).const_mul c)
      measurableSet_Ioi
  have w : Integrable z :=
    continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  have y (r : ℝ) : ∑ i, f i r ≤ g r + z r := by
    by_cases k : a < r
    · have pr := ap.trans k
      have s : g r = c/r^2 := by
        rw [show g r = _ from Set.indicator_of_mem (show r ∈ Set.Ioi a from k) _,
          Real.rpow_neg pr.le,Real.rpow_two,div_eq_mul_inv]
      rw [s]
      by_cases j : r ≤ L
      · have hr := h r k
        rw [Fintype.card_subtype] at hr
        simpa only [f,z,Set.indicator_apply,Set.mem_Ioc,pr,j,and_self,ite_true,
          k,true_and,Finset.sum_boole] using hr
      have u (i) : ¬r ≤ v i := not_le.mpr ((q i).trans_lt (not_le.mp j))
      simp only [f,z,Set.indicator_apply,Set.mem_Ioc,u,j,and_false,ite_false,
        Finset.sum_const_zero,add_zero]
      positivity
    have t' : 0 ≤ z r := by unfold z; rw [Set.indicator_apply]; split <;> positivity
    simpa [f,g,Set.indicator_apply,k] using t'
  have d := integral_mono (integrable_finsetSum Finset.univ (fun i _ => e i)) (t.add w) y
  change (∫ r, ∑ i, f i r) ≤ ∫ r, g r + z r at d
  rw [integral_finsetSum _ (fun i _ => e i),integral_add t w] at d
  have i (j) : (∫ r, f j r) = max (v j-a) 0 := by
    simp [f,integral_indicator measurableSet_Ioc,Real.volume_real_Ioc]
  have j : (∫ r, g r) = c/a := by
    unfold g
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ap]
    norm_num [Real.rpow_neg_one,div_eq_mul_inv]
  have k : (∫ r, z r) = b*L := by
    simp [z,integral_indicator measurableSet_Ioc,Real.volume_real_Ioc,
      max_eq_left lp,mul_comm]
  simpa only [i,j,k] using d

theorem inverse_tail (d : n → ℝ) (p : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    {b m a : ℝ} (mp : 0 < m^2) (mq : m^2 ≤ 1) (ap : 0 < a)
    (h : ∀ s : ℝ, (Fintype.card {i // d i ≤ s^2} : ℝ) ≤
      (Fintype.card n:ℝ)*(72*(15*s^2+b)^2)) :
    ∑ i, max ((m^2+(1-m^2)*d i)⁻¹-a) 0 ≤
      (Fintype.card n:ℝ)*(32400/a + 144*b^2/m^2) := by
  let z := fun i => m^2+(1-m^2)*d i
  have lo (i) : m^2 ≤ z i := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr mq) (p i).1)
  have le (i) : d i ≤ z i := by
    dsimp only [z]
    nlinarith only [mul_nonneg mp.le (sub_nonneg.mpr (p i).2)]
  let k := (Fintype.card n:ℝ)
  have kp : 0 ≤ k := Nat.cast_nonneg _
  have bound (r : ℝ) (hr : a < r) :
      (Fintype.card {i // r ≤ (z i)⁻¹} : ℝ) ≤ k*32400/r^2+k*(144*b^2) := by
    have rp := ap.trans hr
    have t (i) (q : r ≤ (z i)⁻¹) : d i ≤ Real.sqrt r⁻¹ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact (le i).trans ((le_inv_comm₀ rp (mp.trans_le (lo i))).mp q)
    have c := Fintype.card_le_of_injective (fun i : {i // r ≤ (z i)⁻¹} =>
      (⟨i.1,t _ i.2⟩ : {i // d i ≤ Real.sqrt r⁻¹ ^ 2}))
      (fun _ _ s => Subtype.ext (congrArg (fun x : {i // d i ≤ Real.sqrt r⁻¹ ^ 2} => x.val) s))
    refine (Nat.cast_le.mpr c).trans ((h _).trans ?_)
    rw [Real.sq_sqrt (by positivity)]
    change k*_ ≤ _
    rw [mul_div_assoc,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ kp
    rw [div_eq_mul_inv,← inv_pow]
    nlinarith only [sq_nonneg (15*r⁻¹-b)]
  have w := tail_layers (fun i => (z i)⁻¹) ap (by positivity : 0 ≤ k*(144*b^2))
    (by positivity : 0 ≤ k*32400) (by positivity : 0 ≤ (m^2)⁻¹)
    (fun i => (inv_le_inv₀ (mp.trans_le (lo i)) mp).mpr (lo i)) bound
  exact w.trans_eq (by dsimp [k]; ring)

theorem inverse_sum (d : n → ℝ) (p : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    {b m : ℝ} (mp : 0 < m^2) (mq : m^2 ≤ 1)
    (h : ∀ s : ℝ, (Fintype.card {i // d i ≤ s^2} : ℝ) ≤
      (Fintype.card n:ℝ)*(72*(15*s^2+b)^2)) :
    ∑ i, (m^2+(1-m^2)*d i)⁻¹ ≤
      (Fintype.card n:ℝ)*(360 + 144*b^2/m^2) := by
  have w := inverse_tail d p mp mq (by norm_num : (0:ℝ) < 180) h
  have q (x : ℝ) : x ≤ 180 + max (x-180) 0 := by linarith [le_max_left (x-180) 0]
  refine (Finset.sum_le_sum (fun i _ => q ((m^2+(1-m^2)*d i)⁻¹))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (add_le_add le_rfl w).trans_eq (by ring)
end

section
variable {N : ℕ+}

theorem inverse_trace {n : Type} [Fintype n] [DecidableEq n] {A : Op n}
    (V : UNI n) (d : n → ℝ) (h : A = spectral V d) (p : ∀ i, 0 < d i) :
    A * A⁻¹ = 1 ∧ (trace A⁻¹).re = ∑ i, (d i)⁻¹ := by
  have a : A * spectral V (fun i => (d i)⁻¹) = 1 := by
    rw [h,spectral_mul,← spectral_one V]
    congr 1
    funext i
    exact mul_inv_cancel₀ (p i).ne'
  rw [Matrix.inv_eq_right_inv a]
  refine ⟨a,?_⟩
  rw [spectral,twist_formula,trace_mul_comm,← Matrix.mul_assoc,
    show star V.val * V.val=1 from V.property.1,Matrix.one_mul,trace_diagonal,
    Complex.re_sum]
  simp

theorem massive_square (cut : Lattice N) (U : GaugeField N) (h : Regular U) (m : ℝ) :
    star (massive cut U m) * massive cut U m =
      m^2 • (1:FieldOp N) + (1-m^2) • (star (overlap cut U) * overlap cut U) := by
  have q := band adjointHom U cut (plaq_regular U h)
  have b := overlap_real (YM.CF.Lat.frame adjointHom U cut) q
  rw [overlap_is cut U h] at b
  rw [massive]
  simp only [star_add,star_smul,star_trivial,star_one,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  linear_combination (norm:=module) (m*(1-m)) • b

theorem overlap_interval (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (V : UNI (Component N)) (d : Component N → ℝ)
    (a : star (overlap cut U)*overlap cut U=spectral V d) :
    ∀ i, d i ∈ Set.Icc (0:ℝ) 1 := by
  have q := band adjointHom U cut (plaq_regular U h)
  have b := overlap_real (YM.CF.Lat.frame adjointHom U cut) q
  rw [overlap_is cut U h,two_smul] at b
  have r := star_mul_self_nonneg (1-overlap cut U)
  have s : 0 ≤ 1-star (overlap cut U)*overlap cut U := by
    simp only [star_sub,star_one,sub_mul,mul_sub,one_mul,mul_one] at r
    exact r.trans_eq (by linear_combination (norm:=module) -b)
  have t := star_mul_self_nonneg (overlap cut U)
  rw [a,← spectral_zero V,spectral_le] at t
  rw [sub_nonneg,a,← spectral_one V,spectral_le] at s
  exact fun i => ⟨t i,s i⟩

theorem trace_control (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    {m b : ℝ} (mp : 0 < m^2) (mq : m^2 ≤ 1)
    (f : ∀ s, fraction (overlap cut U) s ≤ 72*(15*s^2+b)^2) :
    let A := star (massive cut U m) * massive cut U m
    A * A⁻¹ = 1 ∧ (trace A⁻¹).re / (12*N.val^4) ≤ 360 + 144*b^2/m^2 := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  let y := isHermitian_conjTranspose_mul_self (overlap cut U)
  let d := y.eigenvalues
  let V := y.eigenvectorUnitary
  have e : star (overlap cut U)*overlap cut U=spectral V d := y.spectral_theorem
  have z := overlap_interval cut U h V d e
  have t : star (massive cut U m)*massive cut U m =
      spectral V (fun i => m^2+(1-m^2)*d i) := by
    rw [massive_square cut U h,e,← spectral_one V,spectral_smul,spectral_smul,spectral_add]
    congr 1
    funext i
    simp
  have w (i) : 0 < m^2 + (1-m^2)*d i :=
    add_pos_of_pos_of_nonneg mp (mul_nonneg (sub_nonneg.mpr mq) (z i).1)
  obtain ⟨a,r⟩ := inverse_trace V _ t w
  refine ⟨a,?_⟩
  have c : (Fintype.card (Component N) : ℝ) = 12*N.val^4 := by
    simp [Component,Lattice,ZMod.card]
    ring
  rw [r,div_le_iff₀ (by positivity),mul_comm,← c]
  refine inverse_sum d z mp mq ?_
  intro s
  rw [c,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (f s)

/-- For the smooth regulator the curvature stays inside the finite
gauge integral. The mass is inserted only in the measured operator. -/
theorem smooth_trace (cut : Lattice N) (U : GaugeField (N*2))
    {β m : ℝ} {c : SU2 → ℝ} (hc : IsCutoff c) (p : U ∈ tsupport (wilsonWeight β c))
    (mp : 0 < m^2) (mq : m^2 ≤ 1) :
    let A := star (massive cut (fermionLinks U) m) * massive cut (fermionLinks U) m
    A * A⁻¹ = 1 ∧ (trace A⁻¹).re / (12*N.val^4) ≤
      360 + 144*(1/(N.val:ℝ)^2+240*Real.sqrt (Readings.curvatureSum U/N.val^4))^2/m^2 := by
  refine trace_control cut _ (fun x i j hij =>
    (Wilson.support_plaquettes hc p x i j hij).trans (by norm_num)) mp mq ?_
  intro s
  rw [← add_assoc]
  exact smooth_count cut U s hc p

theorem sharp_trace (cut : Lattice N) (U : GaugeField (N*2)) {m t : ℝ}
    (a : 0 ≤ t) (b : t ≤ 1/1000) (p : U ∈ Occupied.hardSet _ t)
    (mp : 0 < m^2) (mq : m^2 ≤ 1) :
    let A := star (massive cut (fermionLinks U) m) * massive cut (fermionLinks U) m
    A * A⁻¹ = 1 ∧ (trace A⁻¹).re / (12*N.val^4) ≤
      360 + 144*(1/(N.val:ℝ)^2+480*t)^2/m^2 := by
  have r : Regular (fermionLinks U) := by
    intro x i j h
    have q := adjoint_near (plaquette (fermionLinks U) x i j)
    change _ ≤ 2*size _ at q
    linarith only [q,b,loop_size U ((Occupied.hard_condition U t).mp p) x h]
  refine trace_control cut _ r mp mq ?_
  intro s
  rw [← add_assoc]
  exact sharp_count cut U s a b p
end

end
end Paper.LowModes

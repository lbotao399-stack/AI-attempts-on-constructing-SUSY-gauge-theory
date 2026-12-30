import Paper.Target

/-! # A subsequence test for the two clauses of interaction

A single logarithmic asymptotic along a sequence of scales suffices if
the positive spectral measure gives the comparison in paper/interaction.md.
A finite family of smeared two- and four-point limits suffices for the
second clause. This file does not assert any of these scaling estimates
for a limit of lattice measures. -/

namespace Paper.Interaction
open Filter
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

/-- The test function of the target, with no Jacobian factor. -/
def scaled (f : 𝓢(Space,ℂ)) (s : ℝ) : 𝓢(Space,ℂ) :=
  if h : s ≠ 0 then SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ Space s h).toContinuousLinearEquiv.symm f else 0

theorem scaled_apply (f : 𝓢(Space,ℂ)) (s : ℝ) (hs : 0 < s) (x : Space) :
    scaled f s (s • x) = f x := by
  rw [scaled,dif_pos hs.ne']
  let L := (LinearEquiv.smulOfNeZero ℝ Space s hs.ne').toContinuousLinearEquiv
  change f (L.symm (L x)) = f x
  rw [L.symm_apply_apply]

private lemma factor {d : ℝ} (hd : 2 < d) :
    Tendsto (fun s : ℝ => s ^ (d-2) * (Real.log s)^2) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (show 0 < (d-2)/2 by linarith)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [mul_pow,pow_two (s^((d-2)/2)),← Real.rpow_add hs,add_halves,mul_comm]

private lemma inverse_factor {d : ℝ} (hd : d ≤ 2) :
    Tendsto (fun s : ℝ => s ^ (2-d) * (Real.log s)⁻¹^2) (𝓝[>] 0) (𝓝 0) := by
  have a := (Real.continuousAt_rpow_const 0 (2-d) (.inr (by linarith))).continuousWithinAt
    (s:=Set.Ioi 0)
  have b := Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot.pow 2
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,Pi.inv_apply] using a.tendsto.mul b

/-- The two logarithms exclude a finite nonzero power limit even on the
given subsequence. At powers above two they exclude any finite limit. -/
theorem log_power {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0))
    {v : ℕ → ℂ} {A z : ℂ} {d : ℝ} (ne : A ≠ 0)
    (h : Tendsto (fun i => ((s i ^ (-2:ℝ) * (Real.log (s i))^2 : ℝ) : ℂ) * v i)
      atTop (𝓝 A))
    (limit : Tendsto (fun i => (s i ^ (-d) : ℝ) * v i) atTop (𝓝 z)) :
    z = 0 := by
  rcases lt_or_ge 2 d with hd|hd
  · have t := ((factor hd).comp hs).ofReal.mul limit
    rw [Complex.ofReal_zero,zero_mul] at t
    exfalso
    apply ne
    refine tendsto_nhds_unique h (t.congr' ?_)
    filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2] with i hi
    change 0 < s i at hi
    dsimp only [Function.comp_apply]
    rw [← mul_assoc,← Complex.ofReal_mul]
    congr 2
    rw [mul_right_comm,← Real.rpow_add hi,show d-2 + -d = -2 by ring]
  · have t := ((inverse_factor hd).comp hs).ofReal.mul h
    rw [Complex.ofReal_zero,zero_mul] at t
    refine tendsto_nhds_unique limit (t.congr' ?_)
    filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2,
      (tendsto_nhds_of_tendsto_nhdsWithin hs).eventually (gt_mem_nhds zero_lt_one)] with i hi h1
    change 0 < s i at hi
    have n := (Real.log_neg hi h1).ne
    dsimp only [Function.comp_apply]
    rw [← mul_assoc,← Complex.ofReal_mul]
    congr 2
    rw [mul_mul_mul_comm,← Real.rpow_add hi,show 2-d + -2 = -d by ring,
      ← mul_pow,inv_mul_cancel₀ n,one_pow,mul_one]


variable {T : QuantumTheory} (Ω : T.domain)

/-- The first clause of the target. The comparison is the compact cap
and tail estimate for a positive spectral measure. It is imposed only
along the sequence used for the one logarithmic limit. -/
theorem no_power {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0))
    (F G : 𝓢(Space,ℂ)) {A : ℂ} (ne : A ≠ 0)
    (log : Tendsto (fun i => ((s i ^ (-2:ℝ) * (Real.log (s i))^2 : ℝ) : ℂ) *
      T.twoPoint Ω (scaled F (s i)) (scaled G (s i))) atTop (𝓝 A))
    (compare : ∀ f g : 𝓢(Space,ℂ), ∃ u v w z : 𝓢(Space,ℂ), ∀ ε : ℝ, 0 < ε →
      ∃ t C : ℝ, 0 < t ∧ ∀ᶠ i in atTop,
        ‖T.twoPoint Ω (scaled f (t*s i)) (scaled g (t*s i))‖ ≤
        C * ‖T.twoPoint Ω (scaled F (s i)) (scaled G (s i))‖ +
        ε * (‖T.twoPoint Ω (scaled u (t*s i)) (scaled v (t*s i))‖ +
          ‖T.twoPoint Ω (scaled w (t*s i)) (scaled z (t*s i))‖)) :
    (∃ f g, T.twoPoint Ω f g ≠ 0) ∧
    (¬ ∃ (d : ℝ) (L : 𝓢(Space,ℂ) → 𝓢(Space,ℂ) → ℂ), (∃ f g, L f g ≠ 0) ∧
      ∀ (f g : 𝓢(Space,ℂ)) (f' g' : ℝ → 𝓢(Space,ℂ)),
        (∀ s > 0, ∀ x, f' s (s • x) = f x) → (∀ s > 0, ∀ x, g' s (s • x) = g x) →
        Tendsto (fun s => (s ^ (-d) : ℝ) * T.twoPoint Ω (f' s) (g' s)) (𝓝[>] 0) (𝓝 (L f g))) := by
  constructor
  · by_contra! h
    simp only [h,mul_zero] at log
    exact ne (tendsto_nhds_unique log tendsto_const_nhds)
  rintro ⟨d,L,⟨f,g,nz⟩,limit⟩
  have entry (a b : 𝓢(Space,ℂ)) := limit a b (scaled a) (scaled b) (scaled_apply a) (scaled_apply b)
  have zero := log_power hs ne log ((entry F G).comp hs)
  have pos := (tendsto_nhdsWithin_iff.mp hs).2
  have lim (a b : 𝓢(Space,ℂ)) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0)) :
      Tendsto (fun i => r i ^ (-d) * ‖T.twoPoint Ω (scaled a (r i)) (scaled b (r i))‖)
        atTop (𝓝 ‖L a b‖) := by
    refine ((entry a b).comp hr).norm.congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp hr).2] with i hi
    simp only [Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (show 0 < r i from hi) (-d))]
  obtain ⟨u,v,w,z,h⟩ := compare f g
  let ε := ‖L f g‖ / (‖L u v‖ + ‖L w z‖ + 1)
  have e : 0 < ε := by unfold ε; have := norm_pos_iff.mpr nz; positivity
  obtain ⟨t,C,ht,bound⟩ := h ε e
  have shift : Tendsto (fun i => t*s i) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs).const_mul t,
      pos.mono fun _ hi => mul_pos ht hi⟩
  have val : ‖L f g‖ ≤ (C * t ^ (-d)) * ‖L F G‖ + ε * (‖L u v‖ + ‖L w z‖) := by
    refine le_of_tendsto_of_tendsto (lim f g _ shift)
      (((lim F G s hs).const_mul (C*t^(-d))).add
        (((lim u v _ shift).add (lim w z _ shift)).const_mul ε)) ?_
    filter_upwards [pos,bound] with i hi bi
    change 0 < s i at hi
    have m := mul_le_mul_of_nonneg_left bi (Real.rpow_pos_of_pos (mul_pos ht hi) (-d)).le
    rw [Real.mul_rpow ht.le hi.le] at m
    rw [Real.mul_rpow ht.le hi.le]
    exact m.trans (le_of_eq (by ring))
  rw [zero,norm_zero,mul_zero,zero_add] at val
  have q : ε * (‖L u v‖ + ‖L w z‖ + 1) = ‖L f g‖ := div_mul_cancel₀ _ (by positivity)
  linarith


private def residual (A B C D : Module.End ℂ T.domain) : ℂ :=
  ⟪(Ω:T.H), (A (B (C (D Ω))) : T.H)⟫_ℂ -
  (⟪(Ω:T.H), (A (B Ω) : T.H)⟫_ℂ * ⟪(Ω:T.H), (C (D Ω) : T.H)⟫_ℂ -
   ⟪(Ω:T.H), (A (C Ω) : T.H)⟫_ℂ * ⟪(Ω:T.H), (B (D Ω) : T.H)⟫_ℂ +
   ⟪(Ω:T.H), (A (D Ω) : T.H)⟫_ℂ * ⟪(Ω:T.H), (B (C Ω) : T.H)⟫_ℂ)

variable {ι : Type} [Fintype ι]

private lemma residual_sums (A B C D : ι → Module.End ℂ T.domain) :
    residual Ω (∑ i, A i) (∑ i, B i) (∑ i, C i) (∑ i, D i) =
      ∑ i, ∑ j, ∑ k, ∑ l, residual Ω (A i) (B j) (C k) (D l) := by
  have first (b c d : Module.End ℂ T.domain) :
      residual Ω (∑ i, A i) b c d = ∑ i, residual Ω (A i) b c d := by
    simp only [residual,LinearMap.sum_apply,Submodule.coe_sum,inner_sum,
      Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have second (a c d : Module.End ℂ T.domain) :
      residual Ω a (∑ i, B i) c d = ∑ i, residual Ω a (B i) c d := by
    simp only [residual,LinearMap.sum_apply,map_sum,Submodule.coe_sum,inner_sum,
      Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have third (a b d : Module.End ℂ T.domain) :
      residual Ω a b (∑ i, C i) d = ∑ i, residual Ω a b (C i) d := by
    simp only [residual,LinearMap.sum_apply,map_sum,Submodule.coe_sum,inner_sum,
      Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have last (a b c : Module.End ℂ T.domain) :
      residual Ω a b c (∑ i, D i) = ∑ i, residual Ω a b c (D i) := by
    simp only [residual,LinearMap.sum_apply,map_sum,Submodule.coe_sum,inner_sum,
      Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [first,second,third,last]

/-- If the Wick identity were valid for every tuple of basis fields, it
would survive arbitrary finite changes of coordinates at each of the
four legs, even if the coefficients depend on the scale. -/
private lemma mixed_zero
    (wick : ∀ (l : Fin 4 → Field) (f : Fin 4 → 𝓢(Space,ℂ)), (∀ j, (l j).fermionic) →
      let v := fun s : List (Fin 4) => ⟪(Ω:T.H), T.word (s.map fun j => (l j,f j)) Ω⟫_ℂ
      v [0,1,2,3] = v [0,1] * v [2,3] - v [0,2] * v [1,3] + v [0,3] * v [1,2])
    (l : Fin 4 → ι → Field) (f : Fin 4 → ι → 𝓢(Space,ℂ)) (z : Fin 4 → ι → ℂ)
    (odd : ∀ j i, (l j i).fermionic) :
    let a := fun j => ∑ i, z j i • T.field (l j i) (f j i)
    residual Ω (a 0) (a 1) (a 2) (a 3) = 0 := by
  intro a
  unfold a
  rw [residual_sums]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => ?_
  let b : Fin 4 → ι := ![i,j,k,m]
  have eq := wick (fun r => l r (b r)) (fun r => f r (b r)) (fun r => odd r (b r))
  have g : residual Ω (T.field (l 0 i) (f 0 i)) (T.field (l 1 j) (f 1 j))
      (T.field (l 2 k) (f 2 k)) (T.field (l 3 m) (f 3 m)) = 0 := sub_eq_zero.mpr eq
  refine Eq.trans ?_ (show z 0 i * z 1 j * z 2 k * z 3 m *
    residual Ω (T.field (l 0 i) (f 0 i)) (T.field (l 1 j) (f 1 j))
      (T.field (l 2 k) (f 2 k)) (T.field (l 3 m) (f 3 m)) = 0 by rw [g,mul_zero])
  simp only [residual,LinearMap.smul_apply,map_smul,Submodule.coe_smul_of_tower,inner_smul_right]
  ring


/-- The exact interaction predicate from the target. Each two-point
limit uses the same two legs as in the four-point limit. No inverse
matrix bound or change of order of limits occurs in the proof. -/
theorem criterion (vac : (Ω:T.H) = T.vacuum)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0))
    (F G : 𝓢(Space,ℂ)) {A : ℂ} (ne : A ≠ 0)
    (log : Tendsto (fun i => ((s i ^ (-2:ℝ) * (Real.log (s i))^2 : ℝ) : ℂ) *
      T.twoPoint Ω (scaled F (s i)) (scaled G (s i))) atTop (𝓝 A))
    (compare : ∀ f g : 𝓢(Space,ℂ), ∃ u v w z : 𝓢(Space,ℂ), ∀ ε : ℝ, 0 < ε →
      ∃ t C : ℝ, 0 < t ∧ ∀ᶠ i in atTop,
        ‖T.twoPoint Ω (scaled f (t*s i)) (scaled g (t*s i))‖ ≤
        C * ‖T.twoPoint Ω (scaled F (s i)) (scaled G (s i))‖ +
        ε * (‖T.twoPoint Ω (scaled u (t*s i)) (scaled v (t*s i))‖ +
          ‖T.twoPoint Ω (scaled w (t*s i)) (scaled z (t*s i))‖))
    (l : ℕ → Fin 4 → ι → Field) (f : ℕ → Fin 4 → ι → 𝓢(Space,ℂ))
    (z : ℕ → Fin 4 → ι → ℂ) (odd : ∀ n j i, (l n j i).fermionic)
    (p : Fin 4 → Fin 4 → ℂ) (q : ℂ)
    (limits :
      let a := fun n j => ∑ i, z n j i • T.field (l n j i) (f n j i)
      (∀ i j, i < j → Tendsto (fun n => ⟪(Ω:T.H), (a n i (a n j Ω) : T.H)⟫_ℂ)
        atTop (𝓝 (p i j))) ∧
      Tendsto (fun n => ⟪(Ω:T.H), (a n 0 (a n 1 (a n 2 (a n 3 Ω))) : T.H)⟫_ℂ)
        atTop (𝓝 q))
    (different : q ≠ p 0 1 * p 2 3 - p 0 2 * p 1 3 + p 0 3 * p 1 2) :
    Interacting T := by
  intro ψ hψ
  have same : ψ = Ω := Subtype.ext (hψ.trans vac.symm)
  subst ψ
  obtain ⟨first,second⟩ := no_power Ω hs F G ne log compare
  refine ⟨first,second,?_⟩
  by_contra! wick
  let a := fun n j => ∑ i, z n j i • T.field (l n j i) (f n j i)
  obtain ⟨pairs,four⟩ := limits
  have zero (n : ℕ) : residual Ω (a n 0) (a n 1) (a n 2) (a n 3) = 0 :=
    mixed_zero Ω (fun u v h => not_ne_iff.mp (wick u v h)) (l n) (f n) (z n) (odd n)
  have t := four.sub ((((pairs 0 1 (by decide)).mul (pairs 2 3 (by decide))).sub
    ((pairs 0 2 (by decide)).mul (pairs 1 3 (by decide)))).add
    ((pairs 0 3 (by decide)).mul (pairs 1 2 (by decide))))
  exact different (sub_eq_zero.mp (tendsto_nhds_unique t
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (zero n).symm))))

end
end Paper.Interaction

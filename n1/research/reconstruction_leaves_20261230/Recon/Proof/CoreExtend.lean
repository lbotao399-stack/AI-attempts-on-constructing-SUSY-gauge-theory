import Recon.Stmt.Fibres

/-! # The node `CoreExtend`

On the core the energy bounds every monomial in the momenta, so the images of an approximating sequence converge with all their momenta.
Such a limit is a smooth vector. It does not depend on the sequence, by the bound with `k = 0`. -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Complex GoT

namespace Recon.StCore

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

/-- A monomial in the momenta. -/
def mon (l : List (Fin 4)) : Module.End ℂ U.smooth := (l.map U.P).prod

theorem mono_cons (μ : Fin 4) (l : List (Fin 4)) (v : U.smooth) : mon U (μ :: l) v = U.P μ (mon U l v) := by simp [mon]

theorem mono_append (l l' : List (Fin 4)) (v : U.smooth) : mon U (l ++ l') v = mon U l (mon U l' v) := by simp [mon]

theorem energy_zero (v : U.smooth) : U.energy 0 v = v := by simp [PoincareRep.energy]

theorem energy_one (v : U.smooth) : U.energy 1 v = v + U.P 0 v := by simp [PoincareRep.energy]

theorem energy_succ (k : ℕ) (v : U.smooth) : U.energy (k + 1) v = U.energy k (U.energy 1 v) := by
  simp only [PoincareRep.energy, pow_succ, pow_zero, one_mul, Module.End.mul_apply]

/-- The factor from the momentum to the derivative. -/
def q (μ : Fin 4) : ℂ := if μ = 0 then I else -I

theorem q_norm (μ : Fin 4) : ‖q μ‖ = 1 := by unfold q; split_ifs <;> simp

theorem gen_eq (μ : Fin 4) (v : U.smooth) : (U.gen (EuclideanSpace.single μ 1) v : H) = q μ • (U.P μ v : H) := by
  rw [PoincareRep.P, LinearMap.smul_apply, Submodule.coe_smul, smul_smul, q]
  split_ifs <;> simp

/-- The linear map with given values on the basis. -/
def D : (Fin 4 → H) →L[ℝ] E4 →L[ℝ] H :=
  ∑ μ, (ContinuousLinearMap.smulRightL ℝ E4 H (EuclideanSpace.proj μ)).comp (ContinuousLinearMap.proj μ)

theorem D_apply (d : Fin 4 → H) (x : E4) : D d x = ∑ μ, x μ • d μ := by
  simp only [D, ContinuousLinearMap.sum_apply]; rfl

theorem trans_zero (v : H) : U.trans 0 v = v := by
  have h := U.trans_add 0 0 v
  rw [add_zero] at h
  exact ((U.trans 0).injective h).symm

theorem orbit_deriv (u : U.smooth) (x : E4) :
    HasFDerivAt (fun y => U.trans y (u : H)) (D fun μ => q μ • U.trans x (U.P μ u)) x := by
  have d0 := ((ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x (u : H) from u.2)
      (by simp)).differentiableAt (x := (0 : E4))).hasFDerivAt
  have s : HasFDerivAt (fun y : E4 => y - x) (ContinuousLinearMap.id ℝ E4) x := (hasFDerivAt_id x).sub_const x
  have d0 : HasFDerivAt (fun x => U.trans x (u : H)) (fderiv ℝ (fun x => U.trans x (u : H)) 0) (x - x) := by
    rwa [sub_self]
  have c := (((U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp x
    (HasFDerivAt.comp (f := fun y : E4 => y - x) x d0 s)
  have e : (fun y => U.trans y (u : H)) = fun y => U.trans x (U.trans (y - x) (u : H)) := by
    funext y; rw [← U.trans_add, add_sub_cancel]
  rw [e]
  refine c.congr_fderiv ?_
  ext y
  rw [D_apply]
  have yy : y = ∑ μ, y μ • (EuclideanSpace.single μ (1 : ℝ) : E4) := by
    ext ν; fin_cases ν <;> simp [Fin.sum_univ_four]
  conv_lhs => rw [yy]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← map_smul (U.trans x), ← gen_eq]
  rfl

/-- If all momenta of a sequence converge, the limit is smooth and its momenta are the limits. -/
theorem limit_smooth (a : ℕ → U.smooth) (G : List (Fin 4) → H) (h : ∀ l, Tendsto (fun n => (mon U l (a n) : H)) atTop (𝓝 (G l))) :
    ∃ b : U.smooth, ∀ l, (mon U l b : H) = G l := by
  have der (l) (x : E4) : HasFDerivAt (fun y => U.trans y (G l)) (D fun μ => q μ • U.trans x (G (μ :: l))) x := by
    refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun n y => U.trans y (mon U l (a n) : H))
      (f' := fun n y => D fun μ => q μ • U.trans y (mon U (μ :: l) (a n) : H)) (g' := fun y => D fun μ => q μ • U.trans y (G (μ :: l))) ?_ ?_ ?_ x
    · have t : Tendsto (fun n => ‖(D : (Fin 4 → H) →L[ℝ] E4 →L[ℝ] H)‖ * ‖fun μ => G (μ :: l) - (mon U (μ :: l) (a n) : H)‖) atTop (𝓝 0) := by
        have : Tendsto (fun n => fun μ => G (μ :: l) - (mon U (μ :: l) (a n) : H)) atTop (𝓝 0) :=
          tendsto_pi_nhds.2 fun μ => by simpa using (h (μ :: l)).const_sub (G (μ :: l))
        simpa using this.norm.const_mul ‖(D : (Fin 4 → H) →L[ℝ] E4 →L[ℝ] H)‖
      rw [Metric.tendstoUniformly_iff]
      intro ε ε0
      filter_upwards [t.eventually_lt_const ε0] with n hn y
      refine lt_of_le_of_lt ?_ hn
      rw [dist_eq_norm, ← map_sub]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => ?_
      rw [Pi.sub_apply, ← smul_sub, ← map_sub, norm_smul, q_norm, one_mul, LinearIsometryEquiv.norm_map]
      exact norm_le_pi_norm (fun μ => G (μ :: l) - (mon U (μ :: l) (a n) : H)) μ
    · intro n y
      simpa only [mono_cons] using orbit_deriv U (mon U l (a n)) y
    · exact fun y => ((U.trans y).continuous.tendsto _).comp (h l)
  have sm (n : ℕ) : ∀ l, ContDiff ℝ n fun y => U.trans y (G l) := by
    induction n with
    | zero => exact fun l => contDiff_zero.2 (U.trans_continuous _)
    | succ n ih =>
      intro l
      push_cast
      refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ?_, der l⟩
      exact D.contDiff.comp (contDiff_pi.2 fun μ => (ih (μ :: l)).const_smul (q μ))
  let b (l) : U.smooth := ⟨G l, contDiff_infty.2 fun n => sm n l⟩
  have step (μ l) : U.P μ (b l) = b (μ :: l) := by
    have e : (U.gen (EuclideanSpace.single μ 1) (b l) : H) = q μ • G (μ :: l) := by
      change fderiv ℝ (fun y => U.trans y (G l)) 0 _ = _
      rw [(der l 0).fderiv, D_apply, Finset.sum_eq_single μ (by intro ν _ hν; simp [hν]) (by simp)]
      simp [trans_zero]
    rw [gen_eq] at e
    exact Subtype.ext (smul_right_injective H (norm_ne_zero_iff.1 (by rw [q_norm]; exact one_ne_zero)) e)
  refine ⟨b [], fun l => ?_⟩
  suffices mon U l (b []) = b l from congrArg Subtype.val this
  induction l with
  | nil => simp [mon]
  | cons μ l ih => rw [mono_cons, ih, step]

section
variable [CompleteSpace H]

theorem P_comm (μ ν : Fin 4) (v : U.smooth) : U.P μ (U.P ν v) = U.P ν (U.P μ v) := by
  refine Subtype.ext (Band.eq_of_smear U fun f => ?_)
  have key (μ : Fin 4) (w : U.smooth) (f : Test) : Band.smear U f (U.P μ w) = Band.smear U (Band.mom μ f) w := by
    rw [← Band.P_smear U μ f w (Energy.act U f w) rfl, Energy.P_act]
    rfl
  rw [key, key, key, key]
  congr 2
  exact Band.symbol_inj (funext fun p => by simp only [Band.symbol_mom]; ring)

theorem mono_energy (l : List (Fin 4)) (v : U.smooth) : mon U l (U.energy 1 v) = U.energy 1 (mon U l v) := by
  induction l with
  | nil => simp [mon]
  | cons μ l ih => rw [mono_cons, ih, mono_cons, energy_one, energy_one, map_add, P_comm]

/-- On a stable space with `‖P_μ w‖ ≤ ‖(1 + H) w‖` the energy bounds every monomial. -/
theorem mono_le {W : Submodule ℂ U.smooth} (hP : ∀ μ, ∀ w ∈ W, U.P μ w ∈ W) (hb : ∀ μ, ∀ w ∈ W, ‖(U.P μ w : H)‖ ≤ ‖(U.energy 1 w : H)‖)
    (l : List (Fin 4)) : ∀ w ∈ W, mon U l w ∈ W ∧ ‖(mon U l w : H)‖ ≤ ‖(U.energy l.length w : H)‖ := by
  induction l with
  | nil => exact fun w hw => ⟨by simpa [mon] using hw, by simp [mon, PoincareRep.energy]⟩
  | cons μ l ih =>
    intro w hw
    rw [mono_cons]
    refine ⟨hP μ _ (ih w hw).1, (hb μ _ (ih w hw).1).trans ?_⟩
    rw [← mono_energy, List.length_cons, energy_succ]
    refine (ih _ ?_).2
    rw [energy_one]
    exact W.add_mem hw (hP 0 w hw)

/-- One sequence in the core for all energies. -/
theorem approx {W : Submodule ℂ U.smooth} (s : LocalCore.Stable U W) (d : LocalCore.Total U W) (v : U.smooth) :
    ∃ u : ℕ → W, ∀ k, Tendsto (fun n => ‖(U.energy k (v - u n) : H)‖) atTop (𝓝 0) := by
  have b := fun n : ℕ => LocalCore.joint U W s d (fun j : Fin (n + 1) => U.energy j)
    (fun _ => LocalCore.energy_mem U _) v (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu e using b
  refine ⟨fun n => ⟨u n, hu n⟩, fun k => squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (e n ⟨k, Nat.lt_succ_of_le hn⟩).le

end

/-- Convergence of all monomials gives convergence of the energies. -/
theorem energy_lim (k : ℕ) : ∀ (a : ℕ → U.smooth) (b : U.smooth), (∀ l, Tendsto (fun n => (mon U l (a n) : H)) atTop (𝓝 (mon U l b))) →
    Tendsto (fun n => (U.energy k (a n) : H)) atTop (𝓝 (U.energy k b)) := by
  induction k with
  | zero => intro a b h; simp only [energy_zero]; exact h []
  | succ k ih =>
    intro a b h
    suffices Tendsto (fun n => (U.energy k (U.energy 1 (a n)) : H)) atTop (𝓝 (U.energy k (U.energy 1 b))) by simpa only [← energy_succ] using this
    refine ih _ _ fun l => ?_
    have e (v : U.smooth) : (mon U l (U.energy 1 v) : H) = (mon U l v : H) + (mon U (l ++ [0]) v : H) := by
      rw [energy_one, map_add, mono_append, mono_cons]; simp [mon]
    simp only [e]
    exact (h l).add (h _)

end Recon.StCore

namespace Recon
open StCore

/-- **The node `CoreExtend`.** -/
theorem coreExtend : CoreExtend := by
  intro H _ _ _ U W s d hP _ hb A N c hA c0 hc
  have bound (l : List (Fin 4)) (w : W) : ‖(mon U l (A w) : H)‖ ≤ c l.length * ‖(U.energy (l.length + N) (w : U.smooth) : H)‖ :=
    (mono_le U hP hb l _ (hA w)).2.trans (hc _ w)
  -- two sequences with the same limit have the same images in the limit
  have small (l : List (Fin 4)) (z : ℕ → W) (hz : ∀ k, Tendsto (fun n => ‖(U.energy k (z n : U.smooth) : H)‖) atTop (𝓝 0)) :
      Tendsto (fun n => (mon U l (A (z n)) : H)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => bound l (z n)) (by simpa using (hz (l.length + N)).const_mul (c l.length))
  choose u hu using approx U s d
  have cau (v : U.smooth) (l) : CauchySeq fun n => (mon U l (A (u v n)) : H) := by
    rw [Metric.cauchySeq_iff]
    intro ε ε0
    have t := (hu v (l.length + N)).const_mul (c l.length)
    rw [mul_zero] at t
    obtain ⟨n0, h0⟩ := eventually_atTop.1 (t.eventually_lt_const (half_pos ε0))
    refine ⟨n0, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← Submodule.coe_sub, ← map_sub, ← map_sub]
    refine (bound l _).trans_lt ?_
    have e : ((u v m - u v n : W) : U.smooth) = (v - u v n) - (v - u v m) := by push_cast; abel
    rw [e, map_sub, Submodule.coe_sub]
    have a := mul_le_mul_of_nonneg_left
      (norm_sub_le (U.energy (l.length + N) (v - u v n) : H) (U.energy (l.length + N) (v - u v m) : H)) (c0 l.length)
    have := h0 m hm
    have := h0 n hn
    linarith
  choose G hG using fun v l => cauchySeq_tendsto_of_complete (cau v l)
  choose B hB using fun v => limit_smooth U (fun n => A (u v n)) (G v) (hG v)
  have lim (v : U.smooth) (l) : Tendsto (fun n => (mon U l (A (u v n)) : H)) atTop (𝓝 (mon U l (B v))) := by rw [hB]; exact hG v l
  -- every approximating sequence gives the same value
  have uniq (v : U.smooth) (w : ℕ → W) (hw : ∀ k, Tendsto (fun n => ‖(U.energy k (v - w n) : H)‖) atTop (𝓝 0)) :
      Tendsto (fun n => (A (w n) : H)) atTop (𝓝 (B v)) := by
    have z := small [] (fun n => w n - u v n) fun k => by
      have t := (hu v k).add (hw k)
      rw [add_zero] at t
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
      have e : ((w n - u v n : W) : U.smooth) = (v - u v n) - (v - w n) := by push_cast; abel
      rw [e, map_sub, Submodule.coe_sub]
      exact norm_sub_le _ _
    have t := z.add (lim v [])
    simpa [mon] using t
  have add (v w : U.smooth) : B (v + w) = B v + B w := by
    refine Subtype.ext (tendsto_nhds_unique (uniq _ (fun n => u v n + u w n) fun k => ?_) ?_)
    · have t := (hu v k).add (hu w k)
      rw [add_zero] at t
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
      have e : v + w - ((u v n + u w n : W) : U.smooth) = (v - u v n) + (w - u w n) := by push_cast; abel
      rw [e, map_add, Submodule.coe_add]
      exact norm_add_le _ _
    · simpa using (uniq v _ (hu v)).add (uniq w _ (hu w))
  have smul (a : ℂ) (v : U.smooth) : B (a • v) = a • B v := by
    refine Subtype.ext (tendsto_nhds_unique (uniq _ (fun n => a • u v n) fun k => ?_) ?_)
    · have e (n) : a • v - ((a • u v n : W) : U.smooth) = a • (v - u v n) := by push_cast; rw [smul_sub]
      have t := (hu v k).const_mul ‖a‖
      rw [mul_zero] at t
      refine t.congr fun n => ?_
      rw [e, map_smul, Submodule.coe_smul, norm_smul]
    · simpa using (uniq v _ (hu v)).const_smul a
  refine ⟨{ toFun := B, map_add' := add, map_smul' := smul }, fun w => ?_, fun k v => ?_⟩
  · refine Subtype.ext (tendsto_nhds_unique (uniq w (fun _ => w) fun k => ?_) tendsto_const_nhds)
    simp
  · refine le_of_tendsto_of_tendsto (energy_lim U k _ _ (lim v)).norm ?_ (Eventually.of_forall fun n => hc k (u v n))
    have t : Tendsto (fun n => (U.energy (k + N) (u v n : U.smooth) : H)) atTop (𝓝 (U.energy (k + N) v)) := by
      have := (tendsto_zero_iff_norm_tendsto_zero.2 (hu v (k + N))).const_sub (U.energy (k + N) v : H)
      simpa [map_sub] using this
    exact t.norm.const_mul (c k)

example : CoreExtend := coreExtend

end Recon

import LatticeDag.Split.Fields.Words

/-!
# Local kernels at every configuration of different points

From kernels at points that are ordered in time, rotations and the exchange of neighbours: every configuration of pairwise different points has a neighbourhood
where the words have a smooth kernel. This is the proof of Lemma 2 (b) in OA overlap_schedule_operators_dec26.md, l.461-467. There is no lattice in this file.
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function MeasureTheory Complex Matrix GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes LatticeDag.Symmetry
open scoped ContDiff

theorem Tiny.add {F G : ℕ → ℕ → ℂ} (h : Tiny F) (h' : Tiny G) : Tiny fun i N => F i N + G i N := fun ε ε0 => by
  filter_upwards [h _ (half_pos ε0), h' _ (half_pos ε0)] with i a b
  filter_upwards [a, b] with N a b
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem Tiny.zero : Tiny fun _ _ => 0 := fun ε ε0 => Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simpa using ε0

theorem Tiny.smul {F : ℕ → ℕ → ℂ} (h : Tiny F) (c : ℂ) : Tiny fun i N => c * F i N := fun ε ε0 => by
  filter_upwards [h (ε / (‖c‖ + 1)) (by positivity)] with i a
  filter_upwards [a] with N a
  rw [norm_mul]
  calc _ ≤ ‖c‖ * (ε / (‖c‖ + 1)) := by gcongr
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by have : 0 < ε / (‖c‖ + 1) := by positivity
                                          nlinarith
    _ = ε := by field_simp

theorem Tiny.sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℂ} (h : ∀ a ∈ s, Tiny (F a)) : Tiny fun i N => ∑ a ∈ s, F a i N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tiny.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Tiny.add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Two constants that are the limit of the same function are equal. -/
theorem const_eq {F : ℕ → ℕ → ℂ} {c c' : ℂ} (h : Tiny fun i N => F i N - c) (h' : Tiny fun i N => F i N - c') : c = c' := by
  refine eq_of_tiny (iterLim_const _) (iterLim_const _) ?_
  refine (Tiny.add h' (Tiny.smul h (-1))).congr fun i N => ?_
  ring

/-- Functions of `k` points, linear in each label. -/
abbrev Kern (k : ℕ) := (Fin k → E4) → MultilinearMap ℂ (fun _ : Fin k => Label) ℂ

/-- Close to `x₀` the words have a smooth kernel. -/
def LocalKer (Λ : Fam) {k : ℕ} (x₀ : Fin k → E4) (r : ℝ) (g : Kern k) : Prop :=
  0 < r ∧ (∀ x ∈ Metric.ball x₀ r, Injective x) ∧ (∀ V, ContDiffOn ℝ ∞ (fun x => g x V) (Metric.ball x₀ r)) ∧
    ∀ V f, (∀ j, tsupport (f j) ⊆ Metric.ball (x₀ j) r) → Tiny fun i N => Λ i N k V f - ∫ x : Fin k → E4, g x V * ∏ j, f j (x j)

theorem compact_of_ball {f : Test} {x : E4} {r : ℝ} (h : tsupport f ⊆ Metric.ball x r) : HasCompactSupport f :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (Metric.isBounded_ball.subset h)

/-- Small balls around the points of a configuration have disjoint tests. -/
theorem pair_in_ball {k : ℕ} {x₀ : Fin k → E4} {r : ℝ} (hr : 0 < r) {a b : Fin k} (n : a ≠ b) {y w : E4} (hy : y ∈ Metric.ball (x₀ a) r) (hw : w ∈ Metric.ball (x₀ b) r) :
    ∃ x ∈ Metric.ball x₀ r, x a = y ∧ x b = w := by
  refine ⟨update (update x₀ a y) b w, ?_, by rw [update_of_ne n, update_self], update_self ..⟩
  rw [ball_pi _ hr]
  intro j _
  by_cases q : j = b
  · subst q; rwa [update_self]
  · rw [update_of_ne q]
    by_cases q' : j = a
    · subst q'; rwa [update_self]
    · rw [update_of_ne q']; exact Metric.mem_ball_self hr

theorem sp_of_ball {k : ℕ} {x₀ : Fin k → E4} {r : ℝ} (hr : 0 < r) (hi : ∀ x ∈ Metric.ball x₀ r, Injective x) {f : Fin k → Test}
    (hf : ∀ j, tsupport (f j) ⊆ Metric.ball (x₀ j) r) : Sp f :=
  ⟨fun j => compact_of_ball (hf j), fun a b n => Set.disjoint_left.2 fun y hy hw => by
    obtain ⟨x, hx, h1, h2⟩ := pair_in_ball hr n (hf a hy) (hf b hw)
    exact n (hi x hx (h1.trans h2.symm))⟩

/-! ## The three moves -/

/-- The points are ordered in time. -/
def Later {k : ℕ} : Set (Fin k → E4) := {x | ∀ a b, a < b → x a 0 < x b 0}

theorem later_inj {k : ℕ} {x : Fin k → E4} (hx : x ∈ Later) : Injective x := fun a b e => by
  rcases lt_trichotomy a b with l | l | l
  · have := hx a b l; rw [e] at this; exact (lt_irrefl _ this).elim
  · exact l
  · have := hx b a l; rw [e] at this; exact (lt_irrefl _ this).elim

theorem later_open (k : ℕ) : IsOpen (Later (k := k)) := by
  have : Later (k := k) = ⋂ a, ⋂ b, {x : Fin k → E4 | a < b → x a 0 < x b 0} := by ext x; simp [Later]
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases l : a < b
  · have c : ∀ c : Fin k, Continuous fun x : Fin k → E4 => x c 0 := fun c =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp (continuous_apply c)
    simpa [l] using isOpen_lt (c a) (c b)
  · simp [l]

variable {Λ : Fam}

/-- Ordered points. -/
theorem local_ordered {k : ℕ} {K : Kern k} (hK : ∀ V, ContDiffOn ℝ ∞ (fun x => K x V) Later)
    (h : ∀ V f, TimeOrdered f → Tiny fun i N => Λ i N k V f - ∫ x : Fin k → E4, K x V * ∏ j, f j (x j)) {x₀ : Fin k → E4} (hx : x₀ ∈ Later) :
    ∃ r g, LocalKer Λ x₀ r g := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (later_open k) x₀ hx
  refine ⟨r, K, hr, fun x hx => later_inj (hb hx), fun V => (hK V).mono hb, fun V f hf => h V f ⟨fun j => compact_of_ball (hf j), fun a b l y hy w hw => ?_⟩⟩
  obtain ⟨x, hx, h1, h2⟩ := pair_in_ball hr l.ne (hf a hy) (hf b hw)
  have := hb hx a b l
  rwa [h1, h2] at this

/-- A test moved by an isometry. -/
def turnT (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f

theorem turnT_apply (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) (x : E4) : turnT R f x = f (R.symm x) := rfl

theorem turnT_support (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) : tsupport (turnT R f) ⊆ R.symm ⁻¹' tsupport f :=
  tsupport_preimage f R.symm.continuous

theorem int_turn {k : ℕ} (R : E4 ≃ₗᵢ[ℝ] E4) (g : (Fin k → E4) → ℂ) (f : Fin k → Test) :
    ∫ x : Fin k → E4, g x * ∏ j, turnT R (f j) (x j) = ∫ x : Fin k → E4, g (fun j => R (x j)) * ∏ j, f j (x j) := by
  let e : (Fin k → E4) ≃ᵐ (Fin k → E4) := MeasurableEquiv.piCongrRight fun _ => R.toHomeomorph.toMeasurableEquiv
  have mp : MeasurePreserving e volume volume := volume_preserving_pi fun _ => R.measurePreserving
  rw [← mp.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change g (fun j => R (x j)) * ∏ j, f j (R.symm (R (x j))) = _
  simp only [R.symm_apply_apply]

/-- A rotation `R` of the points with an operator `ρ` on labels. -/
theorem local_turn {k : ℕ} {R : E4 ≃ₗᵢ[ℝ] E4} {ρ : Module.End ℂ Label}
    (h : ∀ (V : Fin k → Label) (f : Fin k → Test), Sp f → Tiny fun i N => Λ i N k (fun j => ρ (V j)) (fun j => turnT R (f j)) - Λ i N k V f) {x₀ : Fin k → E4}
    (hx : ∃ r g, LocalKer Λ (fun j => R (x₀ j)) r g) : ∃ r g, LocalKer Λ x₀ r g := by
  obtain ⟨r, g, hr, hi, hs, hg⟩ := hx
  have mem : ∀ x ∈ Metric.ball x₀ r, (fun j => R (x j)) ∈ Metric.ball (fun j => R (x₀ j)) r := fun x hx => by
    rw [ball_pi _ hr] at hx ⊢
    exact fun j _ => by simpa using hx j trivial
  have inj : ∀ x ∈ Metric.ball x₀ r, Injective x := fun x hx a b e => hi _ (mem x hx) (by beta_reduce; rw [e])
  refine ⟨r, fun x => (g fun j => R (x j)).compLinearMap fun _ => ρ, hr, inj, fun V => ?_, fun V f hf => ?_⟩
  · refine (hs fun j => ρ (V j)).comp (f := fun x : Fin k → E4 => fun j => R (x j)) ?_ mem
    exact (contDiff_pi.2 fun j => R.contDiff.comp (contDiff_apply ℝ E4 j)).contDiffOn
  · have t := hg (fun j => ρ (V j)) (fun j => turnT R (f j)) fun j y hy => by
      have := hf j (turnT_support R (f j) hy)
      rw [Metric.mem_ball] at this
      rw [Metric.mem_ball, ← R.symm.dist_map, R.symm_apply_apply]; exact this
    rw [int_turn] at t
    refine (Tiny.add t (Tiny.smul (h V f (sp_of_ball hr inj hf)) (-1))).congr fun i N => ?_
    simp only [MultilinearMap.compLinearMap_apply]; ring

/-- The exchange of the neighbours `a, b` for words with labels of any parity. `q` is the odd part. -/
def Exch (Λ : Fam) (q : Module.End ℂ Label) : Prop :=
  ∀ i N k (a b : Fin k), a.val + 1 = b.val → ∀ V f,
    Λ i N k (V ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) = Λ i N k V f - 2 * Λ i N k (fun j => if j = a ∨ j = b then q (V j) else V j) f

theorem local_swap {q : Module.End ℂ Label} (h : Exch Λ q) {k : ℕ} {a b : Fin k} (ab : a.val + 1 = b.val) {x₀ : Fin k → E4}
    (hx : ∃ r g, LocalKer Λ (x₀ ∘ Equiv.swap a b) r g) : ∃ r g, LocalKer Λ x₀ r g := by
  obtain ⟨r, g, hr, hi, hs, hg⟩ := hx
  set σ := Equiv.swap a b with hσ
  have ss : ∀ j, σ (σ j) = j := Equiv.swap_apply_self a b
  have mem : ∀ x ∈ Metric.ball x₀ r, x ∘ σ ∈ Metric.ball (x₀ ∘ σ) r := fun x hx => by
    rw [ball_pi _ hr] at hx ⊢
    exact fun j _ => hx (σ j) trivial
  have inj : ∀ x ∈ Metric.ball x₀ r, Injective x := fun x hx c d e => by
    have := hi _ (mem x hx) (a₁ := σ c) (a₂ := σ d) (by simp only [Function.comp_apply, ss, e])
    exact σ.injective this
  let Q : Fin k → Module.End ℂ Label := fun j => if j = a ∨ j = b then q else LinearMap.id
  have Qe : ∀ V : Fin k → Label, (fun j => if j = a ∨ j = b then q (V j) else V j) = fun j => Q j (V j) := fun V => by
    funext j; simp only [Q]; split <;> rfl
  have smooth : ∀ V, ContDiffOn ℝ ∞ (fun x : Fin k → E4 => g (x ∘ σ) V) (Metric.ball x₀ r) := fun V =>
    (hs V).comp (f := fun x : Fin k → E4 => x ∘ σ) (contDiff_pi.2 fun j => contDiff_apply ℝ E4 (σ j)).contDiffOn mem
  refine ⟨r, fun x => (g (x ∘ σ)).domDomCongr σ - (2 : ℂ) • ((g (x ∘ σ)).domDomCongr σ).compLinearMap Q, hr, inj, fun V => ?_, fun V f hf => ?_⟩
  · exact (smooth (V ∘ σ)).sub (contDiffOn_const.mul (smooth fun j => Q (σ j) (V (σ j))))
  · have sf := sp_of_ball hr inj hf
    have bO : box f ⊆ Metric.ball x₀ r := fun x hx => by rw [ball_pi _ hr]; exact fun j _ => hf j (hx j trivial)
    have t := fun W => hg W (f ∘ σ) fun j => hf (σ j)
    simp only [← int_perm (fun x => g x _) f σ ss] at t
    have t1 := t (V ∘ σ)
    have t2 := t fun j => Q (σ j) (V (σ j))
    refine (Tiny.add t1 (Tiny.smul t2 (-2))).congr fun i N => ?_
    have e := h i N k a b ab (V ∘ σ) (f ∘ σ)
    have r1 : (V ∘ σ) ∘ Equiv.swap a b = V := funext fun j => congrArg V (ss j)
    have r2 : (f ∘ σ) ∘ Equiv.swap a b = f := funext fun j => congrArg f (ss j)
    have r3 : (fun j => if j = a ∨ j = b then q ((V ∘ σ) j) else (V ∘ σ) j) = fun j => Q (σ j) (V (σ j)) := by
      funext j
      have : (σ j = a ∨ σ j = b) ↔ (j = a ∨ j = b) := by
        rw [hσ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]
      simp only [Q, this, Function.comp_apply]; split <;> rfl
    rw [r1, r2, r3] at e
    rw [e]
    have ie : ∫ x : Fin k → E4, ((g (x ∘ σ)).domDomCongr σ - (2 : ℂ) • ((g (x ∘ σ)).domDomCongr σ).compLinearMap Q) V * ∏ j, f j (x j) =
        (∫ x : Fin k → E4, g (x ∘ σ) (V ∘ σ) * ∏ j, f j (x j)) - 2 * ∫ x : Fin k → E4, g (x ∘ σ) (fun j => Q (σ j) (V (σ j))) * ∏ j, f j (x j) := by
      rw [← integral_const_mul, ← integral_sub (dens_int' (smooth _).continuousOn sf bO) ((dens_int' (smooth _).continuousOn sf bO).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (g (x ∘ σ) (V ∘ σ) - 2 * g (x ∘ σ) fun j => Q (σ j) (V (σ j))) * _ = _
      ring
    rw [ie]; ring

/-! ## Every configuration -/

theorem local_perm {q : Module.End ℂ Label} (h : Exch Λ q) {k : ℕ} (τ : Equiv.Perm (Fin k)) : ∀ {x₀ : Fin k → E4},
    (∃ r g, LocalKer Λ (x₀ ∘ τ) r g) → ∃ r g, LocalKer Λ x₀ r g := by
  rcases k with _ | n
  · intro x₀ hx; rwa [Subsingleton.elim (x₀ ∘ τ) x₀] at hx
  · have m : τ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction m using Submonoid.closure_induction with
    | mem τ hτ => obtain ⟨i, rfl⟩ := hτ; intro x₀ hx; exact local_swap h (a := i.castSucc) (b := i.succ) (by simp) hx
    | one => intro x₀ hx; exact hx
    | mul σ τ _ _ hσ hτ => intro x₀ hx; exact hσ (hτ hx)

/-- Different times can be sorted. -/
theorem sort_times {k : ℕ} {x : Fin k → E4} (h : ∀ a b, a ≠ b → x a 0 ≠ x b 0) : ∃ τ : Equiv.Perm (Fin k), x ∘ τ ∈ Later := by
  refine ⟨Tuple.sort fun j => x j 0, fun a b l => ?_⟩
  exact lt_of_le_of_ne (Tuple.monotone_sort (fun j => x j 0) l.le) (h _ _ fun e => l.ne (Equiv.injective _ e))

/-- A rotation gives finitely many vectors nonzero times. -/
theorem exists_turn (s : Finset E4) (h0 : ∀ d ∈ s, d ≠ 0) : ∃ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ ∧
    ∀ R : E4 → E4, (∀ x, euc (R x) = A.1 * euc x * (1 : SL2).1ᵀ) → ∀ d ∈ s, R d 0 ≠ 0 := by
  classical
  -- the time of `euc e * euc d`
  let B : E4 → E4 →ₗ[ℝ] ℝ := fun d =>
    { toFun := fun e => e 0 * d 0 - e 1 * d 1 - e 2 * d 2 - e 3 * d 3
      map_add' := fun e e' => by simp only [PiLp.add_apply]; ring
      map_smul' := fun c e => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have Be : ∀ d e, B d e = e 0 * d 0 - e 1 * d 1 - e 2 * d 2 - e 3 * d 3 := fun _ _ => rfl
  have nt : (⊤ : Submodule ℝ E4) ∉ (s.image fun d => LinearMap.ker (B d)) := fun m => by
    obtain ⟨d, hd, e⟩ := Finset.mem_image.1 m
    refine h0 d hd ?_
    have z : ∀ v, B d v = 0 := fun v => by
      have : v ∈ LinearMap.ker (B d) := by rw [e]; trivial
      exact this
    ext μ
    have := z (EuclideanSpace.single μ 1)
    rw [Be] at this
    fin_cases μ <;> simpa using this
  obtain ⟨e, he⟩ := (Set.ne_univ_iff_exists_not_mem _).1 (Subspace.biUnion_ne_univ_of_top_nmem nt)
  have hB : ∀ d ∈ s, B d e ≠ 0 := fun d hd z => he (Set.mem_iUnion₂.2 ⟨LinearMap.ker (B d), Finset.mem_image_of_mem _ hd, z⟩)
  rcases s.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · exact ⟨1, Submonoid.one_mem _, by simp⟩
  have e0 : e ≠ 0 := fun z => hB d₀ hd₀ (by rw [z, map_zero])
  set u : E4 := ‖e‖⁻¹ • e with hu
  have hB' : ∀ d ∈ s, B d u ≠ 0 := fun d hd => by
    rw [hu, map_smul, smul_eq_mul]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 e0)) (hB d hd)
  have nu : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 e0)]
  have sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq u
    rw [nu, eq_comm, Real.sqrt_eq_one] at this
    simpa [Fin.sum_univ_four] using this
  have sqc : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 + (u 3 : ℂ) ^ 2 = 1 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) sq
    push_cast at this; exact this
  have E : ∀ x : E4, euc x = !![(x 0 : ℂ) - I * x 3, -I * x 1 - x 2; -I * x 1 + x 2, (x 0 : ℂ) + I * x 3] := fun x => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [euc, tm, pauli, Fin.sum_univ_four] <;>
      ring
  have det : (euc u).det = 1 := by
    rw [E, det_fin_two_of]; linear_combination sqc - (((u 3 : ℂ)) ^ 2 + (u 1 : ℂ) ^ 2) * I_sq
  refine ⟨⟨euc u, det⟩, ?_, fun R hR d hd z => hB' d hd ?_⟩
  · rw [mem_unitaryGroup_iff]
    change euc u * star (euc u) = 1
    rw [E]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose] <;>
      first | linear_combination sqc - (((u 3 : ℂ)) ^ 2 + (u 1 : ℂ) ^ 2) * I_sq | ring
  · have t := congrArg Matrix.trace (hR d)
    rw [SpecialLinearGroup.coe_one, transpose_one, mul_one] at t
    change _ = (euc u * euc d).trace at t
    rw [E, E, E, trace_fin_two, trace_fin_two] at t
    simp [Matrix.mul_apply, Fin.sum_univ_two, z] at t
    have : ((B d u : ℝ) : ℂ) = 0 := by
      rw [Be]; push_cast
      linear_combination (-1 / 2 : ℂ) * t - ((u 3 : ℂ) * d 3 + (u 1 : ℂ) * d 1) * I_sq
    exact_mod_cast this

end LatticeDag.Split

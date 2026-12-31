import FixedWords.Stable

/-! Two fixed cells. In the ultralimit use the cutoff for this pair only. Adapted from LatticeDag.Split.Fields.Two (73–232). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem pair_cells (hA : Basis R z D) (hS : SeamTranslation D) {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) (k m : ℕ) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop, ∀ H : ℕ, 1 ≤ H → tr.side i = 2 * H * (2 * m * D.a₀) → ∀ p q u v,
      PairW 𝓥 k r H δ (2 * m * D.a₀) p q u v → ∀ᶠ N in atTop, ‖wordVal D.R D.z i N (u ++ v)‖ ≤ K := by
  classical
  have hC := hA.conventions
  have ha := hA.grid.pos
  set ℓ := 2 * (m : ℝ) * D.a₀ with hℓd
  have hℓ : 0 < ℓ := by have : (0 : ℝ) < m := by exact_mod_cast hm
                        positivity
  obtain ⟨K₁, r₁, hK₁, hF⟩ := hA.each 𝓥 k m δ h𝓥.gen hm hδ
  obtain ⟨K₂, r₂, hK₂, hB⟩ := plain_ball hA h𝓥 (2 * k) (4 * ℓ) hδ
  choose! par hpar using hC.parity
  refine ⟨K₂ + 1, max r₁ r₂, by linarith, ?_⟩
  set r := max r₁ r₂
  filter_upwards [hF, hB, hA.reflection, hS] with i hF hB hP hS H hH hs p₀ q₀ u₀ v₀ h₀
  by_contra hcon
  rw [not_eventually] at hcon
  haveI := frequently_iff_neBot.1 hcon
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {N | ¬‖wordVal D.R D.z i N (u₀ ++ v₀)‖ ≤ K₂ + 1})
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have h𝒰' : ∀ᶠ N in (𝒰 : Filter ℕ), ¬‖wordVal D.R D.z i N (u₀ ++ v₀)‖ ≤ K₂ + 1 :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  let l : Word → ℂ := fun w => limUnder (𝒰 : Filter ℕ) fun N => wordVal D.R D.z i N w
  have lower : ∀ {B w}, Filled 𝓥 k r δ ℓ δ B w → Filled 𝓥 k r₁ δ ℓ δ B w := fun ⟨c, h1, h2⟩ => ⟨c, fun n hn => (h1 n hn).mono (le_max_left _ _) subset_rfl, h2⟩
  have bd : ∀ {B w}, B ⊆ grid H → Filled 𝓥 k r δ ℓ δ B w → ∀ᶠ N in (𝒰 : Filter ℕ), ‖wordVal D.R D.z i N w‖ ≤ K₁ ^ (2 * H) ^ 4 := fun hB hw =>
    h𝒰 (hF H hs _ ((lower hw).mono hB))
  have conv : ∀ {B w}, B ⊆ grid H → Filled 𝓥 k r δ ℓ δ B w →
      Tendsto (fun N => wordVal D.R D.z i N w) 𝒰 (𝓝 (l w)) := fun hB hw => ultra_lim (bd hB hw)
  have lab : ∀ {B w}, Filled 𝓥 k r δ ℓ δ B w → ∀ p ∈ w, p.1 ∈ 𝓥 := fun hw p hp => by
    obtain ⟨_, _, h, _⟩ := hw.mem hp; exact h
  have cP : ∀ {p q u v}, PairW 𝓥 k r H δ ℓ p q u v → Tendsto (fun N => wordVal D.R D.z i N (u ++ v)) 𝒰 (𝓝 (l (u ++ v))) := fun h => conv (h.sub hH) h.filled
  -- the largest value
  let T : Set ℝ := {x | ∃ p q u v, PairW 𝓥 k r H δ ℓ p q u v ∧ x = ‖l (u ++ v)‖}
  have hT : BddAbove T := ⟨K₁ ^ (2 * H) ^ 4, by
    rintro x ⟨p, q, u, v, h, rfl⟩; exact le_of_tendsto (cP h).norm (bd (h.sub hH) h.filled)⟩
  have leM : ∀ {p q u v}, PairW 𝓥 k r H δ ℓ p q u v → ‖l (u ++ v)‖ ≤ sSup T := fun h => le_csSup hT ⟨_, _, _, _, h, rfl⟩
  -- the order of the two groups
  have comm : ∀ {p q u v}, PairW 𝓥 k r H δ ℓ p q u v → ‖l (u ++ v)‖ = ‖l (v ++ u)‖ := fun {p q u v} h => by
    refine tendsto_nhds_unique (cP h).norm ((cP h.swap).norm.congr fun N => ?_)
    exact hC.perm i N (fun p hp => h𝓥.gen _ (lab h.swap.filled p hp)) List.perm_append_comm
  -- a common translation, and passages through the seam
  have move : ∀ {p q u v}, PairW 𝓥 k r H δ ℓ p q u v → ∀ c a b : ℤ, -(H : ℤ) ≤ p + c + 2 * H * a → p + c + 2 * H * a < H →
      -(H : ℤ) ≤ q + c + 2 * H * b → q + c + 2 * H * b < H → p + c + 2 * H * a ≠ q + c + 2 * H * b →
      ∃ u' v', PairW 𝓥 k r H δ ℓ (p + c + 2 * H * a) (q + c + 2 * H * b) u' v' ∧ ‖l (u ++ v)‖ = ‖l (u' ++ v')‖ := by
    intro p q u v h c a b h1 h2 h3 h4 h5
    have uw : ∀ {p : ℤ} {u : Word}, UnitWord 𝓥 k r δ (cell ℓ δ (tc p)) u → ∀ a : ℤ,
        UnitWord 𝓥 k r δ (cell ℓ δ (tc (p + c + 2 * H * a))) (u.map (shiftM (wrapVec D i (tc (2 * m * c)) (tc a)))) := fun {p u} hu a => by
      refine hu.shift _ fun x hx ν => ?_
      have := hx ν
      rw [PiLp.sub_apply] at this
      have e : wrapVec D i (tc (2 * m * c)) (tc a) ν = ℓ * ((tc (p + c + 2 * H * a) ν : ℝ) - tc p ν) := by
        show D.a₀ * ((tc (2 * m * c) ν : ℤ) : ℝ) + tr.side i * ((tc a ν : ℤ) : ℝ) = _
        rw [hs, hℓd]
        by_cases h : ν = 0
        · simp only [tc, if_pos h]; push_cast; ring
        · simp only [tc, if_neg h]; push_cast; ring
      rw [e] at this
      constructor <;> nlinarith [this.1, this.2]
    have h' : PairW 𝓥 k r H δ ℓ _ _ _ _ := ⟨uw h.left a, uw h.right b, h5, h1, h2, h3, h4⟩
    refine ⟨_, _, h', ?_⟩
    let w : List (Mark × (Fin 4 → ℤ)) := (u.map fun p => (p, tc a)) ++ v.map fun p => (p, tc b)
    have w1 : w.map Prod.fst = u ++ v := by simp [w, Function.comp_def]
    have w2 : w.map (wrap D i (tc (2 * m * c))) = u.map (shiftM (wrapVec D i (tc (2 * m * c)) (tc a))) ++ v.map (shiftM (wrapVec D i (tc (2 * m * c)) (tc b))) := by
      simp [w, Function.comp_def, wrap]
    have := hS 𝓥 {tc a, tc b} par δ (tc (2 * m * c)) (fun V hV => ⟨h𝓥.gen V hV, hpar V (h𝓥.gen V hV)⟩) hδ
    refine tendsto_nhds_unique (cP h).norm ((cP h').norm.congr' (h𝒰 ?_))
    filter_upwards [this] with N hN
    have := hN w (fun s hs => ?_) (by rw [w1]; exact inside hℓ.le hs (h.sub hH) h.filled) (by rw [w2]; exact inside hℓ.le hs (h'.sub hH) h'.filled)
    · rw [w1, w2] at this
      rw [this, norm_mul, prod_sign, one_mul]
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs; exact ⟨h.left.label x hx, by simp⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs; exact ⟨h.right.label x hx, by simp⟩
  -- the Schwarz inequality at time zero
  have refl0 : ∀ {n : ℤ} {u : Word}, UnitWord 𝓥 k r δ (cell ℓ δ (tc n)) u → UnitWord 𝓥 k r δ (cell ℓ δ (tc (-1 - n))) (reflW D.θ 0 u) := fun {n u} hu =>
    hu.refl (h𝓥.refl 0) fun x hx => by rw [← tc_flip]; exact cell_flip hx
  have near : ∀ {u v}, PairW 𝓥 k r H δ ℓ (-1) 0 u v → ‖l (u ++ v)‖ ≤ K₂ := fun {u v} h => by
    refine le_of_tendsto (cP h).norm (h𝒰 (hB _ ?_))
    have cb : ∀ n : ℤ, (n = -1 ∨ n = 0) → cell ℓ δ (tc n) ⊆ Metric.closedBall 0 (4 * ℓ) := fun n hn x hx => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : ∀ ν, ‖x ν‖ ^ 2 ≤ ℓ ^ 2 := fun ν => by
        have h1 := hx ν
        have h2 : ((tc n ν : ℤ) : ℝ) = -1 ∨ ((tc n ν : ℤ) : ℝ) = 0 := by
          unfold tc; split
          · rcases hn with rfl | rfl <;> simp
          · simp
        rw [Real.norm_eq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ?_) 2
        rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> constructor <;> nlinarith [h1.1, h1.2]
      calc _ ≤ ∑ ν : Fin 4, ℓ ^ 2 := Finset.sum_le_sum fun ν _ => this ν
        _ ≤ _ := by simp; nlinarith
    have hl := h.left.mono (le_max_right r₁ r₂) (cb _ (Or.inl rfl))
    have hr := h.right.mono (le_max_right r₁ r₂) (cb _ (Or.inr rfl))
    refine ⟨by have := hl.len; have := hr.len; simp; omega, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, h.filled.sep hℓ.le hδ⟩
    all_goals rcases List.mem_append.1 hp with hp | hp
    exacts [hl.label p hp, hr.label p hp, hl.supp p hp, hr.supp p hp, hl.norm p hp, hr.norm p hp]
  have cs : ∀ {n u v}, 0 ≤ n → PairW 𝓥 k r H δ ℓ (-1) n u v → ‖l (u ++ v)‖ ^ 2 ≤ K₂ * sSup T := by
    intro n u v hn h
    have hH0 : (1 : ℤ) ≤ H := by exact_mod_cast hH
    have huu : reflW D.θ 0 (reflW D.θ 0 u) = u := reflW_reflW fun p hp => hC.theta_theta 0 _ (h𝓥.gen _ (h.left.label p hp))
    set a := reflW D.θ 0 u with ha'
    have a0 : UnitWord 𝓥 k r δ (cell ℓ δ (tc 0)) a := by simpa using refl0 h.left
    have paa : PairW 𝓥 k r H δ ℓ (-1) 0 (reflW D.θ 0 a) a := ⟨by rw [huu]; exact h.left, a0, by omega, by omega, by omega, by omega, by omega⟩
    have h2 := h.q2
    have pvv : PairW 𝓥 k r H δ ℓ (-1 - n) n (reflW D.θ 0 v) v := ⟨refl0 h.right, h.right, by omega, by omega, by omega, by omega, by omega⟩
    have pav : PairW 𝓥 k r H δ ℓ (-1) n (reflW D.θ 0 a) v := by rw [huu]; exact h
    have pva : PairW 𝓥 k r H δ ℓ (-1 - n) 0 (reflW D.θ 0 v) a := ⟨refl0 h.right, a0, by omega, by omega, by omega, by omega, by omega⟩
    have half : ∀ {n : ℤ} {a}, 0 ≤ n → n < H → UnitWord 𝓥 k r δ (cell ℓ δ (tc n)) a → (∀ p ∈ a, p.1 ∈ D.G) ∧ Inside tr i δ a ∧
        (∀ p ∈ a, ∀ x ∈ tsupport p.2, δ ≤ x 0) ∧ a.Pairwise (Sep δ) := fun {n a} hn hn' ha =>
      ⟨fun p hp => h𝓥.gen _ (ha.label p hp), inside hℓ.le hs (Finset.singleton_subset_iff.2 (tc_grid hH (by omega) hn')) (Filled.one ha), fun p hp x hx => by
        have h1 := (ha.supp p hp hx 0).1
        have h2 : (0 : ℝ) ≤ (tc n 0 : ℤ) := by simpa [tc] using hn
        nlinarith, ha.sep⟩
    have key : ‖l (reflW D.θ 0 a ++ v)‖ ^ 2 ≤ ‖l (reflW D.θ 0 a ++ a)‖ * ‖l (reflW D.θ 0 v ++ v)‖ := by
      refine schwarz (v := l (reflW D.θ 0 v ++ a)) fun x y => ?_
      have hp := hP 0 δ hδ 2 ![a, v] (by
        intro s; fin_cases s
        · exact half le_rfl (by omega) a0
        · exact half hn h2 h.right) ![x, y]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hp
      have hlim := (((cP paa).const_mul (star x * x)).add ((cP pav).const_mul (star x * y))).add
        (((cP pva).const_mul (star y * x)).add ((cP pvv).const_mul (star y * y)))
      rw [← add_assoc] at hlim
      exact lim_nonneg hlim fun η hη => h𝒰 (hp η hη)
    rw [huu] at key
    refine key.trans (mul_le_mul ?_ (leM pvv) (norm_nonneg _) hK₂)
    have := near paa
    rwa [huu] at this
  have sq : ∀ {p q u v}, PairW 𝓥 k r H δ ℓ p q u v → p < q → ‖l (u ++ v)‖ ^ 2 ≤ K₂ * sSup T := by
    intro p q u v h hpq
    have := h.p1; have := h.p2; have := h.q1; have := h.q2
    rcases le_or_gt (q - p) H with hd | hd
    · obtain ⟨u', v', h', e⟩ := move h (-p - 1) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [e]
      have e1 : p + (-p - 1) + 2 * (H : ℤ) * 0 = -1 := by ring
      rw [e1] at h'
      exact cs (by omega) h'
    · obtain ⟨u', v', h', e⟩ := move h (-q - 1) 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [e, comm h']
      have e1 : q + (-q - 1) + 2 * (H : ℤ) * 0 = -1 := by ring
      rw [e1] at h'
      exact cs (by omega) h'.swap
  have sq' : ∀ {p q u v}, PairW 𝓥 k r H δ ℓ p q u v → ‖l (u ++ v)‖ ^ 2 ≤ K₂ * sSup T := fun {p q u v} h => by
    rcases lt_or_gt_of_ne h.ne with hl | hl
    · exact sq h hl
    · rw [comm h]; exact sq h.swap hl
  have hM : sSup T ≤ K₂ := by
    by_contra hM
    push_neg at hM
    have hne : T.Nonempty := ⟨_, _, _, _, _, h₀, rfl⟩
    have hM0 : 0 < sSup T := lt_of_le_of_lt hK₂ hM
    have : Real.sqrt (K₂ * sSup T) < sSup T := by
      rw [Real.sqrt_lt' hM0, pow_two]; exact mul_lt_mul_of_pos_right hM hM0
    obtain ⟨x, ⟨p, q, u, v, h, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne this
    exact absurd (Real.le_sqrt_of_sq_le (sq' h)) (not_le.2 hx)
  have h1 := (leM h₀).trans hM
  have h2 := (cP h₀).norm.eventually_lt_const (show ‖l (u₀ ++ v₀)‖ < K₂ + 1 by linarith)
  obtain ⟨N, hN, hN'⟩ := (h2.and h𝒰').exists
  exact hN' hN.le

end FixedWords

#print axioms FixedWords.pair_cells

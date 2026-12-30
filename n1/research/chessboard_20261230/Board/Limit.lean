import LatticeDag.Chessboard

/-!
# Words on one torus in the limit of the cutoff

`Limits` collects what the leaves say about the absolute values `l w` of the expectations of the notes at one period, along an ultrafilter of cutoffs:
the order of the fields does not matter, cyclic translations do not change `l`, the reflection in the plane 0 is positive, and many separated fields
are bounded as in `ManyFields`.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

variable {tr : Trajectory}

/-- Words with labels in `𝓛`, supports in the box and mutual distance `δ`. -/
structure Nice (tr : Trajectory) (𝓛 : Finset Label) (i : ℕ) (δ : ℝ) (w : Word) : Prop where
  lab : ∀ p ∈ w, p.1 ∈ 𝓛
  ins : Inside tr i δ w
  sep : w.Pairwise (Sep δ)

/-- The bound of `ManyFields` with given constants, for a function on words. -/
def Many (tr : Trajectory) (𝓥 : Finset Label) (C : ℝ) (K r i : ℕ) (l : Word → ℝ) : Prop :=
  ∀ (ε : ℝ) (w : Word), 0 < ε → ε ≤ 1 → Nice tr 𝓥 i ε w →
    l w ≤ Real.exp (C * tr.side i ^ 4) * (w.map fun p => C / ε ^ K * (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) p.2).prod

/-- The facts about one period. -/
structure Limits (D : Notes tr) (𝓛 : Finset Label) (i : ℕ) (l : Word → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ l w
  nil : l [] ≤ 1
  perm : ∀ δ w w', 0 < δ → Nice tr 𝓛 i δ w → w.Perm w' → l w = l w'
  wrap : ∀ δ q (w : List (Mark × (Fin 4 → ℤ))), 0 < δ → Nice tr 𝓛 i δ (w.map Prod.fst) → Nice tr 𝓛 i δ (w.map (wrap D i q)) →
    l (w.map (wrap D i q)) = l (w.map Prod.fst)
  refl : ∀ δ μ a b, 0 < δ → Nice tr 𝓛 i δ a → Nice tr 𝓛 i δ b → (∀ p ∈ a, ∀ x ∈ tsupport p.2, δ ≤ x μ) →
    (∀ p ∈ b, ∀ x ∈ tsupport p.2, δ ≤ x μ) → l (reflW D.θ μ a ++ b) ^ 2 ≤ l (reflW D.θ μ a ++ a) * l (reflW D.θ μ b ++ b)

/-- The limit of the expectation along an ultrafilter. -/
def lim (D : Notes tr) (𝒰 : Ultrafilter ℕ) (i : ℕ) (w : Word) : ℂ := limUnder (𝒰 : Filter ℕ) fun N => wordVal D.R D.z i N w

theorem seamSign_norm (p : ZMod 2) (n : Fin 4 → ℤ) : ‖seamSign p n‖ = 1 := by
  unfold seamSign; split <;> simp

theorem Nice.join {𝓛 : Finset Label} {i : ℕ} {δ : ℝ} (hδ : 0 < δ) {θ : Fin 4 → Label → Label} (hθ : ∀ μ, ∀ V ∈ 𝓛, θ μ V ∈ 𝓛) {μ : Fin 4} {a b : Word}
    (ha : Nice tr 𝓛 i δ a) (hb : Nice tr 𝓛 i δ b) (ha' : ∀ p ∈ a, ∀ x ∈ tsupport p.2, δ ≤ x μ)
    (hb' : ∀ p ∈ b, ∀ x ∈ tsupport p.2, δ ≤ x μ) : Nice tr 𝓛 i δ (reflW θ μ a ++ b) where
  lab p hp := by
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h); exact hθ _ _ (ha.lab q hq)
    · exact hb.lab p h
  ins p hp x hx ν := by
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
      have := ha.ins q hq _ (reflT_supp hx) ν
      rw [flip_apply] at this
      split at this
      · rwa [abs_neg] at this
      · exact this
    · exact hb.ins p h x hx ν
  sep := by
    refine List.pairwise_append.2 ⟨?_, hb.sep, fun p hp q hq x hx y hy => ?_⟩
    · unfold reflW
      rw [List.pairwise_reverse, List.pairwise_map]
      refine ha.sep.imp fun {p q} hpq x hx y hy => ?_
      have := hpq.symm _ (reflT_supp hx) _ (reflT_supp hy)
      rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      have h1 := ha' p' hp' _ (reflT_supp hx)
      have h2 := hb' q hq y hy
      rw [flip_apply, if_pos rfl] at h1
      refine le_trans ?_ (PiLp.norm_apply_le (x - y) μ)
      rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
      right; linarith

/-- **The facts hold at each large period.** -/
theorem limits {D : Notes tr} (hC : Conventions D) (hT : SeamTranslation D) (hP : ReflectionPositive D) (hM : ManyFields D)
    (𝓛 : Finset Label) (h𝓛 : ∀ V ∈ 𝓛, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓛, D.θ μ V ∈ 𝓛) :
    ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
      (∀ δ w, 0 < δ → Nice tr 𝓛 i δ w → Tendsto (fun N => wordVal D.R D.z i N w) 𝒰 (𝓝 (lim D 𝒰 i w))) ∧
      Limits D 𝓛 i fun w => ‖lim D 𝒰 i w‖ := by
  classical
  obtain ⟨C, K, r, hM⟩ := hM 𝓛 h𝓛
  choose! par hpar using hC.parity
  filter_upwards [hT, hP, hM] with i hT hP hM 𝒰 h𝒰
  have conv : ∀ δ w, 0 < δ → Nice tr 𝓛 i δ w → Tendsto (fun N => wordVal D.R D.z i N w) 𝒰 (𝓝 (lim D 𝒰 i w)) := fun δ w hδ hw =>
    ultra_lim (h𝒰 (hM (min δ 1) w (lt_min hδ one_pos) (min_le_right _ _) hw.lab
      (fun p hp x hx μ => (hw.ins p hp x hx μ).trans (by linarith [min_le_left δ 1]))
      (hw.sep.imp fun h x hx y hy => (min_le_left _ _).trans (h x hx y hy))))
  refine ⟨conv, fun _ => norm_nonneg _, ?_, ?_, ?_, ?_⟩
  · exact le_of_tendsto (conv 1 [] one_pos ⟨by simp, fun p hp => by simp at hp, List.Pairwise.nil⟩).norm
      (Eventually.of_forall fun N => wordVal_nil _ _ _ _)
  · intro δ w w' hδ hw hp
    have hw' : Nice tr 𝓛 i δ w' := ⟨fun p h => hw.lab p (hp.mem_iff.2 h), fun p h => hw.ins p (hp.mem_iff.2 h),
      (hp.pairwise_iff fun h => Sep.symm h).1 hw.sep⟩
    refine tendsto_nhds_unique (conv δ w hδ hw).norm ((conv δ w' hδ hw').norm.congr fun N => ?_)
    exact (hC.perm i N (fun p h => h𝓛 _ (hw.lab p h)) hp).symm
  · intro δ q w hδ h1 h2
    refine tendsto_nhds_unique (conv δ _ hδ h2).norm ((conv δ _ hδ h1).norm.congr' (h𝒰 ?_))
    filter_upwards [hT 𝓛 (w.map Prod.snd).toFinset par δ q (fun V hV => ⟨h𝓛 V hV, hpar V (h𝓛 V hV)⟩) hδ] with N h
    rw [h w (fun s hs => ⟨h1.lab _ (List.mem_map_of_mem hs), List.mem_toFinset.2 (List.mem_map_of_mem hs)⟩) h1.ins h2.ins, norm_mul]
    have : ∀ v : List (Mark × (Fin 4 → ℤ)), ‖(v.map fun s => seamSign (par s.1.1) s.2).prod‖ = 1 := fun v => by
      induction v with
      | nil => simp
      | cons s v ih => rw [List.map_cons, List.prod_cons, norm_mul, seamSign_norm, one_mul, ih]
    rw [this, one_mul]
  · intro δ μ a b hδ ha hb ha' hb'
    let l := lim D 𝒰 i
    refine schwarz (v := l (reflW D.θ μ b ++ a)) fun x y => ?_
    have hp := hP μ δ hδ 2 ![a, b] (by
      intro s; fin_cases s
      · exact ⟨fun p hp => h𝓛 _ (ha.lab p hp), ha.ins, ha', ha.sep⟩
      · exact ⟨fun p hp => h𝓛 _ (hb.lab p hp), hb.ins, hb', hb.sep⟩) ![x, y]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hp
    have haa := conv δ _ hδ (ha.join hδ hθ ha ha' ha')
    have hab := conv δ _ hδ (ha.join hδ hθ hb ha' hb')
    have hba := conv δ _ hδ (hb.join hδ hθ ha hb' ha')
    have hbb := conv δ _ hδ (hb.join hδ hθ hb hb' hb')
    set S := star x * x * l (reflW D.θ μ a ++ a) + star x * y * l (reflW D.θ μ a ++ b) +
      star y * x * l (reflW D.θ μ b ++ a) + star y * y * l (reflW D.θ μ b ++ b) with hS
    have hlim : Tendsto (fun N => star x * x * wordVal D.R D.z i N (reflW D.θ μ a ++ a) +
        star x * y * wordVal D.R D.z i N (reflW D.θ μ a ++ b) +
        (star y * x * wordVal D.R D.z i N (reflW D.θ μ b ++ a) +
        star y * y * wordVal D.R D.z i N (reflW D.θ μ b ++ b))) 𝒰 (𝓝 S) := by
      rw [hS, add_assoc (_ + _)]
      exact ((haa.const_mul _).add (hab.const_mul _)).add ((hba.const_mul _).add (hbb.const_mul _))
    have hre : ∀ η : ℝ, 0 < η → -η ≤ S.re ∧ |S.im| ≤ η := fun η hη => by
      have hev := h𝒰 (hp η hη)
      refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) ?_,
        le_of_tendsto ((continuous_abs.comp Complex.continuous_im).tendsto _ |>.comp hlim) ?_⟩
      · filter_upwards [hev] with N hN
        obtain ⟨t, ht, hN⟩ := hN
        have := (Complex.abs_re_le_norm _).trans hN
        rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
        simp only [comp]; linarith [this.1]
      · filter_upwards [hev] with N hN
        obtain ⟨t, ht, hN⟩ := hN
        have := (Complex.abs_im_le_norm _).trans hN
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        exact this
    refine ⟨le_of_forall_pos_le_add fun η hη => by linarith [(hre η hη).1], ?_⟩
    exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => by simpa using (hre η hη).2)

/-- `C`, `K`, `r` are constants of `ManyFields` for the labels `𝓥`, in the limit of the cutoff at each large period. -/
def Const (D : Notes tr) (𝓥 : Finset Label) (C : ℝ) (K r : ℕ) : Prop :=
  ∀ 𝓛 : Finset Label, 𝓥 ⊆ 𝓛 → ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
    (∀ δ w, 0 < δ → Nice tr 𝓛 i δ w → Tendsto (fun N => wordVal D.R D.z i N w) 𝒰 (𝓝 (lim D 𝒰 i w))) →
    Many tr 𝓥 C K r i fun w => ‖lim D 𝒰 i w‖

theorem exists_const {D : Notes tr} (hM : ManyFields D) (𝓥 : Finset Label) (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) :
    ∃ (C : ℝ) (K r : ℕ), Const D 𝓥 C K r := by
  obtain ⟨C, K, r, h⟩ := hM 𝓥 h𝓥
  refine ⟨C, K, r, fun 𝓛 h𝓥𝓛 => ?_⟩
  filter_upwards [h] with i h 𝒰 h𝒰 conv ε w h0 h1 hw
  exact le_of_tendsto (conv ε w h0 ⟨fun p hp => h𝓥𝓛 (hw.lab p hp), hw.ins, hw.sep⟩).norm (h𝒰 (h ε w h0 h1 hw.lab hw.ins hw.sep))

end Board

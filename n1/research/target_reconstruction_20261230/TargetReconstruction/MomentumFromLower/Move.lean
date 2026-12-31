import TargetReconstruction.MomentumFromLower.MoveA

/-! # Differentiating the translation law before the period limit -/

namespace TargetReconstruction.Lower
open Filter Paper TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Words
open scoped Topology SchwartzMap
noncomputable section

namespace Motion
variable {V : Type} {w u : Word V} {δ D B b : ℝ} {j : ℕ} {A : Finset V}

def price (b : ℝ) (j : ℕ) (w : Word V) : ℝ :=
  |(w.map fun e => b * size j e.2).prod|

theorem price_cons (v : V) (f : Test) (w : Word V) :
    price b j ((v,f) :: w) = |b| * size j f * price b j w := by
  simp only [price, List.map_cons, List.prod_cons, abs_mul, abs_of_nonneg (Chain.size_nonneg j f)]

theorem price_move (a : Space) (w : Word V) : price b j (Point.move a w) ≤ price b j w := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    change price b j ((v,shift a f) :: Point.move a w) ≤ _
    rw [price_cons, price_cons]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Chain.size_shift a f j) (abs_nonneg _)) ih
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Chain.size_nonneg _ _))

theorem price_append (u w : Word V) : price b j (u ++ w) = price b j u * price b j w := by
  simp only [price, List.map_append, List.prod_append, abs_mul]

/-- All small variations of the tail fit in the box with the same margin. -/
def Fits (A : Finset V) (D δ : ℝ) (u w : Word V) : Prop :=
  ∀ w', List.Forall₂ (NearField δ) w w' →
    (∀ e ∈ u ++ w', e.1 ∈ A) ∧ Nice D δ (u ++ w')

theorem Fits.cons {v : V} {f g : Test} (hw : Fits A D δ u ((v,f) :: w))
    (h : NearField δ (v,f) (v,g)) : Fits A D δ (u ++ [(v,g)]) w := by
  intro w' hw'
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    hw _ (.cons h hw')

theorem approx {F G : ℝ → ℂ} {z : ℂ} (hg : HasDerivAt G z 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ‖F t - G t‖ ≤ B * |t| ^ 2) : HasDerivAt F z 0 := by
  have he : F 0 - G 0 = 0 := by
    simpa using h.self_of_nhds
  have hd : HasDerivAt (fun t => F t - G t) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have ho : (fun t : ℝ => t ^ 2) =o[𝓝 0] fun t => t := by
      simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound B ?_) ho
    filter_upwards [h] with t ht
    simpa only [zero_add, he, sub_zero, smul_zero, norm_pow, Real.norm_eq_abs] using ht
  simpa using hd.fun_add hg

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {i : ℕ}

def Estimate (A : Finset V) (D δ B b : ℝ) (j : ℕ) (L : Word V → ℂ) : Prop :=
  ∀ w, (∀ e ∈ w, e.1 ∈ A) → Nice D δ w → ‖L w‖ ≤ B * price b j w

/-- Linearize the first translated field, leaving the rest translated. -/
theorem first (p : PeriodicLaws o d S) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hb : Estimate A (d i) δ B b j (S i)) (σ : Fin 4) (v : V) (f : Test)
    (hw : Fits A (d i) δ u ((v,f) :: w)) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      ‖S i (u ++ (v,shift (t • axis σ) f) :: Point.move (t • axis σ) w) -
        (S i (u ++ (v,f) :: Point.move (t • axis σ) w) -
          (t : ℂ) * S i (u ++ (v,der σ f) :: Point.move (t • axis σ) w))‖ ≤ K * |t| ^ 2 := by
  obtain ⟨C, _, hC⟩ := taylor σ f j
  refine ⟨B * (price b j u * (|b| * C * price b j w)), ?_⟩
  have ht : Tendsto (fun t : ℝ => t • axis σ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • axis σ) := by fun_prop
    simpa only [zero_smul] using hc.tendsto 0
  filter_upwards [ht.eventually (Metric.closedBall_mem_nhds _ hδ),
    Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ha ht'
  let a := t • axis σ
  have ha' : ‖a‖ ≤ δ := by simpa [a] using ha
  have hm := moved a ha' w
  have hs : NearField δ (v,f) (v,shift a f) := by
    refine ⟨rfl, fun x hx => ⟨x-a, Point.shift_mem hx, ?_⟩⟩
    simpa [dist_eq_norm] using ha'
  have sep (g : Test) (hg : NearField δ (v,f) (v,g)) :
      Separate (d i) (u ++ (v,g) :: Point.move a w) :=
    WordN.sep hδ (hw _ (.cons hg hm)).2
  have hf := same hδ (v,f)
  have hd := diff hδ σ v f
  have hsub := combine hf hs (-1)
  obtain ⟨hl, hn⟩ := hw _ (.cons (combine hd hsub (t : ℂ)) hm)
  have he : S i (u ++ (v,rem σ f t) :: Point.move a w) =
      S i (u ++ (v,shift a f) :: Point.move a w) -
      (S i (u ++ (v,f) :: Point.move a w) -
        (t : ℂ) * S i (u ++ (v,der σ f) :: Point.move a w)) := by
    unfold rem
    rw [p.linear_test i u _ _ v _ _ (sep _ hd) (sep _ hsub),
      p.linear_test i u _ _ v _ _ (sep _ hf) (sep _ hs)]
    ring
  change ‖S i (u ++ (v,shift a f) :: Point.move a w) - _‖ ≤ _
  rw [← he]
  refine (hb _ hl hn).trans ?_
  change B * price b j (u ++ (v,rem σ f t) :: Point.move a w) ≤ _
  rw [price_append, price_cons]
  have h1 : |t| ≤ 1 := by simpa using ht'
  calc
    _ ≤ B * (price b j u * (|b| * (C * |t| ^ 2) * price b j w)) := by
      have hu : 0 ≤ price b j u := abs_nonneg _
      have hw' : 0 ≤ price b j (Point.move a w) := abs_nonneg _
      have hr := Chain.size_nonneg j (rem σ f t)
      gcongr
      · exact hC t h1
      · exact price_move _ _
    _ = _ := by ring

theorem move_zero (w : Word V) : Point.move 0 w = w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change Chain.move 0 e :: Point.move 0 w = _
    rw [Chain.move_zero, ih]

theorem derivative (p : PeriodicLaws o d S) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hb : Estimate A (d i) δ B b j (S i)) (σ : Fin 4) (hw : Fits A (d i) δ u w) :
    HasDerivAt (fun t : ℝ => S i (u ++ Point.move (t • axis σ) w))
      (-((moves σ w).map fun x => S i (u ++ x)).sum) 0 := by
  induction w generalizing u with
  | nil =>
    simpa [moves, Point.move] using (hasDerivAt_const (0 : ℝ) (S i u))
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    have hf := ih (hw.cons (same hδ (v,f)))
    have hd := ih (hw.cons (diff hδ σ v f))
    have hg := hf.fun_sub ((hasDerivAt_id (0 : ℝ)).ofReal_comp.fun_mul hd)
    simp only [List.append_assoc, List.cons_append, List.nil_append, id_eq, zero_smul, move_zero,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero] at hg
    obtain ⟨K,hK⟩ := first p hδ hB hb σ v f hw
    simp only [moves, List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
    rw [neg_add_rev, ← sub_eq_add_neg]
    exact approx hg hK

theorem fixed (p : PeriodicLaws o d S) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hb : Estimate A (d i) δ B b j (S i)) (σ : Fin 4) (hw : Fits A (d i) δ [] w) :
    ((moves σ w).map (S i)).sum = 0 := by
  have hn : Nice (d i) δ w := (hw _ (List.forall₂_same.mpr fun e _ => same hδ e)).2
  have hd := derivative p hδ hB hb σ hw
  have hc : HasDerivAt (fun t : ℝ => S i ([] ++ Point.move (t • axis σ) w)) 0 0 := by
    refine (hasDerivAt_const _ (S i w)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact p.translation i _ _ _ (WordN.sep hδ hn) (Point.moved _ _)
  simpa using hd.unique hc

end Motion
open Motion

theorem moveNode : MoveNode := by
  classical
  intro V _ _ o W d S p lim σ w hw
  let A := (w.map Prod.fst).toFinset
  have hl : ∀ e ∈ w, e.1 ∈ A := fun e he =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
  obtain ⟨δ,hδ,h1,hr⟩ := room hw p.periods
  have hf : ∀ᶠ i in atTop, Fits A (d i) δ [] w :=
    hr.mono fun _ hi _ hu => stable hl hi hu
  have hd : ∀ u ∈ moves σ w, Disjoined u := by
    obtain ⟨i,hi⟩ := hf.exists
    intro u hu
    have hn : Nice (d i) δ u := (hi _ (moves_near hδ σ hu)).2
    refine ⟨(WordN.apart hδ hn).1, hn.sep.imp fun h => Set.disjoint_left.mpr fun x hx hx' => ?_⟩
    exact hδ.not_ge (by simpa using h x hx x hx')
  have ht := tendsto_list_sum (f := fun u i => S i u) (a := W) (moves σ w)
    (fun u hu => lim u (hd u hu))
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  obtain ⟨C,K,j,hm⟩ := p.many A
  filter_upwards [hf,hm] with i hi hmi
  refine fixed p hδ (Real.exp_pos (C * d i ^ 4)).le
    (b := C / δ ^ K) (j := j) ?_ σ hi
  intro u hu hn
  refine (hmi δ u hδ h1 hu (WordN.apart hδ hn) ?_).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
  intro e he x hx μ
  exact (hn.inside e he x hx μ).trans (sub_le_self _ hδ.le)

end
end TargetReconstruction.Lower

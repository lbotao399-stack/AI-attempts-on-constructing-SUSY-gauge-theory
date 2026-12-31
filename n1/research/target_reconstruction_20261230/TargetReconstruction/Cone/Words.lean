import TargetReconstruction.Cone.WordsStats

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Words
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i j : Fin k}


def reflection : Space ≃ₗᵢ[ℝ] Space where
  toFun := flip
  invFun := flip
  left_inv := flip2
  right_inv := flip2
  map_add' p q := by ext i; simp only [flip_coord,PiLp.add_apply]; split <;> ring
  map_smul' c p := by ext i; simp [flip_coord]
  norm_map' p := by
    change ‖flip p‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [flip_coord]; split <;> simp

abbrev Iso := Space ≃ₗᵢ[ℝ] Space

def bump (r : ℝ) (p : Space) : ContDiffBump p :=
  if h : 0 < r then ⟨r/2, r, half_pos h, half_lt_self h⟩ else ⟨1,2,by norm_num,by norm_num⟩

def massAt (L : Iso) (r : ℝ) (p q : Space) := (bump r (L p)).normed volume (L q)

theorem md (L : Iso) (r : ℝ) (p : Space) : ContDiff ℝ ∞ (massAt L r p) :=
  (bump r (L p)).contDiff_normed.comp L.toContinuousLinearEquiv.contDiff

theorem small {L : Iso} {r : ℝ} (hr : 0 < r) {p q : Space} (hq : massAt L r p q ≠ 0) :
    dist q p < r := by
  have h : L q ∈ support ((bump r (L p)).normed volume) := hq
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, L.isometry.dist_eq] at h
  simpa [bump,hr] using h

theorem ms (L : Iso) (r : ℝ) (p : Space) : HasCompactSupport (massAt L r p) :=
  (bump r (L p)).hasCompactSupport_normed.comp_homeomorph L.toHomeomorph

def test (L : Iso) (r : ℝ) (p : Space) : Test :=
  ((ms L r p).comp_left (show (fun a : ℝ => (a:ℂ)) 0 = 0 by simp)).toSchwartzMap
    (ofRealCLM.contDiff.comp (md L r p))

theorem near {L : Iso} {r : ℝ} (hr : 0 < r) {p q : Space} (hq : q ∈ tsupport (test L r p)) :
    |q 3 - p 3| ≤ r := by
  have h : q ∈ Metric.closedBall p r := by
    refine closure_minimal (fun a ha => (small (L := L) (p := p) (q := a) hr ?_).le) Metric.isClosed_closedBall hq
    exact fun e => ha (show (massAt L r p a : ℂ) = 0 by simp [e])
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  simpa using (PiLp.norm_apply_le (q-p) 3).trans h

def smear (L : Iso) (r : ℝ) (u : Fin k → V) (x : Fin k → Space) : Word V :=
  List.ofFn fun i => (u i, test L r (x i))

def kernel (L : Iso) (r : ℝ) (x y : Fin k → Space) := ∏ i, massAt L r (x i) (y i)

theorem mass_one (L : Iso) (r : ℝ) (x : Fin k → Space) : ∫ y, kernel L r x y = 1 := by
  unfold kernel
  rw [volume_pi, integral_fintype_prod_eq_prod (fun i => massAt L r (x i))]
  apply Finset.prod_eq_one
  intro i _
  exact (L.measurePreserving.integral_comp L.toMeasurableEquiv.measurableEmbedding
    ((bump r (L (x i))).normed volume)).trans (ContDiffBump.integral_normed _)

theorem localize {L : Iso} {r : ℝ} (hr : 0 < r) {y : Fin k → Space} (h : kernel L r x y ≠ 0) :
    dist y x ≤ r := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Pi.sub_apply, ← dist_eq_norm]
  exact (small (L := L) hr (fun he => h (Finset.prod_eq_zero (Finset.mem_univ i) he))).le

theorem val_smear (G : Points V) (L : Iso) (r : ℝ) (u : Fin k → V) (x : Fin k → Space) :
    value G (smear L r u x) = ∫ y, kernel L r x y • G k y u := by
  have h : ∀ n (e : n = k), (∫ y : Fin n → Space, (∏ i, test L r (x (Fin.cast e i)) (y i)) *
      G n y (u ∘ Fin.cast e)) = ∫ y, kernel L r x y • G k y u := by
    rintro _ rfl
    simp only [kernel, real_smul, ofReal_prod]
    rfl
  rw [← h _ (List.length_ofFn (f := fun i => (u i, test L r (x i))))]
  simp only [value, smear, List.get_ofFn,comp_def]
  rfl

/-- Concentrating independent tests recovers the correlation at distinct points. -/
theorem limit (E : RightAngles o G) (hx : Injective x) (L : Iso) (u : Fin k → V) :
    Tendsto (fun r => value G (smear L r u x)) (𝓝[>] 0) (𝓝 (G k x u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ((openInj hx).and
    ((cont E hx u).tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)]
    with r (hr : 0 < r) (hr' : r < δ)
  let K := kernel L r x
  have hc : Continuous K := by
    unfold K kernel
    exact continuous_finsetProd _ fun i _ => (md L r (x i)).continuous.comp (continuous_apply i)
  have hs : HasCompactSupport K := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x r) (fun _ hy => localize hr hy)
  have hi : Integrable K := hc.integrable_of_hasCompactSupport hs
  have hG : Integrable fun y => K y • G k y u := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr ?_) hs.smul_right
    intro y
    by_cases hy : dist y x < δ
    · exact hc.continuousAt.smul (cont E (h hy).1 u)
    refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [continuousAt_const.eventually_lt (continuous_id.dist (continuous_const (y := x))).continuousAt
      (show r < dist y x from hr'.trans_le (le_of_not_gt hy))] with z hz
    rw [show K z = 0 from Classical.byContradiction fun hn => (not_lt.mpr (localize hr hn)) hz,zero_smul]
  have hone : ∫ y, K y = 1 := mass_one L r x
  rw [val_smear, dist_eq_norm, ← show (∫ y, K y • G k x u) = G k x u by
    rw [integral_smul_const,hone,one_smul], ← integral_sub hG (hi.smul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) (Eventually.of_forall ?_)) ?_
  · intro y
    change ‖K y • G k y u - K y • G k x u‖ ≤ K y * (ε/2)
    have hp : 0 ≤ K y := Finset.prod_nonneg fun _ _ => ContDiffBump.nonneg_normed _ _
    rw [← smul_sub, norm_smul,Real.norm_of_nonneg hp]
    by_cases hy : K y = 0
    · simp [hy]
    have hh : dist (G k y u) (G k x u) < ε/2 := (h ((localize hr hy).trans_lt hr')).2
    rw [dist_eq_norm] at hh
    exact mul_le_mul_of_nonneg_left hh.le hp
  · rw [integral_mul_const, hone,one_mul]; exact half_lt_self hε

abbrev ident : Iso := LinearIsometryEquiv.refl ℝ Space

theorem orderedReal (E : RightAngles o G) (hx : StrictAnti (fun i => x i 3)) (u : Fin k → V) :
    G k (mirror flip x) (mirror o.star u) = conj (G k x u) := by
  have hi : Injective x := fun _ _ e => hx.injective (congrArg (fun p : Space => p 3) e)
  refine tendsto_nhds_unique (limit E (flipInj hi) reflection (mirror o.star u))
    ((continuous_star.continuousAt.tendsto.comp (limit E hi ident u)).congr' ?_)
  have ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : Fin k, i < j → 2*r < x i 3 - x j 3 := by
    simp only [eventually_all]
    intro i j h
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
        (half_pos (sub_pos.mpr (hx h))))] with r (hr : r < (x i 3 - x j 3)/2)
    linarith
  filter_upwards [ht, self_mem_nhdsWithin] with r ht (hr : 0 < r)
  symm
  apply E.real
  · constructor
    · intro e he
      obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 he
      exact (ms ident r (x i)).comp_left (show (fun a : ℝ => (a:ℂ)) 0 = 0 by simp)
    refine List.pairwise_ofFn.mpr fun i j hij p hp q hq => ?_
    have a := abs_le.mp (near (L := ident) (p := x i) hr hp)
    have b := abs_le.mp (near (L := ident) (p := x j) hr hq)
    linarith [ht i j hij]
  · rw [Reflected,smear,smear,revOf,List.forall₂_iff_get]
    refine ⟨by simp, fun i h h' => ?_⟩
    simp only [List.get_ofFn,mirror,Fin.rev_rev]
    refine ⟨rfl, fun p => ?_⟩
    change ↑((bump r (flip (flip _))).normed volume (flip (flip p))) =
      conj (↑((bump r _).normed volume p) : ℂ)
    rw [flip2,flip2,conj_ofReal]
    rfl

theorem realG (E : RightAngles o G) (hx : Injective x) (u : Fin k → V) :
    G k (mirror flip x) (mirror o.star u) = conj (G k x u) := by
  have e (x : Fin k → Space) (hx : Injective x) (v : Fin k → V) :
      G k (mirror flip x) (mirror (adj o) v) = G k (mirror flip x) (mirror o.star v) :=
    eqG (flipInj hx) fun _ => adjEq E _
  rw [← e x hx]
  refine extend (fun y => ∀ v, G k (mirror flip y) (mirror (adj o) v) = conj (G k y v))
    ?_ (fun _ hy _ _ ij => realSwap E hy ij) ?_ hx u
  · intro y hy v
    rw [e y (fun _ _ h => hy.injective (congrArg (fun p : Space => p 3) h))]
    exact orderedReal E hy v
  intro z hz y ht h v
  exact tendsto_nhds_unique_of_eventuallyEq
    ((cont E (flipInj hz) (mirror (adj o) v)).tendsto.comp (flipCont.continuousAt.tendsto.comp ht))
    (continuous_star.continuousAt.tendsto.comp ((cont E hz v).tendsto.comp ht))
    (h.mono fun _ a => a v)

end Words
open Words

/-- Parity, reality and block statistics at distinct points using only right angles. -/
theorem wordsNode : WordsNode := by
  intro V _ _ o G E
  refine ⟨?_,?_,?_,Words.blocks E⟩
  · intro w hw
    have h (k : ℕ) (u : Fin k → V) (x : Fin k → Space) (hx : Injective x) :
        corr G ((pack u x).map fun e => (o.par e.1, e.2)) = corr G (pack u x) := by
      rw [show (pack u x).map (fun e => (o.par e.1, e.2)) = pack (o.par ∘ u) x by
        simp [pack,List.map_ofFn,comp_def],corrPack,corrPack,parG E hx]
    simpa only [unpack] using h _ (fun i => (w.get i).1) _ (inj w hw)
  · intro w hw
    have h (k : ℕ) (u : Fin k → V) (x : Fin k → Space) (hx : Injective x) :
        corr G (refl o (pack u x)) = conj (corr G (pack u x)) := by
      rw [reflPack,corrPack,corrPack,realG E hx]
    simpa only [unpack] using h _ (fun i => (w.get i).1) _ (inj w hw)
  · intro w w' hw p he
    exact evenPerm E p [] hw he

end
end TargetReconstruction.Cone

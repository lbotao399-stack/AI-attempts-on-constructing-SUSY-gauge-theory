import OctoberCenteredTabs
import OctoberContourBounds
import OctoberTorusWeight
import OctoberFilmRegular

/-! Bounds on the actual two-insertion film of October's ninth-power regulator.
All intermediate momentum arguments of a product must belong to the test set. -/
set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Metric Lattice RG Wilson Exterior Precision Bloch Laurent Stationary Matrix Finset

private structure Bounds {ι α : Type} [Fintype α] [DecidableEq α]
    (F : Film ι α α) (S : Set Momentum) (a b c : ℝ) : Prop where
  positive : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  tab : ∀ k ∈ S, vflux (F.tab k) ≤ a
  spot : ∀ i p k, k ∈ S → k+p ∈ S → vflux (F.spot i p k) ≤ b
  arch : ∀ i j p q k, k ∈ S → k+p ∈ S → k+q ∈ S → k+(p+q) ∈ S →
    vflux (F.arch i j p q k) ≤ c

variable {ι α : Type} [Fintype α] [DecidableEq α] {S : Set Momentum}
private lemma op_mul {M N : CompM α α} {a b : ℝ} (hm : vflux M ≤ a) (hn : vflux N ≤ b) :
    vflux (M*N) ≤ a*b := (flux_power ..).trans
      (mul_le_mul hm hn (flux_nonneg _) ((flux_nonneg _).trans hm))

private lemma Bounds.pay {F H : Film ι α α} {a b c u v w : ℝ}
    (f : Bounds F S a b c) (g : Bounds H S u v w) :
    Bounds (F.pay H) S (a*u) (b*u+a*v) (c*u+2*b*v+a*w) := by
  obtain ⟨ha,hb,hc⟩ := f.positive
  obtain ⟨hu,hv,hw⟩ := g.positive
  refine ⟨⟨by positivity,by positivity,by positivity⟩,
    fun k hk => op_mul (f.tab k hk) (g.tab k hk),?_,?_⟩
  · intro i p k hk hp
    exact (flux_plus ..).trans (add_le_add (op_mul (f.spot i p k hk hp) (g.tab k hk))
      (op_mul (f.tab _ hp) (g.spot i p k hk hp)))
  · intro i j p q k hk hp hq h
    have hpq : (k+p)+q ∈ S := by simpa [add_assoc] using h
    have hqp : (k+q)+p ∈ S := by simpa [add_assoc,add_comm q p] using h
    have t₀ := op_mul (f.arch i j p q k hk hp hq h) (g.tab k hk)
    have t₁ := op_mul (f.spot j q _ hp hpq) (g.spot i p k hk hp)
    have t₂ := op_mul (f.spot i p _ hq hqp) (g.spot j q k hk hq)
    have t₃ := op_mul (f.tab _ h) (g.arch i j p q k hk hp hq h)
    exact ((flux_plus ..).trans (add_le_add ((flux_plus ..).trans
      (add_le_add ((flux_plus ..).trans (add_le_add t₀ t₁)) t₂)) t₃)).trans_eq (by ring)

private lemma Bounds.weight {F : Film ι α α} {a b c : ℝ}
    (f : Bounds F S a b c) (v : ℂ) : Bounds (F.weight v) S (‖v‖*a) (‖v‖*b) (‖v‖*c) := by
  obtain ⟨ha,hb,hc⟩ := f.positive
  refine ⟨⟨by positivity,by positivity,by positivity⟩,?_,?_,?_⟩
  · intro k hk; exact (flux_cost ..).le.trans (mul_le_mul_of_nonneg_left (f.tab k hk) (norm_nonneg v))
  · intro i p k hk hp
    exact (flux_cost ..).le.trans (mul_le_mul_of_nonneg_left (f.spot i p k hk hp) (norm_nonneg v))
  · intro i j p q k hk hp hq h
    exact (flux_cost ..).le.trans (mul_le_mul_of_nonneg_left (f.arch i j p q k hk hp hq h) (norm_nonneg v))

private lemma Bounds.triple {F : Film ι α α} {a b c : ℝ} (f : Bounds F S a b c) :
    Bounds (tripleFilm F) S (a^3) (3*a^2*b) (3*a^2*c+6*a*b^2) := by
  convert (f.pay f).pay f using 1 <;> first | rfl | ring

private lemma Bounds.nine {F : Film ι α α} {a b c : ℝ} (f : Bounds F S a b c) :
    Bounds (tripleFilm (tripleFilm F)) S (a^9) (9*a^8*b) (9*a^8*c+72*a^7*b^2) := by
  convert f.triple.triple using 1 <;> first | rfl | ring

private lemma inverse_bounds (F : Film ι α α) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (inv : ∀ k ∈ S, vflux (F.coupon k) ≤ a)
    (one : ∀ i p k, k ∈ S → k+p ∈ S → vflux (F.spot i p k) ≤ b)
    (two : ∀ i j p q k, k ∈ S → k+p ∈ S → k+q ∈ S → k+(p+q) ∈ S →
      vflux (F.arch i j p q k) ≤ c) :
    Bounds F.back S a (a^2*b) (a^2*c+2*a^3*b^2) := by
  have first (i : ι) (p k : Momentum) (hk : k ∈ S) (hp : k+p ∈ S) :
      vflux (F.vSpot i p k) ≤ a^2*b := by
    rw [Film.vSpot,flux_neg]
    exact (op_mul (op_mul (inv _ hp) (one i p k hk hp)) (inv k hk)).trans_eq (by ring)
  refine ⟨⟨ha,by positivity,by positivity⟩,inv,first,?_⟩
  intro i j p q k hk hp hq h
  have hpq : (k+p)+q ∈ S := by simpa [add_assoc] using h
  have hqp : (k+q)+p ∈ S := by simpa [add_assoc,add_comm q p] using h
  have t₁ := op_mul (first j q _ hp hpq) (one i p k hk hp)
  have t₂ := op_mul (first i p _ hq hqp) (one j q k hk hq)
  have t₃ := op_mul (inv _ h) (two i j p q k hk hp hq h)
  change vflux (-(_ * F.coupon k)) ≤ _
  rw [flux_neg]
  exact (op_mul ((flux_plus ..).trans (add_le_add ((flux_plus ..).trans (add_le_add t₁ t₂)) t₃))
    (inv k hk)).trans_eq (by ring)

/-- No sign or permutation of external momenta is inferred. On a region
containing each routed endpoint, assume the scalar inverse costs I, and that
the bare ghost vertices cost B and D. This computes the exact combinatorial
multiplicities in an upper bound on the regulated zero, one and two insertions. -/
theorem marked_ninth_regulator (G : Gauge) (μ : ℝ) (S : Set Momentum) {I B D : ℝ}
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (den : ∀ k ∈ S, soda μ k ≠ 0 ∧ ‖(soda μ k)⁻¹‖ ≤ I)
    (one : ∀ i p k, k ∈ S → k+p ∈ S → vflux ((quarry G).spot i p k) ≤ B)
    (two : ∀ i j p q k, k ∈ S → k+p ∈ S → k+q ∈ S → k+(p+q) ∈ S →
      vflux ((quarry G).arch i j p q k) ≤ D) :
    (∀ k ∈ S, vflux ((chisel G μ).tab k) ≤ μ^20*I^9) ∧
    (∀ i p k, k ∈ S → k+p ∈ S → vflux ((chisel G μ).spot i p k) ≤ 9*μ^20*I^10*B) ∧
    (∀ i j p q k, k ∈ S → k+p ∈ S → k+q ∈ S → k+(p+q) ∈ S →
      vflux ((chisel G μ).arch i j p q k) ≤ μ^20*(9*I^10*D+90*I^11*B^2)) := by
  have inv (k : Momentum) (hk : k ∈ S) : vflux ((cinder G μ).coupon k) ≤ I := by
    have ht : (cinder G μ).tab k = soda μ k • (1 : CompM (Foot G) (Foot G)) := by
      simp only [cinder,Film.plus,Pi.add_apply,bareQuarry,Film.cardF,soda,add_smul,Complex.ofReal_pow]
    rw [Film.coupon,ht,inverse_stamp _ (den k hk).1,flux_cost]
    exact (mul_le_of_le_one_right (norm_nonneg _) flux_one).trans (den k hk).2
  have inv1 : ∀ i p k, k ∈ S → k+p ∈ S → vflux ((cinder G μ).spot i p k) ≤ B := by
    simpa only [cinder,Film.plus,Pi.add_apply,Film.cardF,Pi.zero_apply,add_zero] using one
  have inv2 : ∀ i j p q k, k ∈ S → k+p ∈ S → k+q ∈ S → k+(p+q) ∈ S →
      vflux ((cinder G μ).arch i j p q k) ≤ D := by
    simpa only [cinder,Film.plus,Pi.add_apply,Film.cardF,Pi.zero_apply,add_zero] using two
  let m : ℂ := (μ^2 : ℝ)
  have hm : ‖m‖ = μ^2 := by simp [m,Real.norm_eq_abs]
  have computed := (((inverse_bounds (cinder G μ) hI hB hD inv inv1 inv2).weight m).nine).weight m
  have final : Bounds (chisel G μ) S (μ^20*I^9) (9*μ^20*I^10*B)
      (μ^20*(9*I^10*D+90*I^11*B^2)) := by
    rw [hm] at computed
    convert computed using 1 <;> first | rfl | ring
  exact ⟨final.tab,final.spot,final.arch⟩

/-- The two terms with a product of both endpoint phases in the bare ghost
vertex cancel for every complex momentum. -/
theorem bare_ghost_difference {G : Gauge} (i : Axis) (b u v : G.ColorIndex) (p k : Momentum) :
    (quarry G).spot (coord i,b) p k (vac,u) (vac,v) =
      (Exterior.q (-(k+p)) i - Exterior.q k i)*tintX b u v := by
  rw [recordStand]
  simp only [factor,Exterior.q]; ring

private lemma ghost_one_price (G : Gauge) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (i : Fslot G) (p k : Momentum) (h : ℝ),
      slug (Exterior.q k) ≤ h → slug (Exterior.q (-(k+p))) ≤ h →
      vflux ((quarry G).spot i p k) ≤ V*h := by
  let color := ∑ b : G.ColorIndex, ∑ x : G.ColorIndex, ∑ y : G.ColorIndex, ‖tintX b x y‖
  have ge (b x y : G.ColorIndex) : ‖tintX b x y‖ ≤ color :=
    (single_le_sum (fun t _ => norm_nonneg (tintX b x t)) (mem_univ y)).trans
      ((single_le_sum (s:=univ) (fun z _ => sum_nonneg (fun t _ => norm_nonneg (tintX b z t)))
        (mem_univ x)).trans (single_le_sum (s:=univ) (fun _ _ => sum_nonneg (fun _ _ =>
          sum_nonneg (fun _ _ => norm_nonneg _))) (mem_univ b)))
  have pos : 0 ≤ color := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨fest (Foot G) (Foot G)*(2*color),by positivity [fest_pos (α:=Foot G) (β:=Foot G)],?_⟩
  intro i p k h left right
  obtain ⟨a,b⟩ := i
  obtain ⟨i,rfl⟩ := axisEquiv.surjective a
  have hh := (slug_nonneg _).trans left
  apply (flux_fest _ (show 0 ≤ (h+h)*color by positivity) ?_).trans_eq (by ring)
  intro ⟨u,x⟩ ⟨v,y⟩
  change ‖(quarry G).spot (coord i,b) p k (u,x) (v,y)‖ ≤ _
  rw [vac_only u,vac_only v,bare_ghost_difference i b x y p k,norm_mul]
  exact mul_le_mul ((norm_sub_le ..).trans (add_le_add ((slug_atom _ i).trans right)
    ((slug_atom _ i).trans left))) (ge b x y) (norm_nonneg _) (add_nonneg hh hh)

private lemma ghost_two_price (G : Gauge) (R : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (i j : Fslot G) (p q k : Momentum),
      ‖p‖ ≤ R → ‖q‖ ≤ R → ‖k‖ ≤ R → vflux ((quarry G).arch i j p q k) ≤ V := by
  let F (y : Fslot G × Fslot G × Foot G × Foot G) (z : Momentum × Momentum × Momentum) :=
    (quarry G).arch y.1 y.2.1 z.1 z.2.1 z.2.2 y.2.2.1 y.2.2.2
  have cont y : Continuous (fun z => ‖F y z‖) := by
    apply Continuous.norm
    rw [continuous_iff_continuousAt]; intro ⟨p,q,k⟩
    let w := 1+‖p‖+‖q‖+‖k‖
    have fits (z : Momentum) (hz : ‖z‖ < w) : z ∈ strip w := fun i =>
      (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm _ i).trans_lt hz)
    have room : Boulevard w p q k := by
      refine ⟨⟨fits _ ?_, fits _ ?_, fits _ ?_⟩,⟨fits _ ?_, fits _ ?_, fits _ ?_⟩,fits _ ?_⟩ <;>
        dsimp [w] <;> linarith [norm_nonneg p,norm_nonneg q,norm_nonneg k,
          norm_add_le k p,norm_add_le k q,norm_add_le k (p+q),norm_add_le p q]
    exact ((quarry_p (G:=G) (σ:=w)).arch y.1 y.2.1 |>.shape room y.2.2.1 y.2.2.2).continuousAt
  choose A hA using fun y => ((isCompact_closedBall 0 R).image (cont y)).bddAbove
  let M := ∑ y, |A y|
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fest (Foot G) (Foot G)*M,mul_nonneg fest_pos hM,?_⟩
  intro i j p q k hp hq hk
  apply flux_fest _ hM; intro x y
  let label := (i,j,x,y)
  have inball : (p,q,k) ∈ closedBall (0 : Momentum × Momentum × Momentum) R := by
    simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using And.intro hp (And.intro hq hk)
  exact (hA label ⟨(p,q,k),inball,rfl⟩).trans ((le_abs_self _).trans
    (single_le_sum (fun y _ => abs_nonneg (A y)) (mem_univ label)))

/-- Physical insertion bounds on arbitrary sets of routed endpoints. The scalar
weight, gradient bounds, and a fixed momentum window suffice; there are no
remaining hypotheses about the bare marked ghost operators. -/
theorem routed_regulator_prices (G : Gauge) (R : ℝ) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ h : ℝ) (S : Set Momentum), 0 < μ → μ ≤ h →
      (∀ k ∈ S, ‖k‖ ≤ R ∧ h^2/H ≤ ‖soda μ k‖ ∧
        slug (Exterior.q k) ≤ H*h ∧ slug (Exterior.q (-k)) ≤ H*h) →
      (∀ k ∈ S, vflux ((chisel G μ).tab k) ≤ C*μ^2) ∧
      (∀ i p k, k ∈ S → k+p ∈ S → vflux ((chisel G μ).spot i p k) ≤ C*h) ∧
      (∀ i j p q k, k ∈ S → k+p ∈ S → k+q ∈ S → k+(p+q) ∈ S →
        vflux ((chisel G μ).arch i j p q k) ≤ C) := by
  obtain ⟨V,hV,first⟩ := ghost_one_price G
  obtain ⟨D,hD,second⟩ := ghost_two_price G (2*max R 0)
  let C := H^9+9*H^10*(V*H)+9*H^10*D+90*H^11*(V*H)^2
  have pos₁ : 0 ≤ 9*H^10*(V*H) := by positivity
  have pos₂ : 0 ≤ 9*H^10*D := by positivity
  have pos₃ : 0 ≤ 90*H^11*(V*H)^2 := by positivity
  have c₀ : H^9 ≤ C := by dsimp [C]; linarith [pow_nonneg hH.le 9]
  have c₁ : 9*H^10*(V*H) ≤ C := by dsimp [C]; linarith [pow_nonneg hH.le 9]
  have c₂ : 9*H^10*D+90*H^11*(V*H)^2 ≤ C := by dsimp [C]; linarith [pow_nonneg hH.le 9]
  refine ⟨C,(pow_nonneg hH.le 9).trans c₀,?_⟩
  intro μ h S hm mh endpoints
  have hh := hm.trans_le mh
  have den (k : Momentum) (hk : k ∈ S) : soda μ k ≠ 0 ∧ ‖(soda μ k)⁻¹‖ ≤ H/h^2 := by
    have lower := (endpoints k hk).2.1
    have pos := (show 0 < h^2/H by positivity).trans_le lower
    refine ⟨norm_pos_iff.mp pos,?_⟩
    rw [norm_inv,inv_le_iff_one_le_mul₀ pos,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hh)]
    linarith [((div_le_iff₀ hH).mp lower)]
  have one (i : Fslot G) (p k : Momentum) (hk : k ∈ S) (hp : k+p ∈ S) :=
    first i p k (H*h) (endpoints k hk).2.2.1 (endpoints _ hp).2.2.2
  have diff (p k : Momentum) (hk : k ∈ S) (hp : k+p ∈ S) : ‖p‖ ≤ 2*max R 0 := by
    have length := norm_sub_le (k+p) k
    rw [add_sub_cancel_left] at length
    linarith [(endpoints k hk).1,(endpoints _ hp).1,le_max_left R 0]
  have two (i j : Fslot G) (p q k : Momentum) (hk : k ∈ S) (hp : k+p ∈ S) (hq : k+q ∈ S)
      (_ : k+(p+q) ∈ S) := second i j p q k (diff p k hk hp) (diff q k hk hq)
        (by linarith [(endpoints k hk).1,le_max_left R 0,le_max_right R 0])
  obtain ⟨zero,single,double⟩ := marked_ninth_regulator G μ S
    (show 0 ≤ H/h^2 by positivity) (show 0 ≤ V*(H*h) by positivity) hD den one two
  have z : μ^20*(H/h^2)^9 ≤ H^9*μ^2 := by
    calc
      _ = (μ/h)^18*(H^9*μ^2) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ((div_le_one hh).mpr mh))
  have ratio : (μ/h)^20 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hh).mpr mh)
  have a : 9*μ^20*(H/h^2)^10*(V*(H*h)) ≤ (9*H^10*(V*H))*h := by
    calc
      _ = (μ/h)^20*((9*H^10*(V*H))*h) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ratio
  have b : μ^20*(9*(H/h^2)^10*D+90*(H/h^2)^11*(V*(H*h))^2) ≤ C := by
    calc
      _ = (μ/h)^20*(9*H^10*D+90*H^11*(V*H)^2) := by field_simp
      _ ≤ _ := (mul_le_of_le_one_left (by positivity) ratio).trans c₂
  exact ⟨fun k hk => (zero k hk).trans (z.trans (mul_le_mul_of_nonneg_right c₀ (sq_nonneg _))),
    fun i p k hk hp => (single i p k hk hp).trans (a.trans (mul_le_mul_of_nonneg_right c₁ hh.le)),
    fun i j p q k hk hp hq h => (double i j p q k hk hp hq h).trans b⟩

/-- The scalar formulas are the actual ghost film everywhere its inner
denominator is nonzero, including outside the original thin strip. -/
theorem ghost_tab_at_regular_momentum (G : Gauge) {μ : ℝ} {k : Momentum}
    (den : soda μ k ≠ 0) : (coring G μ).tab k = throneF G μ k := by
  have ht : (cinder G μ).tab k = soda μ k • (1 : CompM (Foot G) (Foot G)) := by
    simp only [cinder,Film.plus,Pi.add_apply,bareQuarry,Film.cardF,soda,add_smul,Complex.ofReal_pow]
  have first : (chert G μ).tab k = damp μ k • (1 : CompM (Foot G) (Foot G)) := by
    change ((μ^2:ℝ):ℂ) • ((cinder G μ).tab k)⁻¹ = _
    rw [ht,inverse_stamp _ den,smul_smul,Complex.ofReal_pow]; rfl
  have nine : (chisel G μ).tab k = satin μ k • (1 : CompM (Foot G) (Foot G)) := by
    change ((μ^2:ℝ):ℂ) • (tripleFilm (tripleFilm (chert G μ))).tab k = _
    rw [tripleBase,tripleBase,first,smul_pow,one_pow,smul_pow,one_pow,smul_smul,Complex.ofReal_pow]
    congr 1; unfold satin; ring
  change (quarry G).tab k + (chisel G μ).tab k = _
  rw [bareQuarry,nine,throneF,throne,add_smul]

/-- Bound for the entire physical one-loop ghost determinant trace, for all
routed endpoints admitting real centers of comparable weights. C is independent
of μ and of the chosen physical bed. -/
theorem physical_ghost_figure_on_centered_balls (G : Gauge) (R K : ℝ) (hK : 1 ≤ K)
    {σ A ε : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ (B : Bed) (w : Clip) (D : ℝ),
      B.metric.strip σ A → (∀ n, Floor B w n ε D) →
      ∀ (μ h : ℝ), 0 < μ → μ ≤ 1 → μ ≤ h → ∀ (S : Set Momentum),
      (∀ u ∈ S, ‖u‖ ≤ R ∧ ∃ x : Momentum, star x = x ∧
        h ≤ K*Real.sqrt (pebWeight x μ) ∧ Real.sqrt (pebWeight x μ) ≤ K*h ∧
        u ∈ ball x (d*Real.sqrt (pebWeight x μ))) →
      ∀ i j p k, k ∈ S → k+p ∈ S → k-p ∈ S →
        DifferentiableAt ℂ (fun z : Momentum × Momentum => (coring G μ).figure i j z.1 z.2) (p,k) ∧
        ‖(coring G μ).figure i j p k‖ ≤ C/h^2 := by
  obtain ⟨δ,U,pos,hU,inv⟩ := centered_gauge_ghost_inverses G hσ hA he
  let d := min δ (1/64)
  have hd : 0 < d := lt_min pos (by norm_num)
  let H := 2*K^2
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨V,hV,marked⟩ := routed_regulator_prices G R H hH
  obtain ⟨J,hJ,first⟩ := ghost_one_price G
  obtain ⟨E,hE,second⟩ := ghost_two_price G (2*max R 0)
  let P := U*K^2
  let W := J*H+V
  let Z := E+V
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let T := (Fintype.card (Foot G):ℝ)*(P*Z+2*P^2*W^2)
  refine ⟨d,2*T,hd,by dsimp [T]; positivity,?_⟩
  intro B w D metric floor μ h hm hm' mh S sets
  have hh := hm.trans_le mh
  have data (u : Momentum) (hu : u ∈ S) :
      (‖u‖ ≤ R ∧ h^2/H ≤ ‖soda μ u‖ ∧ slug (Exterior.q u) ≤ H*h ∧
        slug (Exterior.q (-u)) ≤ H*h) ∧ vflux ((coring G μ).coupon u) ≤ P/h^2 ∧
      soda μ u ≠ 0 ∧ IsUnit ((coring G μ).tab u).det := by
    obtain ⟨cap,x,hx,lo,hi,inside⟩ := sets u hu
    let b := Real.sqrt (pebWeight x μ)
    have posb : 0 < b := Real.sqrt_pos.2 (peb_pos x hm)
    have bs : b^2 = pebWeight x μ := Real.sq_sqrt (peb_pos x hm).le
    have ds : d ≤ (1/64:ℝ) := min_le_right ..
    have wide : u ∈ ball x (δ*b) := ball_subset_ball (mul_le_mul_of_nonneg_right
      (min_le_left ..) posb.le) inside
    have short : ‖u-x‖ ≤ b/64 := by
      rw [mem_ball,dist_eq_norm] at inside
      exact inside.le.trans ((mul_le_mul_of_nonneg_right ds posb.le).trans_eq (by ring))
    obtain ⟨lower,_,qa,qb⟩ := centered_regulator_bounds hx hm hm' short
    have nz := norm_pos_iff.mp ((half_pos (peb_pos x hm)).trans_le lower)
    have pr := (inv B w D metric floor μ hm hm' x hx u wide).2.2.2
    have scale := pow_le_pow_left₀ hh.le lo 2
    change h^2 ≤ (K*b)^2 at scale
    rw [mul_pow,bs] at scale
    have growth : 2*b ≤ H*h := by
      change b ≤ K*h at hi
      have k2 : K ≤ K^2 := by nlinarith [mul_nonneg hK'.le (sub_nonneg.mpr hK)]
      dsimp [H]; nlinarith only [hi,mul_le_mul_of_nonneg_right k2 hh.le]
    refine ⟨⟨cap,(div_le_iff₀ hH).mpr ?_,qa.trans growth,qb.trans growth⟩,?_,nz,?_⟩
    · dsimp [H]; nlinarith only [scale,mul_le_mul_of_nonneg_right lower (sq_nonneg K)]
    · rw [Film.coupon,ghost_tab_at_regular_momentum G nz]
      apply pr.trans
      rw [div_le_div_iff₀ (peb_pos x hm) (sq_pos_of_pos hh)]
      dsimp [P]; nlinarith only [mul_le_mul_of_nonneg_left scale hU.le]
    · rw [ghost_tab_at_regular_momentum G nz]
      exact (inv B w D metric floor μ hm hm' x hx u wide).2.1
  obtain ⟨_,reg₁,reg₂⟩ := marked μ h S hm mh (fun k hk => (data k hk).1)
  have single (i : Fslot G) (p k : Momentum) (hk : k ∈ S) (hp : k+p ∈ S) :
      vflux ((coring G μ).spot i p k) ≤ W*(h+h) := by
    have q := first i p k (H*h) (data k hk).1.2.2.1 (data _ hp).1.2.2.2
    apply ((flux_plus ..).trans (add_le_add q (reg₁ i p k hk hp))).trans
    dsimp [W]; nlinarith only [mul_nonneg hW hh.le]
  intro i j p k hk hp hn
  have out : (k+p)+(-p) ∈ S := by simpa using hk
  have minus : k+-p ∈ S := by simpa only [sub_eq_add_neg] using hn
  have full : k+(-p+p) ∈ S := by simpa using hk
  have length := norm_sub_le (k+p) k
  rw [add_sub_cancel_left] at length
  have bound : ‖p‖ ≤ 2*max R 0 := by linarith [(sets k hk).1,(sets _ hp).1,le_max_left R 0]
  have pair := second i j (-p) p k (by simpa using bound) bound
    (by linarith [(sets k hk).1,le_max_left R 0,le_max_right R 0])
  have both := (flux_plus ..).trans (add_le_add pair (reg₂ i j (-p) p k hk minus hp full))
  have trace := figure_endpoint_bound (coring G μ) i j p k hh hh hP hZ
    (data _ hk).2.1 (data _ hp).2.1 (single i (-p) (k+p) hp out) (single j p k hk hp) both
  exact ⟨physical_ghost_joint_regular G μ i j p k (data _ hk).2.2.1 (data _ hp).2.2.1
    (data _ hn).2.2.1 (data _ hk).2.2.2 (data _ hp).2.2.2,trace.trans_eq (by dsimp [T]; ring)⟩

/-- The actual ghost determinant trace on a joint complex polydisc about
every physical real center, including real external shifts of order μ in
any direction. The internal momentum ranges over a fixed real window. -/
theorem physical_ghost_figure_polydisc (G : Gauge) (R K : ℝ) (hK : 0 ≤ K)
    {σ A ε : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ (B : Bed) (w : Clip) (D : ℝ),
      B.metric.strip σ A → (∀ n, Floor B w n ε D) →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (x s : Gaia), ‖x‖ ≤ R → ‖s‖ ≤ K*μ →
      let h := Real.sqrt (pebWeight (axes (exileE x)) μ)
      ∀ p z : Momentum, ‖p-axes (exileE s)‖ < d*h → ‖z-axes (exileE x)‖ < d*h →
      ∀ i j, DifferentiableAt ℂ (fun u : Momentum × Momentum => (coring G μ).figure i j u.1 u.2) (p,z) ∧
        ‖(coring G μ).figure i j p z‖ ≤ C/pebWeight (axes (exileE x)) μ := by
  let M := 1+K
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have posM : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨δ,C,hδ,hC,trace⟩ := physical_ghost_figure_on_centered_balls G (R+K+1) M hM hσ hA he
  let d := min (1/16:ℝ) (δ/(2*M))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  refine ⟨d,C,hd,hC,?_⟩
  intro B w D metric floor μ hm hm' x s hx hs
  let a (y : Gaia) := axes (exileE y)
  let h := Real.sqrt (pebWeight (a x) μ)
  have hh : 0 < h := Real.sqrt_pos.2 (peb_pos _ hm)
  have param : μ ≤ h := by
    calc
      μ = Real.sqrt (μ^2) := (Real.sqrt_sq hm.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by unfold pebWeight; linarith [sq_nonneg (shadeK (a x))])
  have hcap : h ≤ 5 := (real_center_weight (axes_real (exileE x)) hm hm').2.1
  have normA (y : Gaia) : ‖a y‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    change ‖((y i : ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le (p:=2) y i)
  let S : Set Momentum := {u : Momentum | ∃ y : Gaia, ‖y-x‖ ≤ K*μ ∧ ‖u-a y‖ < 2*d*h}
  have admissible (u : Momentum) (hu : u ∈ S) :
      ‖u‖ ≤ R+K+1 ∧ ∃ y : Momentum, star y = y ∧
        h ≤ M*Real.sqrt (pebWeight y μ) ∧ Real.sqrt (pebWeight y μ) ≤ M*h ∧
        u ∈ ball y (δ*Real.sqrt (pebWeight y μ)) := by
    obtain ⟨y,dist,near⟩ := hu
    have yx := torus_weight_comparable y x hm.le hK dist
    have xy := torus_weight_comparable x y hm.le hK ((norm_sub_rev x y).symm ▸ dist)
    change h ≤ M*Real.sqrt (pebWeight (a y) μ) at xy
    have ys : ‖y‖ ≤ R+K := by linarith [norm_le_norm_sub_add y x,mul_le_of_le_one_right hK hm']
    have width : 2*d*h ≤ 1 := by
      have b := mul_le_mul (min_le_left (1/16:ℝ) (δ/(2*M))) hcap hh.le (by norm_num)
      change d*h ≤ _ at b; linarith
    refine ⟨by linarith [norm_le_norm_sub_add u (a y), normA y], a y,axes_real _,xy,yx,?_⟩
    rw [mem_ball,dist_eq_norm]
    apply near.trans_le
    have dM := (le_div_iff₀ (show 0 < 2*M by positivity)).mp (min_le_right (1/16:ℝ) (δ/(2*M)))
    change d*(2*M) ≤ δ at dM
    nlinarith only [mul_le_mul_of_nonneg_left xy (show 0 ≤ 2*d by positivity),
      mul_le_mul_of_nonneg_right dM (Real.sqrt_nonneg (pebWeight (a y) μ))]
  dsimp only
  intro p z hp hz i j
  change ‖p-a s‖ < d*h at hp
  change ‖z-a x‖ < d*h at hz
  have zmem : z ∈ S := ⟨x,by simpa using mul_nonneg hK hm.le,by linarith [mul_pos hd hh]⟩
  have plus : a (x+s) = a x+a s := by ext i; change ((x i + s i : ℝ):ℂ) = _; push_cast; rfl
  have minus : a (x-s) = a x-a s := by ext i; change ((x i - s i : ℝ):ℂ) = _; push_cast; rfl
  have zp : z+p ∈ S := by
    refine ⟨x+s,by simpa using hs,?_⟩
    rw [plus,show z+p-(a x+a s) = (z-a x)+(p-a s) by abel]
    exact (norm_add_le ..).trans_lt (by linarith)
  have zm : z-p ∈ S := by
    refine ⟨x-s,by simpa using hs,?_⟩
    rw [minus,show z-p-(a x-a s) = (z-a x)-(p-a s) by abel]
    exact (norm_sub_le ..).trans_lt (by linarith)
  have actual := trace B w D metric floor μ h hm hm' param S admissible i j p z zmem zp zm
  simpa only [h,Real.sq_sqrt (peb_pos (a x) hm).le] using actual

/-- All directional derivatives of the ghost Hessian at an actual real
external/internal pair. Directions in the two momenta may vary together. -/
theorem physical_ghost_figure_derivatives (G : Gauge) (R K : ℝ) (hK : 0 ≤ K)
    {σ A ε : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ (B : Bed) (w : Clip) (D : ℝ),
      B.metric.strip σ A → (∀ n, Floor B w n ε D) →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (x s : Gaia), ‖x‖ ≤ R → ‖s‖ ≤ K*μ →
      ∀ (u v : Momentum), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ (n : ℕ) i j,
      let h := Real.sqrt (pebWeight (axes (exileE x)) μ)
      ‖iteratedDeriv n (fun t : ℂ => (coring G μ).figure i j
        (axes (exileE s)+t • u) (axes (exileE x)+t • v)) 0‖ ≤
        n.factorial*(C/pebWeight (axes (exileE x)) μ)/(d*h)^n := by
  obtain ⟨δ,C,hδ,hC,cap⟩ := physical_ghost_figure_polydisc G R K hK hσ hA he
  refine ⟨δ/2,C,half_pos hδ,hC,?_⟩
  intro B w D metric floor μ hm hm' x s hx hs u v hu hv n i j
  let h := Real.sqrt (pebWeight (axes (exileE x)) μ)
  have hh : 0 < h := Real.sqrt_pos.2 (peb_pos _ hm)
  let r := (δ/2)*h
  have hr : 0 < r := mul_pos (half_pos hδ) hh
  let line (t : ℂ) := (axes (exileE s)+t • u, axes (exileE x)+t • v)
  have hol : Differentiable ℂ line := by unfold line; fun_prop
  have near (t : ℂ) (ht : t ∈ closedBall 0 r) (y : Momentum) (hy : ‖y‖ ≤ 1) (q : Momentum) :
      ‖q+t • y-q‖ < δ*h := by
    rw [mem_closedBall,dist_zero_right] at ht
    rw [add_sub_cancel_left,norm_smul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ht).trans_lt (by dsimp [r]; nlinarith [mul_pos hδ hh])
  have data (t : ℂ) (ht : t ∈ closedBall 0 r) := cap B w D metric floor μ hm hm' x s hx hs
    (line t).1 (line t).2 (near t ht u hu _) (near t ht v hv _) i j
  have diff (t : ℂ) (ht : t ∈ closedBall 0 r) : DifferentiableAt ℂ
      (fun b => (coring G μ).figure i j (line b).1 (line b).2) t :=
    DifferentiableAt.comp (f:=line) (g:=fun y : Momentum × Momentum => (coring G μ).figure i j y.1 y.2)
      t (data t ht).1 (hol t)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ⟨fun t ht => (diff t (ball_subset_closedBall ht)).differentiableWithinAt,
     fun t ht => (diff t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt⟩
    (fun t ht => (data t (sphere_subset_closedBall ht)).2)

#print axioms marked_ninth_regulator
#print axioms bare_ghost_difference
#print axioms routed_regulator_prices
#print axioms ghost_tab_at_regular_momentum
#print axioms physical_ghost_figure_on_centered_balls
#print axioms physical_ghost_figure_polydisc
#print axioms physical_ghost_figure_derivatives
end YM.OctoberShell

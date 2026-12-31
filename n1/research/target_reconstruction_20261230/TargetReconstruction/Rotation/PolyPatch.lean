import TargetReconstruction.Rotation.PolySplit

/-! # A local integral controls the centre value of polynomials of fixed degree -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

open MvPolynomial

abbrev Plane := ℝ × ℝ
def patch := Metric.closedBall (0 : Plane) (1/2)
def area : Measure Plane := volume.restrict patch

lemma patch_compact : IsCompact patch := isCompact_closedBall _ _
instance : IsFiniteMeasure area := ⟨by simpa [area] using patch_compact.measure_lt_top⟩
lemma in_patch : ∀ᵐ x ∂area, x ∈ patch := ae_restrict_mem patch_compact.measurableSet

def graph (x : Plane) : Dir := WithLp.toLp 2 ![x.1,x.2, Real.sqrt (1-x.1^2-x.2^2)]

lemma graph_cont : Continuous graph := by
  unfold graph
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma graph_norm {x : Plane} (hx : x ∈ patch) : ‖graph x‖ = 1 := by
  rw [patch, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hx
  have h : 0 ≤ 1-x.1^2-x.2^2 := by
    obtain ⟨⟨a,b⟩,c,d⟩ := hx
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d)]
  have a := norm_sum (graph x)
  rw [Fin.sum_univ_three] at a
  change x.1^2+x.2^2+Real.sqrt (1-x.1^2-x.2^2)^2 = ‖graph x‖^2 at a
  rw [Real.sq_sqrt h] at a
  nlinarith [norm_nonneg (graph x)]

lemma subst {d : ℕ} {p : MP} (hp : p.totalDegree ≤ d) (g : Fin 4 → MP)
    (hg : ∀ i, (g i).totalDegree ≤ 1) :
    ∃ Q : MP, Q.totalDegree ≤ d ∧ ∀ z, at' Q z = at' p (fun i => at' (g i) z) := by
  refine degree_ind (motive := fun n P => ∃ Q : MP, Q.totalDegree ≤ n ∧
    ∀ z, at' Q z = at' P (fun i => at' (g i) z)) ?_ ?_ ?_ hp
  · exact fun n a => ⟨C a, by simp, by simp [at']⟩
  · rintro n p q ⟨P,hP,h⟩ ⟨Q,hQ,k⟩
    refine ⟨P+Q,(totalDegree_add _ _).trans (max_le hP hQ), fun z => ?_⟩
    unfold at' at *
    rw [map_add,h,k,map_add]
  · rintro n p i ⟨P,hP,h⟩
    refine ⟨P*g i,(totalDegree_mul _ _).trans (Nat.add_le_add hP (hg i)),fun z => ?_⟩
    unfold at' at *
    rw [map_mul,h,map_mul,eval_X]

lemma scale {d : ℕ} {p : MP} (hp : p.totalDegree ≤ d) (r : ℝ) :
    ∃ Q : MP, Q.totalDegree ≤ d ∧ ∀ z, at' Q z = at' p (fun i => r * z i) := by
  obtain ⟨Q,hQ,h⟩ := subst hp (fun i => C (r:ℂ)*X i)
    (fun _ => (totalDegree_mul _ _).trans (by simp))
  exact ⟨Q,hQ,fun z => by simpa [at'] using h z⟩

private def val (p : MP) (x : Plane) := at' p (pt 1 0 (graph x))

private lemma val_cont (p : MP) : Continuous (val p) := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro i
  cases i using Fin.lastCases
  · simp only [pt_tm]; fun_prop
  · simp only [pt_sp]; have := graph_cont; fun_prop

private lemma val_mem (p : MP) : MemLp (val p) 1 area :=
  memLp_one_iff_integrable.mpr ((val_cont p).continuousOn.integrableOn_compact patch_compact)

private abbrev V (d : ℕ) := restrictTotalDegree (Fin 4) ℂ d

private def toL (d : ℕ) : V d →ₗ[ℂ] Lp ℂ 1 area where
  toFun p := (val_mem p).toLp _
  map_add' p q := by
    have h : val (↑(p+q) : MP) = val p + val q := by ext x; simp [val,at']
    simp only [h]
    exact MemLp.toLp_add (val_mem p) (val_mem q)
  map_smul' c p := by
    have h : val (↑(c • p) : MP) = c • val p := by
      funext x
      simp [val,at',smul_eq_C_mul]
    simp only [h, RingHom.id_apply]
    exact MemLp.toLp_const_smul c (val_mem p)

private def centre (d : ℕ) : V d →ₗ[ℂ] ℂ where
  toFun p := val p 0
  map_add' p q := by simp [val,at']
  map_smul' c p := by simp [val,at',smul_eq_C_mul]

private lemma centre_eq {d : ℕ} (p q : V d) (h : toL d p = toL d q) : centre d p = centre d q := by
  have ae : val p =ᵐ[area] val q := by
    have hp : ⇑(toL d p) =ᵐ[area] val p := (val_mem p).coeFn_toLp
    rw [h] at hp
    exact hp.symm.trans (val_mem q).coeFn_toLp
  change val p 0 = val q 0
  by_contra hn
  have nh := (isOpen_ne_fun (val_cont p) (val_cont q)).mem_nhds hn
  have nm := (volume : Measure Plane).measure_pos_of_mem_nhds
    (inter_mem nh (Metric.closedBall_mem_nhds (0:Plane) (by norm_num : (0:ℝ) < 1/2)))
  rw [EventuallyEq,ae_iff,area,Measure.restrict_apply (isOpen_ne_fun (val_cont p) (val_cont q)).measurableSet] at ae
  exact nm.ne' ae

private lemma centre_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MP, p.totalDegree ≤ d →
    ‖val p 0‖ ≤ C * ∫ x, ‖val p x‖ ∂area := by
  let T := toL d
  letI := T.finiteDimensional_range
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let L := LinearMap.toContinuousLinearMap ((centre d).comp g)
  refine ⟨‖L‖, L.opNorm_nonneg, fun p hp => ?_⟩
  let v : V d := ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  have h : T.rangeRestrict (g (T.rangeRestrict v)) = T.rangeRestrict v :=
    LinearMap.congr_fun hg _
  have h' : val p 0 = L (T.rangeRestrict v) := centre_eq v _ (congrArg Subtype.val h.symm)
  rw [h']
  apply (L.le_opNorm _).trans
  apply le_of_eq
  congr 1
  change ‖T v‖ = _
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(val_mem p).coeFn_toLp] with x hx using congrArg norm hx

private def lin (R : Dir ≃ₗᵢ[ℝ] Dir) (i : Fin 3) : MP :=
  ∑ j : Fin 3, C ((R (EuclideanSpace.single j 1) i) : ℂ) * X j.castSucc

private lemma eval_lin (R : Dir ≃ₗᵢ[ℝ] Dir) (i : Fin 3) (e : Dir) :
    at' (lin R i) (pt 1 0 e) = (R e i : ℂ) := by
  have he : ∑ j : Fin 3, e j • (EuclideanSpace.single j 1 : Dir) = e := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [← he]
  simp [lin,at', mul_comm]

lemma patch_bound (d : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : MP, p.totalDegree ≤ d →
    ∀ η : ℝ, ∀ R : Dir ≃ₗᵢ[ℝ] Dir,
    ‖at' p (tubePoint η (R (graph 0)))‖ ≤ M * ∫ x, ‖at' p (tubePoint η (R (graph x)))‖ ∂area := by
  obtain ⟨M,hM,k⟩ := centre_bound d
  refine ⟨M,hM,fun p hp η R => ?_⟩
  let g : Fin 4 → MP := Fin.snoc (fun i => C (I * Real.sinh η) * lin R i) (C (Real.cosh η : ℂ))
  have hg (i) : (g i).totalDegree ≤ 1 := by
    cases i using Fin.lastCases with
    | last => unfold g; rw [Fin.snoc_last]; simp
    | cast i =>
      unfold g
      rw [Fin.snoc_castSucc]
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (by simp)
  obtain ⟨Q,hQ,h⟩ := subst hp g hg
  have a (x : Plane) : val Q x = at' p (tubePoint η (R (graph x))) := by
    rw [val,h,tube_eq]
    congr 1
    funext i
    cases i using Fin.lastCases with
    | last => unfold g; rw [Fin.snoc_last,pt_tm,at',eval_C]
    | cast i =>
      unfold g
      rw [Fin.snoc_castSucc, pt_sp, at',map_mul,eval_C]
      exact congrArg _ (eval_lin R i (graph x))
  simpa only [a] using k Q hQ


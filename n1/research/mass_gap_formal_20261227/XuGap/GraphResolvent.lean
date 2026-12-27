import XuGap.GraphClosure

/-!
# One common resolvent preserves every remote graph
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {t u : ℝ}
    {R U : H →L[ℂ] H} {F : Module.End ℂ D}

theorem CoreInverse.paired (r : CoreInverse S t R) (s : CoreSkew S) (w : H × H) :
    ‖(R.prodMap R) w‖ ≤ ‖w‖ / t := by
  rw [le_div_iff₀ r.pos,mul_comm,Prod.norm_def,Prod.norm_def,
    mul_max_of_nonneg _ _ r.pos.le]
  exact max_le_max (r.le s w.1) (r.le s w.2)

theorem CoreInverse.transport (r : CoreInverse S t R) (p : CoreInverse S u U)
    (s : CoreSkew S) (ht : u ≤ t) (g : PreservesGraph R F) : PreservesGraph U F := by
  intro z hz
  let f : H × H → H × H := fun w =>
    (R.prodMap R) z + ((t-u : ℝ) : ℂ) • (R.prodMap R) w
  have ht' := r.pos
  have hu := p.pos
  let K := (t-u)/t
  have hk : 0 ≤ K := div_nonneg (sub_nonneg.mpr ht) ht'.le
  have hu' : K < 1 := (div_lt_one ht').mpr (by linarith)
  have c (x y : H × H) : dist (f x) (f y) ≤ K * dist x y := by
    simp only [f,dist_eq_norm_sub,add_sub_add_left_eq_sub,← smul_sub,← map_sub,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht)]
    refine (mul_le_mul_of_nonneg_left (r.paired s (x-y)) (sub_nonneg.mpr ht)).trans_eq ?_
    change (t-u) * (‖x-y‖ / t) = (t-u)/t * ‖x-y‖
    ring
  let w := (U.prodMap U) z
  have hh : f w = w := Prod.ext (r.identity p z.1).symm (r.identity p z.2).symm
  have estimate (n : ℕ) : dist (f^[n] 0) w ≤ K^n * dist 0 w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (show dist (f (f^[n] 0)) w ≤ K * dist (f^[n] 0) w from
        by simpa only [hh] using c (f^[n] 0) w).trans (mul_le_mul_of_nonneg_left ih hk)
  have l : Tendsto (fun n : ℕ => f^[n] 0) atTop (𝓝 w) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) estimate (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk hu').mul_const (dist 0 w))
  have keep : Set.MapsTo f (fieldGraph F : Set (H × H)) (fieldGraph F : Set (H × H)) :=
    fun _ hw => (fieldGraph F).add_mem (g hz) ((fieldGraph F).smul_mem _ (g hw))
  exact (fieldGraph_closed F).mem_of_tendsto l (Eventually.of_forall fun n =>
    (keep.iterate n) (fieldGraph F).zero_mem)

variable [CompleteSpace H]

theorem CoreInverse.preserves (p : CoreInverse S u U) (a : PowerCore N)
    (b : EnergyRegular N S) (s : CoreSkew S) (f : SmoothSmear N F)
    (e : Commute S F) : PreservesGraph U F := by
  obtain ⟨m,C,_,k⟩ := f
  obtain ⟨t,ht,hd,hg⟩ := ((eventually_ge_atTop u).and
    ((b.dense a s 0).and (b.dense a s m))).exists
  obtain ⟨R,r⟩ := s.inverse (p.pos.trans_le ht)
    (by simpa only [pow_zero,Module.End.one_apply] using hd)
  exact r.transport p s ht (r.graph a hg k e)

theorem CoreInverse.injective (r : CoreInverse S t R)
    (g : CoreInverse (-S) t (ContinuousLinearMap.adjoint R)) : Function.Injective R := by
  apply (injective_iff_map_eq_zero R).mpr
  intro x hx
  have h (z : D) : ⟪(z : H),x⟫_ℂ = 0 := by
    rw [← g.inverse z,ContinuousLinearMap.adjoint_inner_left,hx,inner_zero_right]
  have k : ⟪x,x⟫_ℂ = 0 := r.dense.induction_on (p := fun v => ⟪v,x⟫_ℂ = 0) x
    (isClosed_eq (by fun_prop) continuous_const) (fun z => h _)
  exact inner_self_eq_zero.mp k

#print axioms XuGap.CoreInverse.paired
#print axioms XuGap.CoreInverse.transport
#print axioms XuGap.CoreInverse.preserves
#print axioms XuGap.CoreInverse.injective

end XuGap

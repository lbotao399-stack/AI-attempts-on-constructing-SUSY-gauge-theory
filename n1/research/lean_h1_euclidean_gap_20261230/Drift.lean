import LineClustering

/-!
# A finite displacement from boosts with parameter tending to one

When the translations are r times d with r tending to infinity, take
the boost with Doppler factor 1+s/r. Its displacement converges even
if the directions d vary with r.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap

def drift (n : Spatial) (d : FourMomentum) : FourMomentum :=
  (-⟪d.2,n⟫_ℝ, (-d.1) • n)

theorem drift_nonzero (d : FourMomentum) (hd : d ≠ 0) :
    ∃ n : Spatial, ‖n‖ = 1 ∧ drift n d ≠ 0 := by
  obtain ⟨n,hn,hm,_⟩ := line_axis d hd
  refine ⟨n,hn,fun e => hm ?_⟩
  have z : ⟪d.2,n⟫_ℝ = 0 := neg_eq_zero.mp (congrArg Prod.fst e)
  have a : (-d.1) • n = 0 := congrArg Prod.snd e
  have h : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  exact sub_eq_zero.mpr ((neg_eq_zero.mp ((smul_eq_zero.mp a).resolve_right h)).trans z.symm)

theorem boost_displacement (n : Spatial) (d : FourMomentum) (s r : ℝ)
    (hr : r ≠ 0) (hu : 1+s/r ≠ 0) :
    let a := s*(d.1-⟪d.2,n⟫_ℝ)
    let b := -(s*(d.1+⟪d.2,n⟫_ℝ))/(1+s/r)
    rapidityMap n (1+s/r) (r • d) - r • d =
      ((a+b)/2, ((b-a)/2) • n) := by
  have h : r+s ≠ 0 := by
    have e : 1+s/r = (r+s)/r := by field_simp
    intro z
    exact hu (by rw [e,z,zero_div])
  dsimp only
  apply Prod.ext
  · simp only [rapidityMap,Prod.fst_sub,Prod.smul_fst,Prod.smul_snd,
      real_inner_smul_left,smul_eq_mul]
    field_simp
    ring
  · simp only [rapidityMap,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,
      smul_eq_mul,add_sub_cancel_left]
    congr 1
    field_simp
    ring

theorem drift_limit {I : Type*} {l : Filter I} {r : I → ℝ} {d : I → FourMomentum}
    {q : FourMomentum} (hr : Tendsto r l atTop) (hd : Tendsto d l (𝓝 q))
    (n : Spatial) (s : ℝ) :
    Tendsto (fun i => rapidityMap n (1+s/r i) (r i • d i) - r i • d i)
      l (𝓝 (s • drift n q)) := by
  have hu : Tendsto (fun i => 1+s/r i) l (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := s) |>.div_atTop hr)
  have e : Tendsto (fun i => ⟪(d i).2,n⟫_ℝ) l (𝓝 ⟪q.2,n⟫_ℝ) := hd.snd_nhds.inner (tendsto_const_nhds (x := n))
  have a := (hd.fst_nhds.sub e).const_mul s
  have b := ((hd.fst_nhds.add e).const_mul s).neg.div hu one_ne_zero
  have lim := ((a.add b).div_const 2).prodMk_nhds
    (((b.sub a).div_const 2).smul (tendsto_const_nhds (x := n)))
  have dlim : ((s*(q.1-⟪q.2,n⟫_ℝ) + -(s*(q.1+⟪q.2,n⟫_ℝ))/1)/2,
      ((-(s*(q.1+⟪q.2,n⟫_ℝ))/1 - s*(q.1-⟪q.2,n⟫_ℝ))/2) • n) = s • drift n q := by
    simp only [drift,Prod.smul_mk,smul_smul,smul_eq_mul]
    congr 1
    · ring
    · congr 1
      ring
  rw [dlim] at lim
  refine lim.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ)), hu.eventually_ne one_ne_zero]
    with i hi he
  exact (boost_displacement n (d i) s (r i) hi.ne' he).symm

#print axioms XuGap.drift
#print axioms XuGap.drift_nonzero
#print axioms XuGap.boost_displacement
#print axioms XuGap.drift_limit
end XuGap

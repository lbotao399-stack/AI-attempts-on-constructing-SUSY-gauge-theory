import CommonRing.OrdinaryLimit
import CommonRing.MeasuredColumns

/-! A combination of separated probes need only reproduce the vacuum on the
finitely many scalar Wilson columns. Such combinations always exist. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1600000

variable {V I E : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (O : WilsonTable E V) (s : V)
  (sep : Separated I V) (m : V →ₗ[ℂ] ℂ) (w : I →₀ ℂ)

def Calibrated : Prop :=
  ∀ j, (∑ i ∈ w.support, w i * sep.eval i (O.op j (1,0) s s)) = m (O.op j (1,0) s s)

theorem calibrated_exists : ∃ u : I →₀ ℂ, Calibrated O s sep m u := by
  let v := shellColumn (fun j => O.op j (1,0) s s)
  let L (i : I) := (sep.eval i).comp v
  have h : (⨅ i, LinearMap.ker (L i)) ≤ LinearMap.ker (m.comp v) := by
    intro x hx
    have e : v x = 0 := by
      apply sep.detects
      intro i
      rw [map_zero]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i)
    rw [LinearMap.mem_ker,LinearMap.comp_apply,e,map_zero]
  have a := FiniteDimensional.mem_span_of_iInf_ker_le_ker h
  rw [← Finsupp.range_linearCombination] at a
  obtain ⟨u,hu⟩ := a
  refine ⟨u,fun j => ?_⟩
  have e := LinearMap.congr_fun hu (Pi.single j 1)
  have hv : v (Pi.single j 1) = O.op j (1,0) s s := by
    simp [v,shellColumn,Pi.single_apply,ite_smul]
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,L,LinearMap.comp_apply,hv] using e

variable {O s sep m w}

theorem Calibrated.read (h : Calibrated O s sep m w) (t : ℝ) :
    (∑ i ∈ w.support, w i * sep.eval i (O.value s s (1,0) t)) =
      m (O.value s s (1,0) t) := by
  unfold Calibrated at h
  simp only [WilsonTable.value,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,← h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {ρ : SphereLaw} {α : Type} {G : SphereFlows α}
    [FiniteDimensional ℂ E] {A : AngleModes ρ G E} {L : I → ℝ → SpherePair V}

theorem Calibrated.limit (h : Calibrated O s sep m w)
    (weak : O.weak A sep L s s) {ξ : ℂ} (hm : ∀ c : FinitePart, m (O.collision c s) = ξ) :
    Tendsto (fun t => ∑ i ∈ w.support, w i * ρ.meanTest L s () i t) atTop (𝓝 ξ) := by
  have hi : Tendsto (fun t => m (O.value s s (1,0) t)) atTop (𝓝 ξ) := by
    apply part_converges
    intro c
    have k := c.scalar (c.expansion Finset.univ O.c (fun j => m (O.op j (1,0) s s)))
    simpa only [WilsonTable.collision,WilsonTable.value,map_sum,map_smul] using
      k.trans (by simpa only [WilsonTable.collision,map_sum,map_smul] using hm c)
  have hr (i : I) : Tendsto (fun t => w i * (ρ.meanTest L s () i t -
      sep.eval i (O.value s s (1,0) t))) atTop (𝓝 0) := by
    simpa only [WilsonTable.weak.scalar,WilsonTable.value,map_sum,map_smul,mul_zero] using
      (weak.scalar.rem () i).const_mul (w i)
  have he := (tendsto_finset_sum w.support (fun i _ => hr i)).add hi
  simp only [Finset.sum_const_zero,zero_add,mul_sub,Finset.sum_sub_distrib,h.read,
    sub_add_cancel] at he
  exact he

#print axioms XuGap.NativeSchwartz.Calibrated
#print axioms XuGap.NativeSchwartz.calibrated_exists
#print axioms XuGap.NativeSchwartz.Calibrated.read
#print axioms XuGap.NativeSchwartz.Calibrated.limit
end XuGap.NativeSchwartz

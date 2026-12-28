import CoverPair
import XuGap.ProductShell

/-!
# Ward transfer on the periodic complement

Use the local product-shell calculation of XuGap.ProductShell and
the germ and compact-cover proofs of XuGap.SeparatedChart and
XuGap.SeparatedSmear on the complement of every period diagonal.
All coordinates here are divided by the fixed side of P.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory Set Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {I E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {l : Filter α} {P : Separated I E} {M : MovingProbes P l}
    {ι : Type*} {ν : Filter ι} {k : ι → MagCoord × MagCoord → ℂ}

def CoverMotion (M : MovingProbes P l) (ν : Filter ι)
    (k : ι → MagCoord × MagCoord → ℂ) : Prop :=
  ∀ z ∈ offPeriods, ∃ U : Set (MagCoord × MagCoord), IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧
    ∀ᶠ i in ν, ∀ x ∈ U, ∃ D : MagCoord × MagCoord →L[ℝ] ℂ, HasFDerivAt (k i) D x ∧
      ∀ d, ∃ (n : ℕ) (a : Fin n → ProductShell M),
        (∀ j, (a j).w = 0) ∧ D d = ∑ j, (a j).left (a j).v

variable [l.NeBot] (a : CoverMotion M ν k)
include a

theorem constant_near {z : MagCoord × MagCoord} (hz : z ∈ offPeriods) :
    ∃ U ∈ 𝓝 z, ∀ᶠ i in ν, ∀ w ∈ U, k i w = k i z := by
  obtain ⟨U,o,c,u,h⟩ := a z hz
  refine ⟨U,o.mem_nhds u,?_⟩
  filter_upwards [h] with i hi
  have der (w) (hw : w ∈ U) : HasFDerivAt (k i) (0 : MagCoord × MagCoord →L[ℝ] ℂ) w := by
    obtain ⟨D,e,b⟩ := hi w hw
    have hd : D = 0 := by
      apply ContinuousLinearMap.ext
      intro d
      obtain ⟨n,p,ch,t⟩ := b d
      rw [t,Finset.sum_eq_zero (fun j _ => (p j).derivative (ch j))]
      rfl
    rwa [← hd]
  intro w hw
  exact c.is_const_of_fderivWithin_eq_zero
    (fun y hy => (der y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [fderivWithin_of_isOpen o hy,(der y hy).fderiv]) hw u

theorem constant_pair {x y : MagCoord × MagCoord} (hx : x ∈ offPeriods) (hy : y ∈ offPeriods) :
    ∀ᶠ i in ν, k i x = k i y := by
  letI := isPreconnected_iff_preconnectedSpace.mp offPeriods_connected.isPreconnected
  let g : offPeriods → Germ ν ℂ := fun z => Germ.ofFun (fun i => k i z.val)
  have q : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro z
    obtain ⟨U,u,e⟩ := constant_near a z.property
    have v := (continuous_subtype_val.tendsto z).eventually (eventually_mem_set.mpr u)
    filter_upwards [v] with w hw
    exact Germ.coe_eq.mpr (e.mono fun i hi => hi w hw)
  exact Germ.coe_eq.mp (q.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩)

theorem constant_compact {z : MagCoord × MagCoord} (hz : z ∈ offPeriods)
    {s : Set (MagCoord × MagCoord)} (c : IsCompact s) (d : s ⊆ offPeriods) :
    ∀ᶠ i in ν, ∀ x ∈ s, k i x = k i z := by
  have p (x : MagCoord × MagCoord) (hx : x ∈ s) :
      ∃ U ∈ 𝓝 x, ∀ᶠ i in ν, ∀ w ∈ U, k i w = k i z := by
    obtain ⟨U,u,e⟩ := constant_near a (d hx)
    refine ⟨U,u,?_⟩
    filter_upwards [e,constant_pair a (d hx) hz] with i hi eq
    exact fun w hw => (hi w hw).trans eq
  choose U u e using p
  obtain ⟨t,ht⟩ := c.elim_nhds_subcover' U u
  have r : ∀ᶠ i in ν, ∀ y : t, ∀ w ∈ U y.val y.val.property, k i w = k i z :=
    eventually_all.mpr fun y => e _ y.val.property
  filter_upwards [r] with i hi
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨b,hb⟩ := mem_iUnion.mp hy
  exact hi ⟨y,b⟩ x hb

theorem constant_reading [ν.NeBot] {S : MagneticScales} {K : ℕ} (hk : 0 < K)
    {u v : ℂ} (fixed : Tendsto (fun i => fixedIntegral S K (k i)) ν (𝓝 u))
    (unit : SeparatedSmear ν k 1 v) (apart : unit.s ⊆ offPeriods) :
    v = u / (profiles S K:ℂ) := by
  obtain ⟨z,hz⟩ := offPeriods_connected.nonempty
  have t : Tendsto (fun i => k i z) ν (𝓝 v) := by
    apply unit.reading.congr'
    filter_upwards [constant_compact a hz unit.compact apart] with i hi
    calc
      (∫ x, k i x * unit.φ x ∂unit.μ) = ∫ x, k i z * unit.φ x ∂unit.μ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases h : unit.φ x = 0
        · simp [h]
        · rw [hi x (unit.support h)]
      _ = k i z := by rw [integral_const_mul,unit.mass,Complex.ofReal_one,mul_one]
  have t' : Tendsto (fun i => k i z * (profiles S K:ℂ)) ν (𝓝 u) := by
    apply fixed.congr'
    filter_upwards [constant_compact a hz (active_compact K) (active_away K)] with i hi
    exact fixed_mass S K (k i) hi
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (profiles_positive S hk).ne')).mpr
    (tendsto_nhds_unique (t.mul_const _) t')

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.constant_near
#print axioms XuGap.MagneticGrid.constant_pair
#print axioms XuGap.MagneticGrid.constant_compact
#print axioms XuGap.MagneticGrid.constant_reading

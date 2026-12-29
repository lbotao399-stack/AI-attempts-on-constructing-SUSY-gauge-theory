import CommonRing.OrderedProbes
import XuGap.NativeFunctionalAQuotient947

/-! Test moving null representatives against the original centered readings. A positive lower bound may depend on the fixed physical period. -/
noncomputable section
open Filter Topology Set
open XuGap.NativeFunctionalAQuotient947
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000

variable {P N : Type*} {l : Filter P} {k : P → Filter N}

theorem ordered_nonempty [NeBot l] (hk : ∀ p, NeBot (k p)) :
    NeBot (l.bind fun p => (k p).map (Prod.mk p)) := by
  refine forall_mem_nonempty_iff_neBot.mp ?_
  intro s hs
  change ∀ᶠ p in l, ∀ᶠ n in k p, (p,n) ∈ s at hs
  obtain ⟨p,hp⟩ := hs.exists
  haveI := hk p
  obtain ⟨n,hn⟩ := hp.exists
  exact ⟨(p,n),hn⟩

theorem centered_vanish {D V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a : Filter D} {Z : D → ℝ} (raw A : D → V →ₗ[ℂ] ℂ) (W : D → ℂ)
    (x : D → V) (c : ℝ) (hc : 0 < c) (hZ : ∀ᶠ n in a, c ≤ Z n)
    (h : Tendsto (fun n => raw n (x n) - W n * A n (x n)) a (𝓝 0)) :
    Tendsto (fun n => centeredRead (Z n) (raw n) (A n) (W n) (x n)) a (𝓝 0) := by
  have ht : Tendsto (fun n => ‖raw n (x n) - W n * A n (x n)‖ / c) a (𝓝 0) := by
    simpa using h.norm.div_const c
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hZ] with n hn
  simp only [centeredRead,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  rw [mul_comm,← div_eq_mul_inv,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc.le.trans hn)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc hn

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem ordered_null [NeBot l] (hk : ∀ p, NeBot (k p))
    (L : I → P → N → E →ₗ[ℂ] ℂ) (B : I → P → E →ₗ[ℂ] ℂ) (A : I → E →ₗ[ℂ] ℂ)
    (inner : ∀ i y, ∀ᶠ p in l, Tendsto (fun n => L i p n y) (k p) (𝓝 (B i p y)))
    (outer : ∀ i y, Tendsto (fun p => B i p y) l (𝓝 (A i y)))
    (detect : ∀ y, (∀ i, A i y = 0) → y = 0)
    (x : P → N → E) (v : E) (b : I → P → ℂ)
    (matchAt : ∀ i, ∀ᶠ p in l, Tendsto (fun n => L i p n (x p n - v)) (k p) (𝓝 (b i p)))
    (vanish : ∀ i, Tendsto (b i) l (𝓝 0))
    (Z : P → N → ℝ) (raw mean : P → N → E →ₗ[ℂ] ℂ) (W : P → N → ℂ)
    (c : P → ℝ) (floor : ∀ᶠ p in l, 0 < c p ∧ ∀ᶠ n in k p, c p ≤ Z p n)
    (R : P → E →ₗ[ℂ] ℂ) (F : E →ₗ[ℂ] ℂ)
    (fixed : ∀ y, ∀ᶠ p in l, Tendsto (fun n =>
      centeredRead (Z p n) (raw p n) (mean p n) (W p n) y) (k p) (𝓝 (R p y)))
    (limit : ∀ y, Tendsto (fun p => R p y) l (𝓝 (F y)))
    (cancel : ∀ᶠ p in l, Tendsto (fun n =>
      raw p n (x p n) - W p n * mean p n (x p n)) (k p) (𝓝 0)) :
    F v = 0 := by
  let t := l.bind fun p => (k p).map (Prod.mk p)
  haveI : NeBot t := ordered_nonempty hk
  let U (z : P × N) := centeredRead (Z z.1 z.2) (raw z.1 z.2) (mean z.1 z.2) (W z.1 z.2)
  have move : Tendsto (fun z : P × N => x z.1 z.2 - v) t (𝓝 0) :=
    moving_separation (fun i (z : P × N) => L i z.1 z.2) A
      (fun i y => ordered_limit (a := fun p n => L i p n y) (inner i y) (outer i y))
      detect _ (fun i => ordered_limit (a := fun p n => L i p n (x p n - v))
        (matchAt i) (vanish i))
  have hmove : Tendsto (fun z : P × N => x z.1 z.2) t (𝓝 v) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_zero] using move.norm)
  have hu : ∀ y, Tendsto (fun z => U z y) t (𝓝 (F y)) :=
    fun y => ordered_limit (a := fun p n => U (p,n) y) (fixed y) (limit y)
  refine tendsto_nhds_unique (moving_probe (L := U) hu hmove) ?_
  refine ordered_limit (k := k) (l := l) (a := fun p n => U (p,n) (x p n))
    (b := fun _ => 0) ?_ tendsto_const_nhds
  filter_upwards [floor,cancel] with p hp hh
  exact centered_vanish (raw p) (mean p) (W p) (x p) (c p) hp.1 hp.2 hh

#print axioms XuGap.NativeSchwartz.ordered_nonempty
#print axioms XuGap.NativeSchwartz.centered_vanish
#print axioms XuGap.NativeSchwartz.ordered_null
end XuGap.NativeSchwartz

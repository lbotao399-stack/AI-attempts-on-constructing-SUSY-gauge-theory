import ChargeLimit.CubeLimits
import ChargeLimit.ChamberCover

/-! The actual strong dual of joint Schwartz space. The mesh estimate
gives uniform convergence on every von Neumann bounded set. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

open Bornology MeasureTheory

def grid (k : ℕ) (N : ℕ+) (a : ℝ) : 𝓢(Points k,ℂ) →L[ℂ] ℂ :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) • evaluateAt (sample a x)

theorem grid_apply (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) :
    grid k N a f = quadrature N a f := by
  rw [grid,sum_apply]
  rfl

lemma on_bounded {S : Set 𝓢(Points k,ℂ)} (hS : IsVonNBounded ℂ S) (d j : ℕ) :
    ∃ K : ℝ, ∀ f ∈ S, bound k d j f ≤ K := by
  obtain ⟨r,_,hr⟩ := (schwartz_withSeminorms ℂ (Points k) ℂ
    |>.isVonNBounded_iff_finset_seminorm_bounded.mp hS) (Finset.Iic (d+j,1))
  refine ⟨(2:ℝ)^(d+j)*r,fun f hf => ?_⟩
  simpa [bound,NNReal.smul_def] using!
    mul_le_mul_of_nonneg_left (hr f hf).le (show (0:ℝ) ≤ 2^(d+j) by positivity)

def integrate (k : ℕ) : 𝓢(Points k,ℂ) →L[ℂ] ℂ := by
  letI : (volume : Measure (Points k)).HasTemperateGrowth :=
    ⟨degree k,integrable_one_add_norm (E:=Points k) (μ:=volume) (r:=(degree k:ℝ))
      (by unfold degree; exact_mod_cast Nat.lt_succ_self _)⟩
  exact SchwartzMap.integralCLM ℂ volume

lemma integrate_apply (f : 𝓢(Points k,ℂ)) : integrate k f = ∫ x, f x := rfl

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u : ι → ℝ}

theorem Scaling.strong (h : Scaling l n u) (k : ℕ) :
    Tendsto (fun r => grid k (n r) (u r)) l
      (𝓝 (integrate k)) := by
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℂ) ℂ
    {S : Set 𝓢(Points k,ℂ) | IsVonNBounded ℂ S}).mpr
  intro S hS
  obtain ⟨K,hK⟩ := on_bounded hS (degree k) 1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := ((h.vanish (degree k) (j:=1) (by decide)).mul_const K).mul_const (mass k)
  rw [zero_mul,zero_mul] at ht
  filter_upwards [h.pos,h.spacing.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds hε)] with r hr hu he
  intro f hf
  change dist (integrate k f) (grid k (n r) (u r) f) < ε
  rw [dist_comm,dist_eq_norm,grid_apply,integrate_apply]
  exact lt_of_le_of_lt ((estimate (n r) 1 f hr hu.le).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hK f hf) (by unfold meshError; positivity))
    (mass_nonneg k))) he

theorem Scaling.along (h : Scaling l n u) {m : ℕ} {b : ι → ℂ} {w : ℂ}
    (hb : Tendsto b l (𝓝 w)) (T : 𝓢(Points m,ℂ) →L[ℂ] 𝓢(Points k,ℂ)) :
    Tendsto (fun r => b r • (grid k (n r) (u r)).comp T) l (𝓝 (w • (integrate k).comp T)) := by
  let F : (𝓢(Points k,ℂ) →L[ℂ] ℂ) →L[ℂ] (𝓢(Points m,ℂ) →L[ℂ] ℂ) := T.precomp ℂ
  exact hb.smul (F.continuous.continuousAt.tendsto.comp (h.strong k))

end ChargeLimit.Cubes

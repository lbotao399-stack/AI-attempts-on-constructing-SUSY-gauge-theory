import ChargeLimit.DiskIntegral
import ChargeLimit.TaylorRead

/-! Measurability of exact continuation from the countable samples.
This argument does not interchange any Taylor series with an
integral over sectors. -/
noncomputable section
open Filter MeasureTheory Metric Function
open scoped Topology
namespace ChargeLimit.Ordered
variable {S : Type*} [MeasurableSpace S] {P : Measure S}

lemma measurable_coefficients {a : S → ℕ → ℂ}
    (ha : ∀ n, AEStronglyMeasurable (fun s => a s n) P)
    (hl : ∀ᵐ s ∂P, ∀ k, Tendsto (divided^[k] (a s)) atTop (𝓝 (coefficient (a s) k)))
    (k : ℕ) : AEStronglyMeasurable (fun s => coefficient (a s) k) P := by
  have hd (k : ℕ) : ∀ n, AEStronglyMeasurable (fun s => divided^[k] (a s) n) P := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      have hm := aestronglyMeasurable_of_tendsto_ae atTop ih (hl.mono fun s h => h k)
      intro n
      simp only [iterate_succ_apply',divided,div_eq_mul_inv]
      exact ((ih n).sub hm).mul_const _
  exact aestronglyMeasurable_of_tendsto_ae atTop (hd k) (hl.mono fun s h => h k)

theorem measurable_read {a : S → ℕ → ℂ} {v : ℂ} {b : S → ℂ}
    (ha : ∀ n, AEStronglyMeasurable (fun s => a s n) P)
    (hl : ∀ᵐ s ∂P, Recovers (a s) v (b s)) : AEStronglyMeasurable b P := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun n s => ∑ j ∈ Finset.range n, v^j * coefficient (a s) j)
  · intro n
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (measurable_coefficients ha (hl.mono fun _ h => h.limits) j).const_mul _
  exact hl.mono fun _ h => h.series.tendsto_sum_nat

lemma node_disk (n : ℕ) : (node n:ℂ) ∈ disk := by
  rw [disk,mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (node_pos n)]
  exact node_lt n

variable {G : ℂ → S → ℂ}

theorem disk_measurable (hh : ∀ᵐ s ∂P, DifferentiableOn ℂ (G · s) disk)
    (hm : ∀ n, AEStronglyMeasurable (G (node n)) P) {v : ℂ} (hv : v ∈ disk) :
    AEStronglyMeasurable (G v) P := by
  rw [disk,mem_ball,dist_zero_right] at hv
  apply measurable_read (a:=fun s n => G (node n) s) (v:=v) hm
  exact hh.mono fun _ h => disk_read h hv

theorem disk_integrable (hh : ∀ᵐ s ∂P, DifferentiableOn ℂ (G · s) disk)
    (hm : ∀ n, AEStronglyMeasurable (G (node n)) P) (hb : Dominated P G)
    (v : ℂ) (hv : v ∈ disk) : Integrable (G v) P := by
  obtain ⟨r,b,hr,_,hi,he⟩ := hb v hv
  exact hi.mono' (disk_measurable hh hm hv) (he.mono fun _ h => h v (mem_closedBall_self hr.le))

theorem average_read (hh : ∀ᵐ s ∂P, DifferentiableOn ℂ (G · s) disk)
    (hm : ∀ n, AEStronglyMeasurable (G (node n)) P) (hb : Dominated P G)
    {v : ℂ} (hv : ‖v‖ < 1) :
    Recovers (fun n => ∫ s, G (node n) s ∂P) v (∫ s, G v s ∂P) :=
  disk_read (disk_integral (disk_integrable hh hm hb) hh hb) hv

end ChargeLimit.Ordered

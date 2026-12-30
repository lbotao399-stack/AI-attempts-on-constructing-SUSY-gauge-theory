import SectorRunning.LogRatio

/-! The actual two geometric sequences q and 2q after discarding a finite prefix. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

theorem Levels.of_geometric (a u : ℝ) (ha : 0 < a) (hu : 0 < u) (hlt : u < 1) :
    ∃ (l : Levels) (k : ℕ), (∀ n, l.d false n = a * u ^ (n+k)) ∧
      ∀ n, l.d true n = a * u ^ (2*(n+k)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hu.le hlt
  have hz := ht.const_mul a
  rw [mul_zero] at hz
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds zero_lt_one))
  let d := fun (i : Bool) (n : ℕ) => a * u ^ (if i then 2*(n+k) else n+k)
  have hp (i n) : 0 < d i n := mul_pos ha (pow_pos hu _)
  have hl (i n) : d i n < 1 := hk _ (by split <;> omega)
  have hd (i : Bool) : Tendsto (d i) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => if i then 2*(n+k) else n+k) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ _; split <;> omega) tendsto_id
    exact hz.comp hg
  have he (n : ℕ) : d true n = d false n ^ 2 / a := by
    simp only [d,if_true,Bool.false_eq_true,if_false,two_mul,pow_add]
    field_simp
    ring
  have hr : Tendsto (fun n => d true n / d false n) atTop (𝓝 0) := by
    have hf := (hd false).div_const a
    rw [zero_div] at hf
    refine hf.congr fun n => ?_
    have hh := (hp false n).ne'
    rw [he]
    field_simp
    ring
  have hlog := log_ratio ha (hp false) (hd false)
  simp_rw [← he] at hlog
  exact ⟨⟨d,fun i n => ⟨hp i n,hl i n⟩,hd,hr,hlog⟩,k,fun _ => rfl,fun _ => rfl⟩

#print axioms SectorRunning.Levels.of_geometric

end SectorRunning
end

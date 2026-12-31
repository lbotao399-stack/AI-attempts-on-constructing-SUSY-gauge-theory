import ChargeLimit.TimeStencil

/-! One-sided trace. The value on the other side of the
coincident-time slice can be arbitrary. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}

lemma diff_trace {α : Type*} {l : Filter α} {u v : α → ℝ}
    (a : ContinuousWithinAt f (Ici 0) 0) (b : Tendsto u l (𝓝[≥] 0))
    (c : Tendsto v l (𝓝[≥] 0)) (n : ℕ) :
    Tendsto (fun i => Δ n (u i) f (v i)) l (𝓝 (Δ n 0 f 0)) := by
  induction n generalizing v with
  | zero => exact a.tendsto.comp c
  | succ n ih =>
    have hd : Tendsto (fun i => v i + u i) l (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hh := (tendsto_nhdsWithin_iff.mp c).1.add (tendsto_nhdsWithin_iff.mp b).1
        simpa using hh
      · exact (c.eventually self_mem_nhdsWithin).mp
          ((b.eventually self_mem_nhdsWithin).mono fun i hi hi' => add_nonneg hi' hi)
    simp only [diff_succ,zero_add]
    exact (ih c).sub (ih hd)

theorem predict_trace {α : Type*} {l : Filter α} {u : α → ℝ}
    (a : ContinuousWithinAt f (Ici 0) 0) (b : Tendsto u l (𝓝[≥] 0)) (hn : 0 < n) :
    Tendsto (fun i => predict n (u i) f) l (𝓝 (f 0)) := by
  have hd := diff_trace a b (v:=fun _ => 0)
    (tendsto_const_nhdsWithin (show (0:ℝ) ∈ Ici 0 by simp)) n
  have he : Δ n 0 f 0 = 0 := by
    cases n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ n => simp [diff_succ]
  rw [he] at hd
  simpa only [predict,sub_zero] using (tendsto_const_nhds (x:=f 0)).sub hd

end ChargeLimit.VacuumSign

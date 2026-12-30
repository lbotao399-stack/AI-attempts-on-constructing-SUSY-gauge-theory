import Paper.GluinoStep
import Paper.GaugeGap
import Paper.Index

/-! # Step 7: the fluctuation integral -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator

/-- The constants can be weakened and the set of gauge fields can be made smaller. -/
lemma Controlled.mono {N : ℕ+} {σ : Type} [Fintype σ] [DecidableEq σ] {S S' : Set (GaugeField N)} {K : GaugeField N → Matrix (Lattice N × σ) (Lattice N × σ) ℂ}
    {c c' C C' r r' : ℝ} (h : Controlled S K c C r) (s : S' ⊆ S) (hc : c' ≤ c) (hC : C ≤ C') (C0 : 0 ≤ C) (r0 : 0 ≤ r) (hr : r ≤ r') : Controlled S' K c' C' r' := by
  have m : ∀ k : ℕ, C*r^k ≤ C'*r'^k := fun k => mul_le_mul hC (pow_le_pow_left₀ r0 hr k) (by positivity) (C0.trans hC)
  obtain ⟨w,a,b,d⟩ := h.determinant
  exact ⟨fun U hU x => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => by positivity)).trans (h.gap U (s hU) x),
    fun U hU p q => (h.decay U (s hU) p q).trans (m _),
    fun U hU => ⟨(h.propagator U (s hU)).1,fun p q => ((h.propagator U (s hU)).2 p q).trans (m _)⟩,
    w,fun U hU => a U (s hU),fun U hU x => (b U (s hU) x).trans hC,fun U hU V hV x R e => (d U (s hU) V (s hV) x R e).trans (m _)⟩

/-- **Step 7.** The lattice is divided into cells of side `b`. For each gauge field `U` there are two quadratic forms. `gaugeForm b U` belongs to
the small changes `exp (i A) U` of the gauge field. It is the second derivative of the Wilson action, plus the square of the change of the averages
over the cells, plus the square of `A` on the links of a tree in each cell, which fixes the gauge (parts 1 and 2). `gluinoForm b cut U` is the
gluino operator plus the square of the averages over the cells.

There are positive constants `ε, c, C` and `r < 1` that depend only on `b`. For every lattice whose side is a multiple of `b`, and all gauge fields with
`‖U_p - 1‖ ≤ ε` on every plaquette, both forms are `Controlled` (part 3): the real part of the form is at least `c`; its entries and those of
its inverse decay like `r ^ distance`; and its determinant is `exp (∑ x, w U x)`, where `w U x` is bounded by `C` and changes by at most `C * r ^ R`
when `U` is changed only at distance more than `R` from `x`. -/
theorem step07 {b : ℕ} (hb : 0<b) :
    (∀ (N : ℕ+) (U : GaugeField N) (A : LinkField N), gaugeEnergy b U A=deriv (deriv fun t => wilsonAction (bend A t U)) 0+
      ∑ x, ∑ i, (‖gaugeAverage b U A x i‖^2+open Classical in if TreeLink b x i then ∑ a, A (x,i,a)^2 else 0)) ∧
    (∀ (N : ℕ+) (U : GaugeField N) (z : Lattice N × Fin 4 × Fin 3 → ℂ),
      (star z ⬝ᵥ gaugeForm b U *ᵥ z).re=gaugeEnergy b U (fun p => (z p).re)+gaugeEnergy b U (fun p => (z p).im)) ∧
    ∃ ε c C r : ℝ, 0<ε ∧ 0<c ∧ 0<C ∧ 0<r ∧ r<1 ∧ ∀ N : ℕ+, b ∣ N.val →
      Controlled {U : GaugeField N | ∀ x i j, ‖(plaquette U x i j).val-1‖ ≤ ε} (gaugeForm b) c C r ∧
      ∀ cut : Lattice N, Controlled {U : GaugeField N | ∀ x i j, ‖(plaquette U x i j).val-1‖ ≤ ε} (gluinoForm b cut) c C r := by
  refine ⟨fun N U A => ?_,fun N U z => gaugeForm_energy b U z,?_⟩
  · unfold gaugeEnergy
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    rw [(average_generator b U A x i).norm_sq]
  obtain ⟨ε₁,c₁,e₁,p₁,G⟩ := gauge_gap hb
  obtain ⟨B,B0,D⟩ := gauge_decay hb
  obtain ⟨C₁,r₁,k₁,s₁,t₁,H⟩ := controlled_of_gap (Fin 4 × Fin 3) p₁ B0 (by norm_num : (0:ℝ)<1/2) (by norm_num)
  obtain ⟨ε₂,c₂,C₂,r₂,e₂,p₂,k₂,s₂,t₂,L⟩ := gluino_controlled hb
  refine ⟨min ε₁ (ε₂/2),min c₁ c₂,max C₁ C₂,max r₁ r₂,lt_min e₁ (by positivity),lt_min p₁ p₂,lt_max_of_lt_left k₁,lt_max_of_lt_left s₁,max_lt t₁ t₂,fun N hN => ⟨?_,fun cut => ?_⟩⟩
  · refine (H N {U : GaugeField N | Small ε₁ U} (gaugeForm b) (fun U hU => G N hN U hU) (fun U _ => (D N).1 U) fun U _ V _ => (D N).2 U V).mono
      (fun U hU x i j => (hU x i j).trans (min_le_left _ _)) (min_le_left _ _) (le_max_left _ _) k₁.le s₁.le (le_max_left _ _)
  · refine (L N hN cut).mono (fun U hU x i j _ => (adjoint_near _).trans ?_) (min_le_right _ _) (le_max_right _ _) k₂.le s₂.le (le_max_right _ _)
    linarith [(hU x i j).trans (min_le_right _ _)]
end Paper

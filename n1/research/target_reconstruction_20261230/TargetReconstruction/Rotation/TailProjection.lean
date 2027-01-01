import TargetReconstruction.Rotation.TailEstimate
import TargetReconstruction.Rotation.TailTensor

/-! The flux of the projected stress tensor is the sum of equal angular fluxes. -/

namespace TargetReconstruction.Rotation.Tail
open Matrix Complex MeasureTheory Paper
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {G : Points V} {T : Fin 4 → Fin 4 → V}
  {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
  {Γ : Finset Lift} {k : ℕ} {x : Fin k → Space} {r : ℝ}

def field (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V)
    (Γ : Finset Lift) (ρ σ : Fin 4) (x : Fin k → Space) (u : Fin k → V) : Tensor :=
  fun μ ν p => projected o Γ ρ σ
    (fun y v => G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) v)) x u

variable (ha : RightAngles o G) (hl : StressLaws o G T S n)
  (hg : IsSigns Γ) (hx : Function.Injective x) (hr : ∀ i μ, |x i μ| < r)

include ha hl hg hx hr in
private lemma expand (ρ σ : Fin 4) (u : Fin k → V) (μ ν : Fin 4)
    {p : Space} {κ : Fin 4} (hp : |p κ| = r) :
    field o G T Γ ρ σ x u μ ν p =
      ∑ q ∈ Γ, ((q.2 ρ * q.2 σ : ℝ) : ℂ) * (((q.2 μ * q.2 ν : ℝ) : ℂ) *
        G (k+1) (Fin.cons (turn q.2 p) x) (Fin.cons (T μ ν) u)) := by
  unfold field projected
  apply Finset.sum_congr rfl
  intro q hq
  have hs := ((hg q).mp hq).1
  have a := separate hx hr ((turn_abs hs p κ).trans hp)
  exact congrArg (((q.2 ρ * q.2 σ : ℝ) : ℂ) * ·) (covariance ha hl hg hq a u μ ν)

include ha hl hg hx hr in
lemma symmetric (ρ σ : Fin 4) (u : Fin k → V) {p : Space} {κ : Fin 4} (hp : |p κ| = r) :
    field o G T Γ ρ σ x u ρ σ p = field o G T Γ ρ σ x u σ ρ p := by
  rw [expand ha hl hg hx hr _ _ _ _ _ hp, expand ha hl hg hx hr _ _ _ σ ρ hp]
  apply Finset.sum_congr rfl
  intro q hq
  have a := separate hx hr ((turn_abs ((hg q).mp hq).1 p κ).trans hp)
  rw [first_null a (hl.symmetric ρ σ) u, mul_comm (q.2 σ) (q.2 ρ)]

include ha hl hg hx hr in
private lemma moment_eq (ρ σ : Fin 4) (u : Fin k → V) (μ : Fin 4)
    {p : Space} {κ : Fin 4} (hp : |p κ| = r) :
    moment (field o G T Γ ρ σ x u) ρ σ μ p =
      ∑ q ∈ Γ, (q.2 μ : ℂ) * angular G T ρ σ x u μ (turn q.2 p) := by
  unfold moment
  rw [expand ha hl hg hx hr _ _ _ μ σ hp, expand ha hl hg hx hr _ _ _ μ ρ hp,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hs := ((hg q).mp hq).1
  unfold angular
  simp only [Complex.ofReal_mul, show turn q.2 p ρ = q.2 ρ * p ρ from rfl,
    show turn q.2 p σ = q.2 σ * p σ from rfl]
  rcases hs ρ with a | a <;> rcases hs σ with b | b <;>
    simp only [a,b,Complex.ofReal_neg,Complex.ofReal_one] <;> ring

include ha hx hr in
private lemma integrable (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4) (u : Fin k → V)
    (μ : Fin 4) (s : Fin 4 → ℝ) (hr' : 0 < r) :
    IntegrableOn (fun z => jump (angular G T ρ σ x u) μ r (changeFace s μ z)) (box r) := by
  have ct (t : ℝ) (ht : |t| = r) :
      Continuous (fun z => angular G T ρ σ x u μ (face μ t (changeFace s μ z))) := by
    let f := fun z => face μ t (changeFace s μ z)
    have cf : Continuous f := (face_cont μ t).comp (by unfold changeFace; fun_prop)
    have cy : Continuous (fun z => (Fin.cons (f z) x : Fin (k+1) → Space)) := by
      apply continuous_pi
      intro i
      cases i using Fin.cases
      · simp only [Fin.cons_zero]
        exact cf
      · simp only [Fin.cons_succ]
        exact continuous_const
    have cg (ν : Fin 4) :
        Continuous (fun z => G (k+1) (Fin.cons (f z) x) (Fin.cons (T μ ν) u)) :=
      (ha.smooth _ _).continuousOn.comp_continuous cy
        (fun z => separate hx hr (κ := μ) (by simp [f, ht]))
    have cp (ν : Fin 4) : Continuous (fun z => (f z ν : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ ν).comp cf)
    exact ((cp ρ).mul (cg σ)).sub ((cp σ).mul (cg ρ))
  exact ((ct r (abs_of_pos hr')).sub (ct (-r) (by rw [abs_neg, abs_of_pos hr']))).continuousOn.integrableOn_Icc

include ha hl hg hx hr in
lemma projected_flux (ρ σ : Fin 4) (u : Fin k → V) (hr' : 0 < r) :
    let F := moment (field o G T Γ ρ σ x u) ρ σ
    (∀ μ, IntegrableOn (jump F μ r) (box r)) ∧
    fluxOut F 0 r = (Γ.card : ℂ) * fluxOut (angular G T ρ σ x u) 0 r := by
  let A := angular G T ρ σ x u
  let J := fun (μ : Fin 4) (q : Lift) (z : Coord) => jump A μ r (changeFace q.2 μ z)
  have hi (μ : Fin 4) (q : Lift) (_ : q ∈ Γ) : Integrable (J μ q) (volume.restrict (box r)) :=
    integrable ha hx hr T ρ σ u μ q.2 hr'
  have eq (μ : Fin 4) : jump (moment (field o G T Γ ρ σ x u) ρ σ) μ r =
      fun z => ∑ q ∈ Γ, J μ q z := by
    funext z
    unfold jump
    rw [moment_eq ha hl hg hx hr ρ σ u μ (κ := μ) (by simp [abs_of_pos hr']),
      moment_eq ha hl hg hx hr ρ σ u μ (κ := μ) (by simp [abs_of_pos hr']),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun q hq => jump_turn ((hg q).mp hq).1 A μ r z)
  constructor
  · intro μ
    rw [eq]
    exact integrable_finsetSum Γ (hi μ)
  · rw [flux_eq, flux_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [eq, integral_finsetSum Γ (hi μ)]
    calc
      _ = ∑ _q ∈ Γ, ∫ z in box r, jump A μ r z :=
        Finset.sum_congr rfl fun q hq => face_substitution ((hg q).mp hq).1 μ r (jump A μ r)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end
end TargetReconstruction.Rotation.Tail

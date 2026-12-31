import TargetReconstruction.FluxInputs.EndsTel
import TargetReconstruction.FluxInputs.EndsGrowth

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

set_option linter.unusedSectionVars false

/-- A field preserves rapid approximation of both the test and the input vector in the energy norms. -/
theorem fast_step (W : Wightman o T) (v : V) (f : Test) (L M : Module.End ℂ T.domain)
    (s : Finset (ℕ × ℕ)) (C : ℝ)
    (hb : ∀ g ψ, ‖L (T.field v g ψ)‖ ≤ C * sem s g * ‖M ψ‖)
    (ψ : T.domain) (u : ℕ → T.domain) (p : ℕ)
    (hu : Tendsto (fun R => rad R ^ p * ‖M (u R - ψ)‖) atTop (𝓝 0)) :
    Tendsto (fun R => rad R ^ p *
      ‖L (T.field v (trunc R f) (u R) - T.field v f ψ)‖) atTop (𝓝 0) := by
  have ht := ((sem_cont s).tendsto 0).comp (trunc_fast f p)
  have ht' : Tendsto (fun R => rad R ^ p * sem s (trunc R f - f)) atTop (𝓝 0) := by
    simp only [comp_def,map_zero,map_smul_eq_mul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (rad_pos _).le p)] at ht
    exact ht
  have lim := ((ht'.const_mul C).mul_const ‖M ψ‖).add
    ((((sem_cont s).tendsto f).comp (trunc_lim f)).const_mul C |>.mul hu)
  simp only [mul_zero,zero_mul,add_zero,comp_def] at lim
  refine squeeze_zero (fun R => mul_nonneg (pow_nonneg (rad_pos R).le _) (norm_nonneg _))
    (fun R => ?_) lim
  have a : T.field v (trunc R f - f) ψ = T.field v (trunc R f) ψ - T.field v f ψ := by
    simpa only [neg_one_smul, ← sub_eq_neg_add] using W.linear v (-1) f (trunc R f) ψ
  have e : T.field v (trunc R f) (u R) - T.field v f ψ =
      T.field v (trunc R f - f) ψ + T.field v (trunc R f) (u R - ψ) := by
    rw [a,map_sub]; abel
  rw [e,map_add]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hb _ _) (hb _ _))) (pow_nonneg (rad_pos R).le p)).trans_eq ?_
  ring

/-- Truncating a word costs less than every inverse power in norm. -/
theorem fast_word (W : Wightman o T) (reg : Regular T) (w : Word V) (ψ : T.domain) (p : ℕ) :
    Tendsto (fun R => rad R ^ p * ‖T.word (clip R w) ψ - T.word w ψ‖) atTop (𝓝 0) := by
  obtain ⟨E,_,hb,_⟩ := reg.bounds
  suffices ∀ n : ℕ, Tendsto
      (fun R => rad R ^ p * ‖(E^n) (T.word (clip R w) ψ - T.word w ψ)‖) atTop (𝓝 0) by
    simpa using this 0
  induction w with
  | nil => intro n; simp [clip]
  | cons e w ih =>
    intro n
    obtain ⟨N,hN⟩ := hb e.1
    obtain ⟨C,s,hs⟩ := hN n
    exact fast_step W e.1 e.2 (E^n) (E^(n+N)) s C hs _ _ p (ih _)

/-- In particular the words converge in norm. -/
theorem clip_lim (W : Wightman o T) (reg : Regular T) (w : Word V) (ψ : T.domain) :
    Tendsto (fun R => T.word (clip R w) ψ) atTop (𝓝 (T.word w ψ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using fast_word W reg w ψ 0

/-- The truncation error also disappears against a current acting on a fixed vector. -/
theorem fast_pair (W : Wightman o T) (reg : Regular T) (J : V) {h : ℕ → Test}
    (hh : IsChargeSequence h) (w : Word V) (ψ χ : T.domain) :
    Tendsto (fun R => ⟪T.word (clip R w) ψ, T.field J (h R) χ⟫_ℂ -
      ⟪T.word w ψ, T.field J (h R) χ⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨p,B,b⟩ := growth reg J hh χ
  have l := (fast_word W reg w ψ p).const_mul B
  rw [mul_zero] at l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_) l
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (b R) (norm_nonneg _)).trans_eq (by ring))

/-- A real cutoff commutes with taking the formal adjoint of a word. -/
theorem dagger_clip (o : Ops V) (w : Word V) (R : ℕ) :
    SectorIdentity.dagger o (clip R w) = clip R (SectorIdentity.dagger o w) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    have eq : SectorIdentity.conjugateTest (trunc R f) = trunc R (SectorIdentity.conjugateTest f) := by
      ext x
      change conj (↑(Boundary.bump Space ((len R)⁻¹ • x)) * f x) =
        ↑(Boundary.bump Space ((len R)⁻¹ • x)) * conj (f x)
      rw [map_mul,conj_ofReal]
    simp only [clip,List.map_cons,SectorIdentity.dagger,List.map_append,eq,List.map_nil] at ih ⊢
    rw [ih]

end
end TargetReconstruction.Flux.Ends

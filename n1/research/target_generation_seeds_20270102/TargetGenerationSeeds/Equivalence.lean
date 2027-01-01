import TargetGenerationSeeds.Projection

/-! Test high columns before forming the quotient. The approximating coefficients work simultaneously for the entire list. The converse lifts lower words, coefficient for coefficient. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
open TargetBareTransport (words)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
theorem before_quotient
    (h : PeriodicLaws o d T) (l : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w)
    {B : ℕ → Set X.R} :
    cutoffEstimate X c β φ ψ id B ↔ original W' (thetaPlus o) (image π B) := by
  constructor
  · rintro g k hk _ ⟨x,hx,rfl⟩ f U cf op cp ab sub L u
    obtain ⟨R,rfl,uR⟩ := lift_list u
    obtain ⟨C,s,cn,t,a⟩ := g k hk x hx f U cf op cp ab sub R uR
    refine ⟨C,s,t,?_⟩
    filter_upwards [a,t.eventually (eventually_gt_atTop 0)] with q gq sq
    obtain ⟨E,e,b⟩ := gq
    refine ⟨push π E,send_inside_sum π e,?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have r := (projection_iff h l hp hS hW st hl (mul_nonneg cn (Real.rpow_nonneg sq.le _))
      (z := fun w => error (x,f) E w)
      (fun w hw => error_future ab cf sub e (uR w hw))).mp b v hv
    rw [push_error] at r
    exact r
  · intro g k hk x hx f U cf op cp ab sub L u
    have mv : ∀ w ∈ L.map (words π), usable (image π B) U w := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact send_usable π (u v hv)
    obtain ⟨C,s,t,a⟩ := g k hk (π x) ⟨x,hx,rfl⟩ f U cf op cp ab sub _ mv
    refine ⟨|C|,s,abs_nonneg _,t,?_⟩
    filter_upwards [a,t.eventually (eventually_gt_atTop 0)] with q gq sq
    obtain ⟨E,e,b⟩ := gq
    obtain ⟨R,rfl,eR⟩ := lift_inside_sum e
    refine ⟨R,eR,?_⟩
    have nn := Real.rpow_nonneg sq.le (-(4/5 : ℝ))
    apply (projection_iff h l hp hS hW st hl (mul_nonneg (abs_nonneg C) nn)
      (z := fun w => error (x,f) R w)
      (fun w hw => error_future ab cf sub eR (u w hw))).mpr
    intro w hw
    rw [push_error]
    exact (b _ (List.mem_map_of_mem hw)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) nn)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.before_quotient

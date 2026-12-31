import ChargeLimit.Trace
import ChargeLimit.Domain

/-! Remove the algebraic domain assumption by exhibiting the domain
and transporting the fixed vacuum test, conservation and observables. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.CoreDomain
variable {T : QuantumTheory} (W : Kinematics T)

lemma incl_current (z y : ℂ) (μ α : Fin 4) (f : Test) (u : (model W).domain) :
    incl W ((model W).supercurrent z y μ α f u) = T.supercurrent z y μ α f (incl W u) := by
  simp only [QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,incl_field]

lemma incl_star (z y : ℂ) (μ α : Fin 4) (f : Test) (u : (model W).domain) :
    incl W (currentStar (model W) z y μ α f u) = currentStar T z y μ α f (incl W u) := by
  simp only [currentStar,dagger,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,incl_field]

theorem conservation {z y : ℂ} (h : conserved T z y) : conserved (model W) z y := by
  intro α F dF he
  apply LinearMap.ext
  intro u
  apply Submodule.inclusion_injective (sub W)
  change incl W _ = incl W _
  simp only [LinearMap.sum_apply,map_sum,incl_current,LinearMap.zero_apply,map_zero]
  rw [← LinearMap.sum_apply,h _ _ _ he,LinearMap.zero_apply]

lemma incl_both (A B : Op (model W)) (C D : Op T)
    (h : ∀ u, incl W (A u) = C (incl W u))
    (g : ∀ u, incl W (B u) = D (incl W u)) (v : (model W).domain) :
    incl W ((B*A + A*B) v) = (D*C + C*D) (incl W v) := by
  simp only [LinearMap.add_apply,Module.End.mul_apply,map_add,h,g]

lemma paired_reading (W' : Kinematics (model W)) (P : Paired (model W)) (R : Paired T)
    (h : ∀ f u, incl W (P.left f u) = R.left f (incl W u))
    (g : ∀ f u, incl W (P.right f u) = R.right f (incl W u)) :
    Cells.reading P W' = Cells.reading R W := by
  have he := incl_both W _ _ _ _ (h (standard 11)) (g (Cells.tile standard)) (vacuum W')
  exact congrArg (fun x : T.domain => (⟪T.vacuum,(x:T.H)⟫_ℂ).re) he

theorem reading (W' : Kinematics (model W)) (z y : ℂ) (α : Fin 2) :
    Cells.reading (currents W' z y α) W' = Cells.reading (currents W z y α) W :=
  paired_reading W W' _ _ (incl_current W z y 3 (Fin.castAdd 2 α))
    (incl_star W z y 3 (Fin.castAdd 2 α))

theorem trace (W' : Kinematics (model W)) (z y : ℂ) :
    Cells.trace W' z y = Cells.trace W z y :=
  Finset.sum_congr rfl fun α _ => reading W W' z y α

/-- Starting with an arbitrary invariant Wightman domain is harmless.
The weak limits hold on the domain we exhibit. No assertion on all
vectors of the input domain, nor on all energy-smooth vectors, follows. -/
theorem criterion (W₀ : SectorBase T) {z y : ℂ} (c : conserved T z y) :
    (∃! p : Charge (model W) × Charge (model W),
      LimitPair (kinBase (prior W W₀)) (conservation W c) p.1 p.2) ↔ Cells.trace W z y = 0 := by
  rw [Cells.charge_criterion (prior W W₀) (word_domain W W₀) (conservation W c),trace]

end ChargeLimit.Physical.CoreDomain

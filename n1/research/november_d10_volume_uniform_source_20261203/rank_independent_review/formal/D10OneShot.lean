import D10Path

/-! Endpoint rank losses and Hermitian path crossing for the unmultiplied
operator. The fixed-flux and flat endpoint counts are physical inputs. -/
namespace D10Review

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [TopologicalSpace X] [PreconnectedSpace X]

/-- Any continuous pin of endpoint rank at most q must leave a zero somewhere
on a preconnected parameter space, provided the bare Hermitian endpoints
differ by more than 2q. Gamma need only be injective for the last step. -/
theorem zero_of_rank_bounded_pin
    (gamma : V →L[ℂ] V) (hgamma : Function.Injective gamma)
    (D P : X → V →L[ℂ] V) (hD : Continuous D) (hP : Continuous P)
    (hermD : ∀ x, (gamma.toLinearMap.comp (D x).toLinearMap).IsSymmetric)
    (hermP : ∀ x, (gamma.toLinearMap.comp (P x).toLinearMap).IsSymmetric)
    (a b : X) (q : ℕ)
    (ra : Module.finrank ℂ (LinearMap.range (P a).toLinearMap) ≤ q)
    (rb : Module.finrank ℂ (LinearMap.range (P b).toLinearMap) ≤ q)
    (gap : inertia (gamma.toLinearMap.comp (D a).toLinearMap) + 2*q <
           inertia (gamma.toLinearMap.comp (D b).toLinearMap)) :
    ∃ x : X, ∃ v : V, v ≠ 0 ∧ (D x + P x) v = 0 := by
  let H : X → V →L[ℂ] V := fun x => gamma.comp (D x + P x)
  have contH : Continuous H :=
    ((ContinuousLinearMap.compL ℂ V V V gamma).continuous).comp (hD.add hP)
  have hermH (x : X) : (H x).toLinearMap.IsSymmetric := by
    change (gamma.toLinearMap.comp ((D x).toLinearMap + (P x).toLinearMap)).IsSymmetric
    rw [LinearMap.comp_add]
    exact (hermD x).add (hermP x)
  have diff : inertia (H a).toLinearMap ≠ inertia (H b).toLinearMap := by
    have h₁ := (inertia_gamma_pin_bounds gamma.toLinearMap
      (D a).toLinearMap (P a).toLinearMap q ra).1
    have h₂ := (inertia_gamma_pin_bounds gamma.toLinearMap
      (D b).toLinearMap (P b).toLinearMap q rb).2
    change inertia (gamma.toLinearMap.comp ((D a).toLinearMap + (P a).toLinearMap)) ≠
           inertia (gamma.toLinearMap.comp ((D b).toLinearMap + (P b).toLinearMap))
    omega
  obtain ⟨x, v, hv, hHv⟩ := zero_mode_of_inertia_ne H contH hermH a b diff
  exact ⟨x, v, hv, hgamma (hHv.trans gamma.map_zero.symm)⟩

/-- Specialization to the physical endpoint counts, with N the fine side and
M the terminal side. Matrix-level hypotheses have been pulled back to any
chosen connected path. The two endpoint fields can be fixed before P. -/
theorem one_shot_zero_of_flat_flux_counts
    (gamma : V →L[ℂ] V) (hgamma : Function.Injective gamma)
    (D P : X → V →L[ℂ] V) (hD : Continuous D) (hP : Continuous P)
    (hermD : ∀ x, (gamma.toLinearMap.comp (D x).toLinearMap).IsSymmetric)
    (hermP : ∀ x, (gamma.toLinearMap.comp (P x).toLinearMap).IsSymmetric)
    (flat flux : X) (N M : ℕ)
    (hrank : ∀ x, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) ≤ 12*M^4)
    (hflat : inertia (gamma.toLinearMap.comp (D flat).toLinearMap) = 6*N^4)
    (hflux : inertia (gamma.toLinearMap.comp (D flux).toLinearMap) =
             6*N^4 + 2*(12*M^4 + 1)) :
    ∃ x : X, ∃ v : V, v ≠ 0 ∧ (D x + P x) v = 0 := by
  apply zero_of_rank_bounded_pin gamma hgamma D P hD hP hermD hermP
    flat flux (12*M^4) (hrank flat) (hrank flux)
  rw [hflat, hflux]
  omega

#print axioms zero_of_rank_bounded_pin
#print axioms one_shot_zero_of_flat_flux_counts

end D10Review

import MassLift.Testing
import MassLift.DegreeThree
import LatticeDag.FieldNodes

/-! FreeLimit separates degree three by time-ordered pairs alone. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag Module
open LatticeDag.FieldNodes
open scoped ComplexConjugate SchwartzMap
variable {P : Programme} {E : Euclid P}

/-- The support calculation in FieldNodes.null_bound, isolated
before choosing the kernel to test. -/
theorem ordered_scale {r : ℝ} {g h h' : Test} (hr : 0 < r)
    (hg : HasCompactSupport g ∧ ∀ x ∈ tsupport g, 0 < x 0)
    (hh : ∀ x, h (r • x) = g x ∧ h' (flip (r • x)) = conj (g x)) :
    TimeOrdered ![h', h] := by
  have c := scaled_compact hr (fun x => (hh x).1) hg.1
  have p : ∀ x ∈ tsupport h, 0 < x 0 := fun x hx => by
    have := hg.2 _ (scaled_support hr (fun x => (hh x).1) x hx)
    simpa [hr] using this
  have e : (h' : E4 → ℂ) = (conj ∘ h) ∘ flip := by
    funext x
    have h1 := (hh (r⁻¹ • flip x)).2
    have h2 := (hh (r⁻¹ • flip x)).1
    rw [smul_inv_smul₀ hr.ne'] at h1 h2
    rw [flip_flip] at h1
    simp only [Function.comp, h1, h2]
  have c0 : HasCompactSupport (conj ∘ h) := c.comp_left (map_zero _)
  have ch : HasCompactSupport h' := by
    rw [e]
    exact c0.comp_homeomorph
      ⟨⟨flip, flip, flip_flip, flip_flip⟩, flip_continuous, flip_continuous⟩
  apply pair_ordered ch c
  intro x hx y hy
  rw [e] at hx
  have h1 := tsupport_preimage (conj ∘ h) flip_continuous hx
  have h2 := p _ (closure_mono (Function.support_comp_subset (map_zero _) _) h1)
  rw [flip_zero] at h2
  exact lt_trans (neg_pos.1 h2) (p _ hy)

def testedKernel (s : Selection P.R) : Submodule ℂ Label :=
  ⨅ j : Probe, LinearMap.ker (measurement s j)

/-- No assumption that the short-distance normalization T q is onto.
The elementary rank inequality permits a different T at every scale. -/
theorem rank_tested (fr : FreeLimit P E) (s : Selection P.R) (n : ℕ) :
    finrank ℂ ↥(testedKernel s ⊓ Label.dim n) ≤ finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
  obtain ⟨r, T, m, g, h, h', Γ, r0, -, -, hg, hh, lim, ker⟩ := fr s n
  let j (q : ℕ) (W : Label.dim n) (a : Fin m) : Probe :=
    ⟨(E.o s).star (T q W), h' q a, h q a, ordered_scale (r0 q) (hg a) (hh q a)⟩
  refine rank_dim (J := Label.dim n) _ _ T
    (fun q W => ∑ a, measurement s (j q W a) ∘ₗ (Label.dim n).subtype ∘ₗ T q)
    Γ ?_ (fun W V => ?_) (fun V hV => ker V (hV V))
  · intro q W V hV
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact Finset.sum_eq_zero fun a _ => LinearMap.mem_ker.1
      ((Submodule.mem_iInf _).1 hV (j q W a))
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact lim V W

def detector (s : Selection P.R) (j : Probe) : Third →ₗ[ℂ] ℂ :=
  measurement s j ∘ₗ (Label.dim 6).subtype

theorem separates (fr : FreeLimit P E) (s : Selection P.R) (V : Third)
    (hv : ∀ j, detector s j V = 0) : V = 0 := by
  have bound := rank_tested fr s 6
  rw [no_free_kernel, finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero] at bound
  have h : V.val ∈ testedKernel s ⊓ Label.dim 6 :=
    ⟨(Submodule.mem_iInf _).2 fun j => LinearMap.mem_ker.2 (hv j), V.property⟩
  rw [bound, Submodule.mem_bot] at h
  exact Subtype.ext h

#print axioms MassLift.ordered_scale
#print axioms MassLift.testedKernel
#print axioms MassLift.rank_tested
#print axioms MassLift.detector
#print axioms MassLift.separates

end MassLift
end

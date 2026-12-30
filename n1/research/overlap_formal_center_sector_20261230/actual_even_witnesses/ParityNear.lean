import Sector

/-! Near a positive-density field with four massless modes, the sign at
mass −1 excludes a single zero pair. Nonvanishing of the quadratic
coefficient also rules out more than four local modes. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Transport Actual1655.Spectral Filter Topology
namespace Actual1655.EvenFlux

variable {N : Side}

theorem density_interior (β : ℝ) (b : Faces N) (U : Bkg N) (hu : 0 < gaugeDensity β b U) :
    tsupport (gaugeDensity β b) ∈ 𝓝 U := by
  apply mem_of_superset ((gaugeDensity_cont β b).isOpen_support.mem_nhds
    (Function.mem_support.mpr hu.ne'))
  exact subset_closure

theorem parity_near (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (U : Bkg N)
    (hu : 0 < gaugeDensity β b U) (hk : kernelDim U 0 = 4) :
    ∀ᶠ V in 𝓝 U, ∃ k : ℕ, kernelDim V 0 = 4*k := by
  have mem := density_interior β b U hu
  have cap := support_cap β b sym U (mem_of_mem_nhds mem)
  have hu' : vacuum e U (-1) ≠ -1 := by
    rw [vacuum_sign e U cap n even,vacuum_one e U n even,zeroPairs,hk]
    norm_num
  have cont := (vacuum_cont β b sym n even e (-1)).continuousAt mem
  filter_upwards [eventually_mem_set.mpr mem,cont.eventually_ne hu'] with V hv hne
  have c := support_cap β b sym V hv
  change vacuum e V (-1) ≠ -1 at hne
  rw [vacuum_sign e V c n even,vacuum_one e V n even,mul_one] at hne
  rcases Nat.even_or_odd (zeroPairs V) with he | ho
  · obtain ⟨k,hk'⟩ := he
    exact ⟨k,by rw [nullity V c n even,hk']; omega⟩
  · exact (hne ho.neg_one_pow).elim

/-- Upper semicontinuity at any positive-density field, obtained from a
coefficient of the original Pfaffian. No continuous choice of modes is used. -/
theorem nullity_le_near (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (U : Bkg N)
    (hu : 0 < gaugeDensity β b U) :
    ∀ᶠ V in 𝓝 U, kernelDim V 0 ≤ kernelDim U 0 := by
  have mem := density_interior β b U hu
  have cap := support_cap β b sym U (mem_of_mem_nhds mem)
  have pos := coeff_leading e U cap n even
  have nz : coeffAt e (zeroPairs U) U ≠ 0 := by
    intro hz
    simp [hz] at pos
  have cont := (coeff_cont β b sym n even e (zeroPairs U)).continuousAt mem
  filter_upwards [eventually_mem_set.mpr mem,cont.eventually_ne nz] with V hv hne
  have c := support_cap β b sym V hv
  have le : zeroPairs V ≤ zeroPairs U :=
    le_of_not_gt fun gt => hne (coeff_below e V c n even _ gt)
  rw [nullity V c n even,nullity U cap n even]
  exact Nat.mul_le_mul_left 2 le

theorem nullity_near (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (U : Bkg N)
    (hu : 0 < gaugeDensity β b U) (hk : kernelDim U 0 = 4) :
    ∀ᶠ V in 𝓝 U, kernelDim V 0 = 0 ∨ kernelDim V 0 = 4 := by
  filter_upwards [parity_near β b sym n even e U hu hk,
    nullity_le_near β b sym n even e U hu] with V hp hl
  obtain ⟨k,h⟩ := hp
  omega

#print axioms density_interior
#print axioms parity_near
#print axioms nullity_le_near
#print axioms nullity_near
end Actual1655.EvenFlux

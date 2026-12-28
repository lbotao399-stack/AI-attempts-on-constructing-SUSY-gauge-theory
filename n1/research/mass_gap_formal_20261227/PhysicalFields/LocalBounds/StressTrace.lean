import LocalBounds.PhysicalHook

/-!
# Recovering the stress tensor from the symmetric mixed current

The Cartesian metric has signature (+---). The bispinor metric used in
D1 maps to half that metric. The physical tensor is the symmetric mixed
block minus its full Lorentz trace times the Cartesian metric, with the
same overall normalization. The identity is checked before projection.
-/

noncomputable section

namespace XuGap.StressTrace

open D1
open Hook (I)
open Continuum (Sector Motion Fields Currents hookTests)

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def trace (T : I → I → V) : V :=
  T 0 0 - T 1 1 - T 2 2 - T 3 3

def mixed (T : I → I → V) (i j : I) : V :=
  T i j - ((Hook.g i j : ℂ) / 3) • trace T

def recover (S : I → I → V) (i j : I) : V :=
  S i j - (Hook.g i j : ℂ) • trace S

def shift (S : Vec → Vec → V) : V :=
  -(S (0,0) (1,1) - S (0,1) (1,0) - S (1,0) (0,1) + S (1,1) (0,0))

theorem mixed_trace (T : I → I → V) : trace (mixed T) = (-1/3 : ℂ) • trace T := by
  norm_num [mixed, trace, Hook.g, Hook.sg, show (2 : I) ≠ 0 by decide, show (3 : I) ≠ 0 by decide]
  module

theorem recover_mixed (T : I → I → V) : recover (mixed T) = T := by
  funext i j
  rw [recover, mixed_trace, mixed]
  module

theorem mixed_recover (S : I → I → V) : mixed (recover S) = S := by
  have ht : trace (recover S) = (-3 : ℂ) • trace S := by
    norm_num [recover, trace, Hook.g, Hook.sg, show (2 : I) ≠ 0 by decide, show (3 : I) ≠ 0 by decide]
    module
  funext i j
  rw [mixed, ht, recover]
  module

theorem shift_eq (S : Vec → Vec → V) :
    shift S = (-2 : ℂ) • trace (cart2 S) := by
  have ii : Complex.I/2 * (Complex.I/2) = -1/4 := by
    rw [div_mul_div_comm, Complex.I_mul_I]
    norm_num
  simp [shift,trace,cart2,cart,smul_sub,smul_smul,ii]
  module

theorem metric (i j : I) :
    cart2 D1.g i j = (1/2 : ℂ) * (Hook.g i j : ℂ) := by
  have four : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    norm_num [cart2,cart,D1.g,D1.eps,Hook.g,Hook.sg,smul_eq_mul,Complex.I_mul_I,
      show (0 : I) ≠ 1 by decide,
      show (0 : I) ≠ 2 by decide,
      show (0 : I) ≠ 3 by decide,
      show (1 : I) ≠ 0 by decide,
      show (1 : I) ≠ 2 by decide,
      show (1 : I) ≠ 3 by decide,
      show (2 : I) ≠ 0 by decide,
      show (2 : I) ≠ 1 by decide,
      show (2 : I) ≠ 3 by decide,
      show (3 : I) ≠ 0 by decide,
      show (3 : I) ≠ 1 by decide,
      show (3 : I) ≠ 2 by decide]
  all_goals
    ring_nf
    norm_num [Complex.I_sq]

theorem cart_shift (S : Vec → Vec → V) (i j : I) :
    cart2 (fun u v => S u v + D1.g u v • shift S) i j = recover (cart2 S) i j := by
  let L : ℂ →ₗ[ℂ] V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (shift S)
  have a (u : Vec) : cart (fun v => D1.g u v • shift S) j = L (cart (D1.g u) j) :=
    (Cartesian.map_cart L (D1.g u) j).symm
  unfold cart2
  simp_rw [Cartesian.add, a, ← Cartesian.map_cart L]
  change cart2 S i j + cart2 D1.g i j • shift S = _
  rw [metric, shift_eq, recover, smul_smul,
    show (1/2 : ℂ) * (Hook.g i j : ℂ) * (-2) = -(Hook.g i j : ℂ) by ring,
    neg_smul, sub_eq_add_neg]
  rfl

theorem apply_recover (L : V →ₗ[ℂ] W) (S : I → I → V) (i j : I) :
    L (recover S i j) = recover (fun a b => L (S a b)) i j := by
  simp only [recover, trace, map_sub, map_smul]

variable {H τ Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Submodule ℂ H} {A : Superalgebra U}
  {s : Sector U} {m : Motion s} {B : Fields m hookTests Λ}

omit [CompleteSpace H] in
theorem corrected (M : PointMultiplet A V τ) (κ : ℝ) (i j : I) :
    cart2 (fzTensor M κ (shift (fzTensor M κ 0))) i j =
      recover (cart2 (fzTensor M κ 0)) i j := by
  rw [← cart_shift]
  simp only [fzTensor, smul_zero, add_zero]
  rfl

/-- Only the raw mixed tensor is compared with the measured stress.
The derivative and axial identities retain their original signs. -/
theorem primaries (M : PointMultiplet A V τ) (C : Currents B)
    (encode : Hook.S → τ) (κ : ℝ)
    (d : ∀ f ∈ Hook.compactTests, ∀ i x,
      tested M (encode f) (partialField M i x) = -tested M (encode (Hook.D i f)) x)
    (h : ∀ f ∈ Hook.compactTests, ∀ i j,
      tested M (encode f) (cart2 (fzTensor M κ 0) i j) =
        mixed (fun a b => (C.T a b f).act) i j)
    (a : ∀ f ∈ Hook.compactTests, ∀ j,
      tested M (encode f) (cart (D1.J M) j) = Hook.sg j • (C.J j f).act) :
    PhysicalHook.Primaries M C encode (fzTensor M κ (shift (fzTensor M κ 0))) := by
  refine ⟨d, ?_, a⟩
  intro f hf i j
  rw [corrected]
  change PhysicalHook.test M (encode f) (recover (cart2 (fzTensor M κ 0)) i j) = _
  rw [apply_recover]
  have e : (fun u v => PhysicalHook.test M (encode f) (cart2 (fzTensor M κ 0) u v)) =
      mixed (fun a b => (C.T a b f).act) := funext fun u => funext fun v => h f hf u v
  rw [e, recover_mixed]

end XuGap.StressTrace

#print axioms XuGap.StressTrace.mixed_trace
#print axioms XuGap.StressTrace.recover_mixed
#print axioms XuGap.StressTrace.mixed_recover
#print axioms XuGap.StressTrace.shift_eq
#print axioms XuGap.StressTrace.metric
#print axioms XuGap.StressTrace.cart_shift
#print axioms XuGap.StressTrace.apply_recover
#print axioms XuGap.StressTrace.corrected
#print axioms XuGap.StressTrace.primaries

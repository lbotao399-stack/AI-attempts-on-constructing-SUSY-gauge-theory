import TargetEnclosingTest.Quadratic

/-! On any plateau of the cutoff, the four-dimensional trace of the Hessian leaves exactly the translation vector. The entire hook vanishes there. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def Flat (V : I4 → Tst) (b : I4 → ℂ) (x : E4) : Prop :=
  ∀ j, ⇑(V j) =ᶠ[𝓝 x] parabola (b j)

variable {V : I4 → Tst} {b : I4 → ℂ} {x : E4}

theorem Flat.near (u : Flat V b x) : ∀ᶠ y in 𝓝 x, Flat V b y :=
  eventually_all.mpr fun j => eventually_eventually_nhds.mpr (u j)

theorem Flat.slope (u : Flat V b x) (i j k : I4) :
    d k (curl V i j) x = b j / 3 * delta k i - b i / 3 * delta k j := by
  rw [curl,map_sub]
  change d k (d i (V j)) x - d k (d j (V i)) x = _
  rw [hessian (u j),hessian (u i)]

theorem Flat.value (u : Flat V b x) (j : I4) : w V j x = b j := by
  unfold w
  rw [sum_apply]
  simp_rw [u.slope]
  rw [Finset.sum_sub_distrib]
  simp [delta]
  ring

theorem Flat.vanish (u : Flat V b x) (i j k : I4) : C V i j k x = 0 := by
  change (1/2 : ℂ) * ((3:ℂ) * d k (curl V i j) x -
    delta i k * w V j x + delta j k * w V i x) = 0
  rw [u.slope,u.value,u.value,delta_swap k i,delta_swap k j]
  ring

theorem Flat.support (u : Flat V b x) (i j k : I4) : x ∉ tsupport (C V i j k) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  exact u.near.mono fun _ h => h.vanish i j k

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Flat
#print axioms TargetEnclosingTest.Flat.near
#print axioms TargetEnclosingTest.Flat.slope
#print axioms TargetEnclosingTest.Flat.value
#print axioms TargetEnclosingTest.Flat.vanish
#print axioms TargetEnclosingTest.Flat.support

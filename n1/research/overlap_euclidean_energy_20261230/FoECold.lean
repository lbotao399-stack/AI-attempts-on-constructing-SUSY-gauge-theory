import FoEPos

/-!
# A fixed vector for the Euclidean operators is killed by the time generator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

variable {B : ℝ → T.H →L[ℂ] T.H}

theorem cold (b : Continuation T B) (v : T.U.smooth) (h : ∀ t, 0 < t → B t v = (v : T.H)) :
    T.U.P 0 v = 0 := by
  let w : T.H := T.U.gen axis v
  have l : Tendsto (fun t => ⟪w,B t w⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪w,w⟫_ℂ) :=
    tendsto_const_nhds.inner (b.boundary w)
  have k : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪w,B t w⟫_ℂ = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have s := vertical b w v (show 0 < t from ht)
    have z : (fun y : ℝ => ⟪w,B y v⟫_ℂ) =ᶠ[𝓝 t] fun _ => ⟪w,(v : T.H)⟫_ℂ := by
      filter_upwards [lt_mem_nhds (show 0 < t from ht)] with x hx
      rw [h x hx]
    have p := (s.congr_of_eventuallyEq z.symm).unique (hasDerivAt_const t ⟪w,(v : T.H)⟫_ℂ)
    exact (mul_eq_zero.mp p).resolve_left I_ne_zero
  have q : ⟪w,w⟫_ℂ = 0 := tendsto_nhds_unique l (tendsto_const_nhds.congr' (k.mono fun _ eq => eq.symm))
  have e : T.U.gen axis v = 0 := Subtype.ext (inner_self_eq_zero.mp q)
  unfold axis at e
  simp [PoincareRep.P,e]

#print axioms EuclideanEnergy.cold
end EuclideanEnergy

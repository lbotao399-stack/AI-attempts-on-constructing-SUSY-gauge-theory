import OsGlobalClaim

/-!
# Glue developments along two adjacent closed intervals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [Group K]
variable {f : G → K}

def Tracks (f : G → K) (p : I → G) (a : I → K) (r : I) : Prop :=
  ∀ t ≤ r, ∀ᶠ u in 𝓝 t, u ≤ r → a u = a t * f ((p t)⁻¹ * p u)

def Develops (f : G → K) (p : I → G) (a : I → K) : Prop :=
  a 0 = 1 ∧ ∀ t, ∀ᶠ u in 𝓝 t, a u = a t * f ((p t)⁻¹ * p u)

theorem track_glue {p : I → G} {r s : I} {a b : I → K}
    (lo : Tracks f p a r)
    (hi : ∀ t ∈ Icc r s, ∀ᶠ u in 𝓝 t, u ∈ Icc r s → b u = b t * f ((p t)⁻¹ * p u))
    (e : a r = b r) :
    Tracks f p (fun u => if u ≤ r then a u else b u) s := by
  let z := fun u => if u ≤ r then a u else b u
  have zl (u : I) (h : u ≤ r) : z u = a u := if_pos h
  have zr (u : I) (h : r ≤ u) : z u = b u := by
    by_cases m : u ≤ r
    · obtain rfl := le_antisymm m h
      exact (zl _ le_rfl).trans e
    · exact if_neg m
  intro t ts
  have l : ∀ᶠ u in 𝓝 t, u ≤ r → z u = z t * f ((p t)⁻¹ * p u) := by
    by_cases h : t ≤ r
    · filter_upwards [lo t h] with u k y
      rw [zl _ y, zl _ h]
      exact k y
    · filter_upwards [Ioi_mem_nhds (not_le.mp h)] with u k y
      exact False.elim ((not_le_of_gt k) y)
  have w : ∀ᶠ u in 𝓝 t, u ∈ Icc r s → z u = z t * f ((p t)⁻¹ * p u) := by
    by_cases h : r ≤ t
    · filter_upwards [hi t ⟨h,ts⟩] with u k y
      rw [zr _ y.1, zr _ h]
      exact k y
    · filter_upwards [Iio_mem_nhds (not_le.mp h)] with u k y
      exact False.elim ((not_le_of_gt k) y.1)
  filter_upwards [l,w] with u x y us
  exact (le_total u r).elim x (fun ur => y ⟨ur,us⟩)

#print axioms OsReflection.Tracks
#print axioms OsReflection.Develops
#print axioms OsReflection.track_glue
end OsReflection

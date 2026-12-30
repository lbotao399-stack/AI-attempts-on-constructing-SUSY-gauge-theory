import OsGlobalClaim

/-!
# Increment identities on a common open identity neighborhood
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K]
variable {f : G → K} {U : Set G}

structure Patch (f : G → K) (U : Set G) : Prop where
  opened : IsOpen U
  one : 1 ∈ U
  mul : ∀ a ∈ U, ∀ b ∈ U, f (a * b) = f a * f b

theorem neighborhood (q : LocalProduct f) : ∃ U, Patch f U := by
  change {p : G × G | f (p.1 * p.2) = f p.1 * f p.2} ∈ 𝓝 (1,1) at q
  obtain ⟨V,a,W,b,d⟩ := mem_nhds_prod_iff.mp q
  obtain ⟨U,h,o,j⟩ := mem_nhds_iff.mp (inter_mem a b)
  refine ⟨U,o,j,?_⟩
  intro x hx y hy
  exact d (a := (x,y)) ⟨(h hx).1,(h hy).2⟩

theorem patch_id (D : Patch f U) : f 1 = 1 := by
  have m := D.mul _ D.one _ D.one
  rw [one_mul] at m
  exact mul_left_cancel (m.symm.trans (mul_one _).symm)

theorem patch_increment (D : Patch f U) (a b c : G)
    (x : a⁻¹*b ∈ U) (y : b⁻¹*c ∈ U) : f (a⁻¹*b)*f (b⁻¹*c) = f (a⁻¹*c) := by
  rw [← D.mul _ x _ y, mul_assoc, mul_inv_cancel_left]

theorem near_increment [IsTopologicalGroup G] (D : Patch f U)
    {X : Type} [TopologicalSpace X] {p : X → G} (cp : Continuous p) (x : X) :
    ∀ᶠ y in 𝓝 x, (p x)⁻¹ * p y ∈ U := by
  have c : Continuous (fun y => (p x)⁻¹ * p y) := continuous_const.mul cp
  exact c.continuousAt.preimage_mem_nhds (D.opened.mem_nhds (by simpa using D.one))

theorem local_product : LocalCriterion := by
  intro G K _ _ _ _ f N hN m
  have c : Continuous (fun p : G × G => p.1 * p.2) := continuous_fst.mul continuous_snd
  have a : ∀ᶠ z : G × G in 𝓝 (1,1), z.1*z.2 ∈ N :=
    c.continuousAt.preimage_mem_nhds (by simpa using hN)
  unfold LocalProduct
  filter_upwards [prod_mem_nhds hN hN, a] with z hz h
  exact m _ hz.1 _ hz.2 h

#print axioms OsReflection.Patch
#print axioms OsReflection.neighborhood
#print axioms OsReflection.patch_id
#print axioms OsReflection.patch_increment
#print axioms OsReflection.near_increment
#print axioms OsReflection.local_product
end OsReflection

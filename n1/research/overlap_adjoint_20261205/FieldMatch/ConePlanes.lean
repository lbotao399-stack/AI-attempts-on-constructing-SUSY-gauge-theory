import ConeIterate

/-! # Reducing all curve directions to the six spacetime planes -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ → Momentum → G} {q : ℝ → ℂ} {w u : Momentum}
    {T : G →L[ℂ] ℂ} {D : Set (G →L[ℂ] ℂ)}

/-- The six independent planes suffice to generate every needed direction. -/
def cone_planes : Momentum →ₗ[ℝ] Momentum →ₗ[ℝ] Momentum → Momentum where
  toFun w := {
    toFun u := cone_generator w u
    map_add' := by
      intro u v
      funext x
      simp only [cone_generator,Pi.add_apply,inner_add_left]
      module
    map_smul' := by
      intro c u
      funext x
      simp only [cone_generator,Pi.smul_apply,real_inner_smul_left,RingHom.id_apply]
      module }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    funext x
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,
      cone_generator,inner_add_left]
    module
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro w
    funext x
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,
      cone_generator,real_inner_smul_left,RingHom.id_apply]
    module

theorem cone_span (L : Submodule ℝ (Momentum → Momentum))
    (h : ∀ i j : Fin 4, i < j →
      cone_generator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∈ L)
    (w u : Momentum) : cone_generator w u ∈ L := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have base (i j : Fin 4) : cone_planes (b i) (b j) ∈ L := by
    change cone_generator (b i) (b j) ∈ L
    simp only [b,EuclideanSpace.basisFun_apply]
    rcases lt_trichotomy i j with k|rfl|k
    · exact h _ _ k
    · have e (v : Momentum) : cone_generator v v = 0 := by
        funext x
        exact sub_self _
      rw [e]
      exact L.zero_mem
    have e (v z : Momentum) : cone_generator v z = -cone_generator z v := by
      funext x
      simp [cone_generator]
    rw [e]
    exact L.neg_mem (h _ _ k)
  have row (i : Fin 4) : cone_planes (b i) u ∈ L := by
    rw [← b.sum_repr u,map_sum]
    exact L.sum_mem fun j _ => by rw [map_smul]; exact L.smul_mem _ (base i j)
  change cone_planes.flip u w ∈ L
  rw [← b.sum_repr w,map_sum]
  exact L.sum_mem fun i _ => by rw [map_smul]; exact L.smul_mem _ (row i)

def cone_available (a : ℝ → Momentum → G) (T : G →L[ℂ] ℂ)
    (L : Submodule ℂ (G →L[ℂ] ℂ)) : Submodule ℝ (Momentum → Momentum) where
  carrier := {v | ∃ B ∈ L, ∀ᶠ t in atTop, ∀ x ∈ upper_cap,
    fderiv ℝ (fun y => T (a t y)) x (v x) = B (a t x)}
  zero_mem' := by
    refine ⟨0,L.zero_mem,Eventually.of_forall fun _ _ _ => ?_⟩
    simp
  add_mem' := by
    rintro v z ⟨B,b,r⟩ ⟨C,c,p⟩
    refine ⟨B+C,L.add_mem b c,?_⟩
    filter_upwards [r,p] with t hr hp
    intro x hx
    rw [Pi.add_apply,map_add,hr x hx,hp x hx,ContinuousLinearMap.add_apply]
  smul_mem' := by
    rintro k v ⟨B,b,r⟩
    refine ⟨(k:ℂ) • B,L.smul_mem _ b,?_⟩
    filter_upwards [r] with t hr
    intro x hx
    rw [Pi.smul_apply,map_smul,hr x hx,Complex.real_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul]

def six_planes (a : ℝ → Momentum → G) (L : Submodule ℂ (G →L[ℂ] ℂ)) : Prop :=
  ∀ T ∈ L, ∀ i j : Fin 4, i < j →
    cone_generator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∈ cone_available a T L

theorem cone_planes_action {L : Submodule ℂ (G →L[ℂ] ℂ)}
    (h : six_planes a L)
    (b : ∀ T ∈ L, ∀ t, ∀ v ∈ upper_cap, DifferentiableAt ℝ (fun x => T (a t x)) v)
    (w u : Momentum) : cone_action a L w u := by
  intro T hT
  obtain ⟨B,c,k⟩ := cone_span (cone_available a T L) (h T hT) w u
  refine ⟨B,c,?_⟩
  filter_upwards [k] with t ht
  exact fun v hv => ⟨_,(b T hT t v hv).hasFDerivAt,ht v hv⟩

#print axioms XuGap.EnergyUnits.cone_span
#print axioms XuGap.EnergyUnits.cone_planes_action

end EnergyUnits
end XuGap

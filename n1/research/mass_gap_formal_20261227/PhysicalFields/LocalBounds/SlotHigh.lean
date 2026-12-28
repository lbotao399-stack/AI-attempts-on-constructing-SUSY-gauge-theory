import LocalBounds.CenterGrade
import LocalBounds.DottedRead
/-! The high terms are read on the original labels. For each Casimir
component only a polynomial coefficient representation is used.
It is enough to know that the component belongs to its range. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}

def Compose.highInputs (T : SL2 → H ≃ₗᵢ[ℂ] H) (F : PointFamily m Λ)
    (read : ℝ → V →ₗ[ℂ] Op H) : Submodule ℂ V where
  carrier := {x | ∃ a ∈ highSpace T F, ∀ e, ∀ he : 0 < e, ∀ u v : H,
    ⟪u,read e x v⟫_ℂ = a (s.cut.core he.le u) (s.cut.core he.le v)}
  zero_mem' := ⟨0,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro x y ⟨b,hb,ex⟩ ⟨c,hc,ey⟩
    refine ⟨b+c,Submodule.add_mem _ hb hc,?_⟩
    intro e he u v
    simp only [map_add,ContinuousLinearMap.add_apply,inner_add_right,ex e he,ey e he,Pi.add_apply]
  smul_mem' := by
    rintro c x ⟨b,hb,ex⟩
    refine ⟨c • b,Submodule.smul_mem _ c hb,?_⟩
    intro e he u v
    simp only [map_smul,ContinuousLinearMap.smul_apply,inner_smul_right,ex e he,
      Pi.smul_apply,smul_eq_mul]

variable {k : ℕ} {P : slotArray (2*k+3) →ₗ[ℂ] V}

theorem Compose.slot_high_power (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : slotCovariant T M encode A) (stat : slotStatistics M encode A)
    (law : slotTensor A P) (z : Z) :
    P (slotPower (2*k+3) z) ∈ highInputs T F (readFromTests (samples_physical loc h)) := by
  obtain ⟨c,y,hy,rfl⟩ := spinor_scale (chart_normalized 0) z
  rw [slot_scale,map_smul]
  refine Submodule.smul_mem _ _ ?_
  let b := P (slotPower (2*k+3) y)
  have pure : pureSample M encode true b := stat true b (by
    rw [Continuum.sign,if_pos rfl,neg_one_smul]
    exact slot_power_central law ⟨k+1,by omega⟩ y)
  have wt := sample_spin_weight reg loc h T unit mul strong motion cov
    (ray_axis_unit hy) (slot_power_weight law hy) true
  rw [show ((↑(2*k+3:ℕ):ℝ)/2) = ((↑(k+1:ℕ):ℝ)+1/2) by push_cast; ring] at wt
  let i := label true b
  have top : extremalLabel T F i := ⟨(h _ _).1,_,k+1,ray_axis_unit hy,by omega,wt⟩
  refine ⟨fun u v => (F.point i).form u v,Submodule.subset_span ⟨i,top,rfl⟩,?_⟩
  intro e he u v
  change ⟪u,readFromTests _ e b v⟫_ℂ = _
  rw [sample_band_read loc h pure he,Point.matrix _ he]

theorem Compose.slot_high_range (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : slotCovariant T M encode A) (stat : slotStatistics M encode A)
    (law : slotTensor A P) (hx : x ∈ LinearMap.range P) :
    x ∈ highInputs T F (readFromTests (samples_physical loc h)) := by
  obtain ⟨y,rfl⟩ := hx
  exact slot_power_span _ Set.univ isOpen_univ Set.univ_nonempty P _
    (fun c _ => slot_high_power reg loc h T unit mul strong motion cov stat law (1,conj c)) y

def Compose.dottedCoefficients (A : SL2 →* (V ≃ₗ[ℂ] V)) (S : DottedSpin V Z) (b : V) : Prop :=
  ∀ k, S.component k b ≠ 0 → ∃ P : slotArray (2*k+3) →ₗ[ℂ] V,
    slotTensor A P ∧ S.component k b ∈ LinearMap.range P

theorem Compose.slot_high (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : slotCovariant T M encode A) (stat : slotStatistics M encode A)
    {S : DottedSpin V Z} {Q : Module.End ℂ V} (d : DottedFrame S z Q) (b : V)
    (act : ∃ r, ∀ y, d.act y = A r y) (parts : dottedCoefficients A S b) :
    highComponents T F (fun e => readFromTests (samples_physical loc h) e (d.higher b)) := by
  obtain ⟨r,hr⟩ := act
  obtain ⟨I,eq,_⟩ := dotted_parts d b
  have mem : d.higher b ∈ highInputs T F (readFromTests (samples_physical loc h)) := by
    rw [eq]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases a : S.component j b = 0
    · rw [a,map_zero]
      exact Submodule.zero_mem _
    obtain ⟨W,w,u⟩ := parts j a
    rw [hr]
    exact slot_high_range reg loc h T unit mul strong motion cov stat w (slot_orbit_range w r u)
  obtain ⟨a,ha,eq⟩ := mem
  exact high_space_read T ha (Eventually.of_forall eq)

#print axioms XuGap.Compose.slot_high_power
#print axioms XuGap.Compose.slot_high_range
#print axioms XuGap.Compose.slot_high
end XuGap

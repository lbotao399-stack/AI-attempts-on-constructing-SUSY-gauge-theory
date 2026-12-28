import LocalBounds.LocalPolynomial
import LocalBounds.Sector

/-!
# The same measurement estimate with polynomial variations

Only the fields in the physical net definition are enlarged.
The bounded algebras in every double cone remain unchanged.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Continuum (Motion Sector Generators Fields Tests Ops X Charges space box Apart)
open Compose

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

local notation "Op" H:max => H →L[ℂ] H
variable {H S Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup S] [Module ℝ S] {D : Submodule ℂ H} {s : Sector D}
  {m : Motion s} {t : Tests S} {g : Generators m} {F : Fields m t Λ}

private theorem norm_triangle {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)

private theorem moved_diamond {x y z : X} {r : ℝ} (h : z-y ∈ diamond x r) :
    z ∈ diamond (x+y) r := by
  unfold diamond at *
  simp only [mem_setOf_eq,Pi.sub_apply,Pi.add_apply,map_sub,map_add] at *
  rw [show z 0-(x 0+y 0) = z 0-y 0-x 0 by abel,
    show space z-(space x+space y) = space z-space y-space x by abel]
  exact h

private theorem box_in {r : ℝ} (hr : 0 < r) : box r ⊆ diamond 0 (3*r) := by
  intro z hz
  change |z 0| ≤ r ∧ ‖space z‖ ≤ r at hz
  simpa only [diamond,mem_setOf_eq,Pi.zero_apply,map_zero,sub_zero] using
    (show |z 0| + ‖space z‖ < 3*r by linarith [hz.1,hz.2])

private theorem union_in (x y : X) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ k : ℝ, 0 < k ∧ diamond x r ⊆ diamond x k ∧ diamond y t ⊆ diamond x k := by
  let k := r+t+|y 0-x 0|+‖space y-space x‖
  refine ⟨k,by unfold k; positivity,fun z hz => ?_,fun z hz => ?_⟩
  · change _ + _ < r at hz
    exact hz.trans_le (by unfold k; linarith [abs_nonneg (y 0-x 0),norm_nonneg (space y-space x)])
  · change _ + _ < t at hz
    change |z 0-x 0| + ‖space z-space x‖ < k
    unfold k
    linarith [abs_sub_le (z 0) (y 0) (x 0),norm_triangle (space z) (space y) (space x)]

private theorem time_in (x : X) {r t : ℝ} (ht : |t| ≤ r) :
    diamond (x + D3.timeVec t) r ⊆ diamond x (2*r) := by
  have zero : space (D3.timeVec t) = 0 := by
    ext i
    change t * (if (0:Fin 4) = i.succ then (1:ℝ) else 0) = 0
    simp [Ne.symm (Fin.succ_ne_zero i)]
  have time : D3.timeVec t 0 = t := by simp [D3.timeVec,D3.coord]
  intro z hz
  unfold diamond at *
  simp only [mem_setOf_eq,Pi.add_apply,time,map_add,zero,add_zero] at *
  have l := abs_sub_le (z 0) (x 0+t) (x 0)
  rw [add_sub_cancel_left] at l
  linarith

def Compose.polyNet (F : Fields m t Λ) (q : Charges g F.grade) (cyclic : F.EnergyCyclic)
    (locality : strong_local F) (ward : local_variation F q) :
    D3.PhysicalNet (vacuum g) q.physical F.grade.core where
  grading := F.grade.Γ
  grading_on _ := rfl
  invariant := grading_motion F cyclic (ground_fixed g)
  fields x r := gradedPoly F (diamond x r)
  full x r := F.bounded (diamond x r)
  directed x _ hr y _ ht := by
    obtain ⟨k,hk,hx,hy⟩ := union_in x y hr ht
    exact ⟨x,k,hk,Fields.isotony hx,Fields.isotony hy⟩
  covariance x r _ B hb y := by
    change m.U (-y) * B * m.U (- -y) ∈ F.bounded (diamond (x+y) r)
    rw [neg_neg]
    exact shift_bounded F y (fun _ hx => moved_diamond hx) hb
  isotony x _ _ _ ht := Fields.isotony (time_in x ht)
  generation x r _ := poly_generated F q x r
  cyclicFields K hc hΩ hi := F.cyclic_fields cyclic K hc hΩ fun r hr A ha => by
    obtain ⟨a,f,hf,rfl⟩ := ha
    exact hi 0 (3*r) (by positivity) _ (grade_generators F ⟨_,⟨a,f,hf.trans (box_in hr),rfl⟩,rfl⟩)
  locality_even _ _ _ _ _ _ sep B hb A ha he :=
    (locality _ _ (diamond_apart sep) B hb A (Fields.mem_observations.mpr ⟨ha,he⟩)).eq
  graded _ _ hr _ ha := variation_local F q ward hr ha
  dual _ _ _ _ ha := by
    obtain ⟨A,_,rfl⟩ := (domain_poly_iff F).mp ha.1
    exact ⟨_,A.pair⟩
  affiliated _ _ _ _ ha _ h := (polynomial_reduction F q ha.1 h).1

theorem Compose.poly_measure (F : Fields m t Λ) (q : Charges g F.grade) (cyclic : F.EnergyCyclic)
    (locality : strong_local F) (ward : local_variation F q) :
    D6.Measurement s.P (s.Ω : H)
      (fun r => D3.EvenLocal ((polyNet F q cyclic locality ward).probes 0 r)) D3.measurementCost :=
  D3.lift_measurement (charge_units q) (domain_of_sector s q.physical q.time.symm _)
    (polyNet F q cyclic locality ward) (fun _ => 0)

local notation "Test" => SchwartzMap Momentum ℂ
variable {φ : Fields m Continuum.hookTests Λ}

private theorem poly_on_smear (φ : Fields m Continuum.hookTests Λ) (q : Charges g φ.grade)
    (cyclic : φ.EnergyCyclic) (locality : strong_local φ) (ward : local_variation φ q)
    {r : ℝ} (hr : 0 < r) {A : Ops D} (ha : local_smear φ (diamond 0 r) A)
    (B : Op H) (hb : B ∈ (polyNet φ q cyclic locality ward).probes 0 r) :
    ∃ L : Op H, A.Reduces L B := by
  rcases ha with ha|⟨he,hl⟩
  · have m := (polyNet φ q cyclic locality ward).probe_graph (charge_units q).parity.symm hr
      (show A.act ∈ (polyNet φ q cyclic locality ward).fields 0 r from grade_generators φ ⟨_,ha,rfl⟩) B hb
    obtain ⟨L,hL⟩ := m
    exact ⟨L,fun z hz => (hL z hz).1,fun z hz => (hL z hz).2⟩
  refine ⟨B,?_⟩
  rcases hb with rfl|hb
  · change A.Reduces φ.grade.Γ φ.grade.Γ
    unfold Ops.Reduces
    rw [φ.grade.self,and_self]
    apply Ops.preserves_of_core
    intro x
    exact ⟨φ.grade.core x,rfl,congrArg (fun z : D => (z:H)) (DFunLike.congr_fun he.symm.eq x)⟩
  · apply hl
    exact Fields.commutant.mp fun C hc => hb _ (grade_generators φ ⟨C,hc,rfl⟩)

theorem Compose.poly_graph (φ : Fields m Continuum.hookTests Λ) (q : Charges g φ.grade)
    (cyclic : φ.EnergyCyclic) (locality : strong_local φ) (ward : local_variation φ q)
    {b : ℝ} (hb : 0 < b) (f : Test → Ops D)
    (member : ∀ r, 0 < r → ∀ a : Test, tsupport (⇑a) ⊆ Metric.ball 0 r →
      local_smear φ (diamond 0 (b*r)) (f a)) :
    (∀ a : Test, HasCompactSupport (⇑a) → ∀ x y : D,
       ⟪((f a).dagger.act x : H), (y : H)⟫_ℂ = ⟪(x : H), ((f a).act y : H)⟫_ℂ) ∧
      Affiliated ((polyNet φ q cyclic locality ward).probes 0) b (fun a => (f a).act) := by
  constructor
  · intro a _ x y
    have p := (f a).dagger.pair x y
    rwa [Continuum.Ops.involution] at p
  · intro r hr a ha B hB
    obtain ⟨L,h,hstar⟩ := poly_on_smear φ q cyclic locality ward (mul_pos hb hr)
      (member r hr a ha) B hB
    exact ⟨L,fun z hz => ⟨h z hz,hstar z hz⟩⟩

#print axioms XuGap.Compose.poly_measure
#print axioms XuGap.Compose.poly_graph
end XuGap

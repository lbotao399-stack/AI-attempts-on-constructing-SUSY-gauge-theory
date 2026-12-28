import NativeSquare
import XuGap.ActualNativeOrderedTransport

/-!
# One physical plaquette estimate controls all signed loops
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul)
open XuGap.ActualNativeSpinColorLift
variable {n : ℕ} [NeZero n]
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeHaarWeights (Index indexLength)

theorem around_next (A : Config n) (x : FlatSite n) (s t : Step) :
    around A x s t - 1 =
      nativeStep A x s *
      (around A (torusShift n x (stepVector s)) t (opposite s) - 1) *
      nativeStep A (torusShift n x (stepVector s)) (opposite s) := by
  rw [mul_sub,sub_mul,mul_one,native_cancel]
  congr 1
  simp only [around,gridPath,opposite_opposite,mul_one,shift_back,
    shift_ab x s t,mul_assoc]
  rw [native_cancel,mul_one]

theorem around_turn (A : Config n) (x : FlatSite n) (s t : Step) :
    ‖around A x s t - 1‖ ≤
      ‖around A (torusShift n x (stepVector s)) t (opposite s) - 1‖ := by
  rw [around_next]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (native_norm _ _ _)).trans ?_
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (native_norm _ _ _))

def loops (A : Config n) (δ : ℝ) : Prop :=
  ∀ x s t, ‖around A x s t - 1‖ ≤ δ

theorem step_orientations {P : Step → Step → Prop}
    (turn : ∀ s t, P t (opposite s) → P s t)
    (both : ∀ i j, P (i,true) (j,true)) (s t : Step) : P s t := by
  have a (i j : Fin 4) : P (i,false) (j,true) := turn (i,false) (j,true) (both j i)
  have b (i j : Fin 4) : P (i,false) (j,false) := turn (i,false) (j,false) (a j i)
  rcases s with ⟨i,_|_⟩ <;> rcases t with ⟨j,_|_⟩
  · exact b i j
  · exact a i j
  · exact turn (i,true) (j,false) (b j i)
  · exact both i j

theorem from_forward {δ : ℝ} {A : Config n}
    (b : ∀ (x : Site n) (i j : Fin 4),
      ‖around A (neutralSite n x) (turnStep (i,true)) (turnStep (j,true))-1‖ ≤ δ) :
    loops A δ := by
  have h (x : FlatSite n) (i j : Fin 4) :
      ‖around A x (turnStep (i,true)) (turnStep (j,true))-1‖ ≤ δ := by
    obtain ⟨y,rfl⟩ := (neutralSite n).surjective x
    exact b y i j
  let P (s t : Step) := ∀ x, ‖around A x (turnStep s) (turnStep t) - 1‖ ≤ δ
  have r (s t : Step) (p : P t (opposite s)) : P s t := by
    intro x
    refine (around_turn A x _ _).trans ?_
    rw [←turn_opposite]
    exact p _
  intro x s t
  obtain ⟨i,rfl⟩ := Function.Involutive.surjective turn_square s
  obtain ⟨j,rfl⟩ := Function.Involutive.surjective turn_square t
  exact step_orientations (P:=P) r (fun k l y => h y k l) i j x

theorem patch_loops (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (A : Config n),
      A ∈ patch (reference ε n) ((n:ℝ)⁻¹^4) → loops (seam A) (C*(n:ℝ)⁻¹^2) := by
  obtain ⟨C,h,b⟩ := around_price ε
  exact ⟨C,h,fun n _ A p => from_forward (b n A p)⟩

theorem read_comparison {δ : ℝ} {A : Config n} (hδ : 0 ≤ δ) (h : loops A δ)
    (x : FlatSite n) (z : Index) :
    ‖orderTransport n (nativeStep A) x z - gridPath n (nativeStep A) x (readPath z)‖ ≤
      2*δ*(indexLength z)^2 := by
  unfold orderTransport
  rw [←avgOrders_const (gridPath n (nativeStep A) x (readPath z)),←avgOrders_sub]
  refine avgOrders_norm _ _ (by positivity) ?_
  intro σ
  have e := gridPath_same_displacement n (nativeStep A) (native_norm A) δ hδ (native_cancel A)
    h x (orderWord z σ) (readPath z) ((orderWord_displacement z σ).trans (read_end z).symm)
  rw [orderWord_length,read_length] at e
  exact e.trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.around_next
#print axioms XuGap.MagneticGrid.around_turn
#print axioms XuGap.MagneticGrid.step_orientations
#print axioms XuGap.MagneticGrid.from_forward
#print axioms XuGap.MagneticGrid.patch_loops
#print axioms XuGap.MagneticGrid.read_comparison

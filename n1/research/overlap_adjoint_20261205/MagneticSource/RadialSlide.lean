import RadialLists

/-!
# A linear plaquette price when a single step is inserted into the normal word
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}

def spoke (A : Config n) (x : FlatSite n) := gridPath n (nativeStep A) x

theorem spoke_append (A : Config n) (x : FlatSite n) (l r : List Step) :
    spoke A x (l++r) = spoke A x l * spoke A (torusShift n x (displacement stepVector l)) r :=
  gridPath_append _ _ _ _ _

theorem spoke_norm (A : Config n) (x : FlatSite n) (l : List Step) : ‖spoke A x l‖ ≤ 1 :=
  gridPath_norm n _ (native_norm A) x l

theorem spoke_slide (p : 0 ≤ δ) (h : loops A δ) (x : FlatSite n) (r : List Step) (s : Step) :
    ‖spoke A x (r++[s]) - spoke A x (s::r)‖ ≤ (r.length:ℝ)*δ := by
  let U := fun z a => nativeStep A (torusShift n x z) a
  have e (z a) : U z a * U (z+stepVector a) (opposite a) = 1 := by
    unfold U
    rw [←torusShift_add,native_cancel]
  have b (z a t) : ‖pathTransport stepVector U z [a,t,opposite a,opposite t]-1‖ ≤ δ := by
    unfold U
    rw [←gridPath_lift]
    exact h _ _ _
  have k := XuGap.ActualMagneticSignedPaths.corner_swap_of_loop_chord U
    (fun _ _ => native_norm _ _ _) δ p e b
  have w := pathTransport_move_first stepVector U (fun _ _ => native_norm _ _ _) δ p k 0 r [] s
  unfold U at w
  simpa only [←gridPath_lift,torusShift_zero,List.append_nil] using w

theorem spoke_insert (p : 0 ≤ δ) (h : loops A δ) (x : FlatSite n) (l r : List Step) (s : Step) :
    ‖spoke A x ((l++r)++[s]) - spoke A x (l++s::r)‖ ≤ (r.length:ℝ)*δ := by
  rw [List.append_assoc,spoke_append _ _ l,spoke_append _ _ l (s::r),←mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (spoke_norm _ _ _)).trans
    (spoke_slide p h _ r s))

theorem spoke_cancel (A : Config n) (x : FlatSite n) (l r : List Step) (s : Step) :
    spoke A x (l++opposite s::s::r) = spoke A x (l++r) := by
  rw [spoke_append,spoke_append]
  congr 1
  let y := torusShift n x (displacement stepVector l)
  have e := native_cancel A y (opposite s)
  have t := shift_back y (opposite s)
  rw [opposite_opposite] at e t
  change gridPath n (nativeStep A) y _ = gridPath n (nativeStep A) y _
  rw [gridPath,gridPath,←mul_assoc,e,t,one_mul]

theorem spoke_edit (p : 0 ≤ δ) (h : loops A δ) (x : FlatSite n) (z : Index) (s : Step) :
    ‖spoke A x (shortest z ++ [s]) - spoke A x (shortest (z+stepVector s))‖ ≤
      indexLength z * δ := by
  obtain ⟨l,r,⟨a,b⟩|⟨a,b⟩⟩ := edit_shortest z s
  · rw [←shortest_length,a,b]
    exact (spoke_insert p h x l r s).trans
      (mul_le_mul_of_nonneg_right (by simp) p)
  · rw [←shortest_length,a,b,←spoke_cancel A x l r s,
      show l++opposite s::r=(l++[opposite s])++r by simp,
      show l++opposite s::s::r=(l++[opposite s])++s::r by simp]
    exact (spoke_insert p h x (l++[opposite s]) r s).trans
      (mul_le_mul_of_nonneg_right (by simp; linarith [Nat.cast_nonneg (α:=ℝ) l.length]) p)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spoke_append
#print axioms XuGap.MagneticGrid.spoke_norm
#print axioms XuGap.MagneticGrid.spoke_slide
#print axioms XuGap.MagneticGrid.spoke_insert
#print axioms XuGap.MagneticGrid.spoke_cancel
#print axioms XuGap.MagneticGrid.spoke_edit

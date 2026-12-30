import WilsonPatch.Alignment

/-!
# A normalized and paired lift from the measured Dirac residual
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}

structure Frame (M : Submodule ℂ (Fields n)) (u v : Fields n) : Prop where
  left : u ∈ M
  right : v ∈ M
  first : ‖u‖ = 1
  second : ‖v‖ = 1
  orth : ⟪v,u⟫_ℂ = 0
  skew : ⟪v,gridJ physicalJ u⟫_ℂ = 0

variable {u v : Fields n} {δ : ℝ} {M N : Submodule ℂ (Fields n)}

theorem align (p : Frame M u v) (stable : ∀ x ∈ N, gridJ physicalJ x ∈ N)
    (h : ‖(N.orthogonalProjection u : Fields n) - u‖ ≤ δ)
    (g : ‖(N.orthogonalProjection v : Fields n) - v‖ ≤ δ) (small : 7*δ < 1) :
    ∃ z w, Frame N z w ∧ ‖z-u‖ ≤ 14*δ ∧ ‖w-v‖ ≤ 14*δ := by
  have pos := (norm_nonneg _).trans h
  obtain ⟨a,f,e⟩ := normalize_near p.first h (by linarith)
  let z := a • (N.orthogonalProjection u : Fields n)
  let w := (N.orthogonalProjection v : Fields n)
  have hz : z ∈ N := N.smul_mem _ (N.orthogonalProjection u).prop
  have hw : w ∈ N := (N.orthogonalProjection v).prop
  have b : ‖w‖ ≤ 1 := (projection_contraction N v).trans_eq p.second
  have ht : remove_line z w ∈ N := N.sub_mem
    (N.sub_mem hw (N.smul_mem _ hz)) (N.smul_mem _ (stable _ hz))
  have r := remove_near p.first f b p.orth p.skew e g
  obtain ⟨c,t,d⟩ := normalize_near p.second r small
  obtain ⟨i,j⟩ := remove_orth f w
  refine ⟨z,c • remove_line z w,⟨hz,N.smul_mem _ ht,f,t,?_,?_⟩,?_,?_⟩
  · rw [inner_smul_left,i,mul_zero]
  · rw [inner_smul_left,j,mul_zero]
  · exact e.trans (by linarith)
  · exact d.trans_eq (by ring)

variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}

variable {s : Selection} {K : ℕ}

theorem to_kernel (g : ready s B n K) (d : Band A B)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (u : Fields n) (h : ‖bandDirac d.F u‖ ≤ s.ε/(192*n)*δ) :
    ‖((missing d.F).orthogonalProjection u : Fields n)-u‖ ≤ δ := by
  have a := (dirac_estimates s g d q).2.1 _
    ((missing d.F).sub_orthogonalProjection_mem_orthogonal u)
  rw [map_sub,kills_missing (band_graph d).1 _ ((missing d.F).orthogonalProjection u).prop,
    sub_zero,norm_sub_rev] at a
  have p := s.shift.1
  have pn := NeZero.pos n
  exact le_of_mul_le_mul_left (a.trans h) (by positivity)

theorem frame_lift (g : ready s B n K) (d : Band A B)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (p : Frame M u v)
    (a : ‖bandDirac d.F u‖ ≤ s.ε/(192*n)*δ) (b : ‖bandDirac d.F v‖ ≤ s.ε/(192*n)*δ)
    (small : 7*δ < 1) :
    ∃ z w, Frame (missing d.F) z w ∧ ‖z-u‖ ≤ 14*δ ∧ ‖w-v‖ ≤ 14*δ :=
  align p (fun _ h => graph_partner d h) (to_kernel g d q u a) (to_kernel g d q v b) small

#print axioms XuGap.MagneticGrid.WilsonPatch.Frame
#print axioms XuGap.MagneticGrid.WilsonPatch.align
#print axioms XuGap.MagneticGrid.WilsonPatch.to_kernel
#print axioms XuGap.MagneticGrid.WilsonPatch.frame_lift

end XuGap.MagneticGrid.WilsonPatch

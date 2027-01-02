import SelectedSector.SlabMotion
import SelectedSector.Continuation

/-! Integrate a moving input in each slab, with the very same
unit-mass test as the lattice placement. Convergence of a whole
word follows by strong, ordered induction, including odd labels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S)
variable [CompleteSpace H] (h : ℕ)

def slabSmear (a : Node ι) (k : ℕ) (v : H) :=
  ∫ x, (narrow (originalWordHeatTime_pos851 h) k).normed volume x • a.shifted M h x v

omit [CompleteSpace H] in
theorem slab_integrable (a : Node ι) (k : ℕ) (v : H) :
    Integrable (fun x => (narrow (originalWordHeatTime_pos851 h) k).normed volume x •
      a.shifted M h x v) := by
  let b := narrow (originalWordHeatTime_pos851 h) k
  exact (b.continuous_normed.smul (a.shifted_cont M h v)).integrable_of_hasCompactSupport
    b.hasCompactSupport_normed.smul_right

theorem slabSmear.limit (a : Node ι) {v : ℕ → H} {u : H} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun k => slabSmear M h a k (v k)) atTop (𝓝 (a.op M h u)) := by
  let B := ‖(M a.i).matrix (originalWordHeatTime851 h / 2)‖
  have hb : Tendsto (fun k => slabSmear M h a k u) atTop (𝓝 (a.op M h u)) := by
    rw [← a.shifted_zero M h]
    exact shortBump_average (by have := originalWordHeatTime_pos851 h; positivity : 0 < originalWordHeatTime851 h/8)
      (a.shifted_cont M h u)
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul B
  rw [mul_zero] at ht
  have r := ht.add (tendsto_iff_norm_sub_tendsto_zero.mp hb)
  rw [zero_add] at r
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) r
  refine (norm_sub_le_norm_sub_add_norm_sub _ (slabSmear M h a k u) _).trans
    (add_le_add ?_ le_rfl)
  rw [slabSmear,slabSmear,←integral_sub (slab_integrable _ _ _ _ _) (slab_integrable _ _ _ _ _)]
  simp only [←smul_sub,←map_sub]
  exact shortBump_bound _ _ fun x _ =>
    (a.shifted M h x).le_of_opNorm_le (a.shifted_bound M h x) _

def slabWord (k : ℕ) (u : H) : List (Node ι) → H
  | [] => u
  | a::l => slabSmear M h a k (slabWord k u l)

theorem slabWord.limit (u : H) (l : List (Node ι)) :
    Tendsto (fun k => slabWord M h k u l) atTop (𝓝 (walk M h u l)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons a l ih => exact slabSmear.limit M h a ih

variable {D K : Type*} {p : Filter D} {c : D → Filter K}

def SlabLimits (M : ι → OriginalU06HeatFamily851 S) (Ω : H)
    (p : Filter D) (c : D → Filter K) (f : D → K → List (Insert ι) → ℂ) : Prop :=
  ∀ h k (w : List (Node ι)), OrderedLimit p c (fun d t => f d t (place h k 0 w))
    ⟪Ω,slabWord M h k Ω w⟫_ℂ

theorem SlabLimits.points {Ω : H} {f : D → K → List (Insert ι) → ℂ}
    (u : SlabLimits M Ω p c f) : pointData M Ω p c f :=
  fun h w => ⟨_,fun k => u h k w,tendsto_const_nhds.inner (slabWord.limit M h Ω w)⟩

#print axioms XuGap.SelectedSector.slabSmear
#print axioms XuGap.SelectedSector.slab_integrable
#print axioms XuGap.SelectedSector.slabSmear.limit
#print axioms XuGap.SelectedSector.slabWord
#print axioms XuGap.SelectedSector.slabWord.limit
#print axioms XuGap.SelectedSector.SlabLimits
#print axioms XuGap.SelectedSector.SlabLimits.points
end XuGap.SelectedSector

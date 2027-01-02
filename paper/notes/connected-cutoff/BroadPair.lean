import BroadShift

/-! # Reflection products on a compact separated set

Each half can contain equal-time insertions. A fixed-test bound
on the compact set swept out by translating the reflected half
controls the lattice shift in the product.
-/
namespace Paper.Reflection
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {k r : ℕ} (f : 𝓢(Fin k → Space,ℂ)) (g : 𝓢(Fin r → Space,ℂ))

def broadRegion (η : ℝ) : Set (Fin (r+k) → Space) :=
  (fun p : ℝ × (Fin k → Space) × (Fin r → Space) => joinedPositions p.1 p.2) ''
    (Set.Icc 0 η ×ˢ tsupport f ×ˢ tsupport g)

theorem broadRegion_compact (hf : HasCompactSupport f) (hg : HasCompactSupport g) (η : ℝ) :
    IsCompact (broadRegion f g η) :=
  (isCompact_Icc.prod (hf.prod hg)).image joinedPositions_joint_continuous

theorem broadRegion_support {t η : ℝ} (ht : t ∈ Set.Icc 0 η) :
    Function.support (pairedTest t f g) ⊆ broadRegion f g η := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := pairedTest_support t f g hy
  exact ⟨(t,p),⟨ht,hp⟩,rfl⟩

theorem broadPair_translate (t : ℝ) :
    pairedTest t f g = fun y => pairedTest 0 f g (y + t • pairDirection r k) := by
  funext y
  simp only [pairedTest,Pi.add_apply,Pi.smul_apply,pairDirection,
    Fin.append_left,Fin.append_right,smul_zero,add_zero]
  have he (x : Space) :
      mirrorPosition 0 (x + t • EuclideanSpace.single 3 1) = mirrorPosition t x := by
    ext i
    by_cases hi : i = 3 <;> simp [mirrorPosition,hi]
    ring
  simp only [he]

theorem broadPair_difference (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ) (Z : ℕ → Matrix Field Field ℂ)
    (l : Fin (r+k) → Field) (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hb : ∀ φ : 𝓢(Fin (r+k) → Space,ℂ), tsupport φ ⊆ broadRegion f g η →
      ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C) :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (pairedTest (a n) f g) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (pairedTest 0 f g))
      atTop (𝓝 0) := by
  have hc := broadRegion_compact f g hf hg η
  have hs : HasCompactSupport (pairedTest 0 f g) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (broadRegion_support f g (t:=0) ⟨le_rfl,hη.le⟩) hc.isClosed)
  let F := hs.toSchwartzMap (pairedTest_smooth 0 f g)
  have ht (t : ℝ) : (fun y => F (y + t • pairDirection r k)) = pairedTest t f g :=
    (broadPair_translate f g t).symm
  have he := broad_shift_limit N a β w Z l F (pairDirection r k) hc hb ha hz hη
    (fun t h => by rw [ht t]; exact broadRegion_support f g h)
  simp only [ht] at he
  exact he

end
end Paper.Reflection

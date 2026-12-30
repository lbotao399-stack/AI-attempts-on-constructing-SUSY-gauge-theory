import SelectedSector.Rapid

/-! Diagonal heat differences may tend to zero at the boundary.
Equality of the heat readings at a finite height is not assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}

structure Reading (S : JointSpectrum H) where
  test : ℕ → S.resolution.smooth → S.resolution.smooth → ℂ
  origin : S.resolution.smooth →ₗ⋆[ℂ] S.resolution.smooth →ₗ[ℂ] ℂ
  limit : ∀ x y, Tendsto (fun n => test n x y) atTop (𝓝 (origin x y))
  smooth : ∀ {a b x y}, Rapid S a x → Rapid S b y →
    Tendsto (fun n => origin (a n) (b n)) atTop (𝓝 (origin x y))

def boundary [CompleteSpace H] (M : OriginalU06HeatFamily851 S) : Reading S where
  test n x y := ⟪(x:H), M.matrix (originalWordHeatTime851 n) (y:H)⟫_ℂ
  origin := originalU06Origin851 M
  limit x y := (originalU06Origin_heatApprox851 M x y).congr' (Eventually.of_forall
    fun n => originalU06Origin_heat851 M (originalWordHeatTime_pos851 n) x y)
  smooth ha hb := ha.origin hb M

variable (A B : Reading S)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (D : Variations S V)

def Match (D : Variations S V) (A B : Reading S) : Prop :=
  ∀ w, Tendsto (fun n => A.test n (D.read w) (D.read w) -
    B.test n (D.read w) (D.read w)) atTop (𝓝 0)

theorem Match.diagonal {D : Variations S V} {A B : Reading S} (h : Match D A B)
    (x : S.resolution.smooth) : A.origin x x = B.origin x x := by
  obtain ⟨w,hw⟩ := D.rapid x
  refine tendsto_nhds_unique (A.smooth hw hw)
    ((B.smooth hw hw).congr' (Eventually.of_forall fun n => ?_))
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    ((A.limit (D.read (w n)) _).sub (B.limit _ _)) (h (w n)))).symm

theorem Match.eq {D : Variations S V} {A B : Reading S} (h : Match D A B)
    (x y : S.resolution.smooth) : A.origin x y = B.origin x y := by
  have h₁ := h.diagonal (x+y)
  have h₂ := h.diagonal (x+Complex.I • y)
  simp only [map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
    RingHom.id_apply,Complex.conj_I,h.diagonal x,h.diagonal y] at h₁ h₂
  have he : Complex.I * A.origin x y = Complex.I * B.origin x y := by
    linear_combination (Complex.I/2) * h₁ + (1/2:ℂ) * h₂
  exact mul_left_cancel₀ Complex.I_ne_zero he

theorem match_iff : Match D A B ↔ A.origin = B.origin := by
  constructor
  · intro h
    exact LinearMap.ext fun x => LinearMap.ext (h.eq x)
  intro he w
  have ht := (A.limit (D.read w) (D.read w)).sub (B.limit (D.read w) (D.read w))
  rwa [he,sub_self] at ht

#print axioms XuGap.SelectedSector.Reading
#print axioms XuGap.SelectedSector.boundary
#print axioms XuGap.SelectedSector.Match
#print axioms XuGap.SelectedSector.Match.diagonal
#print axioms XuGap.SelectedSector.Match.eq
#print axioms XuGap.SelectedSector.match_iff
end XuGap.SelectedSector

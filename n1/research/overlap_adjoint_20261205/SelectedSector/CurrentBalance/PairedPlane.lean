import LatticeDag.Bounds

/-! A two-word reflection test on the selected sequence. Adapted from Bounds.cell_limit, lines 984–1016. No convergence is required away from the two-by-two matrix. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

open Function
variable {𝓥 : Finset Label} {k r J : ℕ} {δ ℓ K : ℝ} {c : ℕ → ℕ}

def inHalf (D : Notes tr) (i : ℕ) (δ : ℝ) (μ : Fin 4) (w : Word) : Prop :=
  (∀ p ∈ w, p.1 ∈ D.G) ∧ Inside tr i δ w ∧
    (∀ p ∈ w, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ w.Pairwise (Sep δ)

def pairedPlane (D : Notes tr) (i : ℕ) (δ : ℝ) (c : ℕ → ℕ) : Prop :=
  ∀ (μ : Fin 4) (a b : Word), inHalf D i δ μ a → inHalf D i δ μ b →
    ∀ x y : ℂ, ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖star x * x * wordVal D.R D.z i (c n) (reflW D.θ μ a ++ a) +
        star x * y * wordVal D.R D.z i (c n) (reflW D.θ μ a ++ b) +
       (star y * x * wordVal D.R D.z i (c n) (reflW D.θ μ b ++ a) +
        star y * y * wordVal D.R D.z i (c n) (reflW D.θ μ b ++ b)) - t‖ ≤ η

theorem paired_of_reflection (hP : ReflectionPositive D) :
    ∀ᶠ i in atTop, ∀ δ > 0, ∀ c, StrictMono c → pairedPlane D i δ c := by
  filter_upwards [hP] with i hi δ hd c hc μ a b ha hb x y η he
  have h := hi μ δ hd 2 ![a,b] (by
    intro s
    fin_cases s
    · exact ha
    · exact hb) ![x,y] η he
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] at h
  exact hc.tendsto_atTop.eventually h

theorem paired_schwarz {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hP : pairedPlane D i δ c) (μ : Fin 4) {l : Word → ℂ} {a b : Word}
    (ha : inHalf D i δ μ a) (hb : inHalf D i δ μ b)
    (hr : ∀ u ∈ [a,b], ∀ v ∈ [a,b],
      Tendsto (fun n => wordVal D.R D.z i (c n) (reflW D.θ μ u ++ v)) 𝒰
        (𝓝 (l (reflW D.θ μ u ++ v)))) :
    ‖l (reflW D.θ μ a ++ b)‖ ^ 2 ≤ ‖l (reflW D.θ μ a ++ a)‖ * ‖l (reflW D.θ μ b ++ b)‖ := by
  refine schwarz (v := l (reflW D.θ μ b ++ a)) fun x y => ?_
  have hp := hP μ a b ha hb x y
  set S := star x * x * l (reflW D.θ μ a ++ a) + star x * y * l (reflW D.θ μ a ++ b) +
    star y * x * l (reflW D.θ μ b ++ a) + star y * y * l (reflW D.θ μ b ++ b) with hS
  have hlim : Tendsto (fun N => star x * x * wordVal D.R D.z i (c N) (reflW D.θ μ a ++ a) +
      star x * y * wordVal D.R D.z i (c N) (reflW D.θ μ a ++ b) +
      (star y * x * wordVal D.R D.z i (c N) (reflW D.θ μ b ++ a) +
      star y * y * wordVal D.R D.z i (c N) (reflW D.θ μ b ++ b))) 𝒰 (𝓝 S) := by
    rw [hS, add_assoc (_ + _)]
    exact (((hr a (by simp) a (by simp)).const_mul _).add ((hr a (by simp) b (by simp)).const_mul _)).add
      (((hr b (by simp) a (by simp)).const_mul _).add ((hr b (by simp) b (by simp)).const_mul _))
  have hre : ∀ η : ℝ, 0 < η → -η ≤ S.re ∧ |S.im| ≤ η := fun η hη => by
    have hev := h𝒰 (hp η hη)
    refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) ?_,
      le_of_tendsto ((continuous_abs.comp Complex.continuous_im).tendsto _ |>.comp hlim) ?_⟩
    · filter_upwards [hev] with N hN
      obtain ⟨t, ht, hN⟩ := hN
      have := (Complex.abs_re_le_norm _).trans hN
      rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
      simp only [comp]; linarith [this.1]
    · filter_upwards [hev] with N hN
      obtain ⟨t, ht, hN⟩ := hN
      have := (Complex.abs_im_le_norm _).trans hN
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact this
  refine ⟨le_of_forall_pos_le_add fun η hη => by linarith [(hre η hη).1], ?_⟩
  exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => by simpa using (hre η hη).2)

#print axioms XuGap.SelectedSector.inHalf
#print axioms XuGap.SelectedSector.pairedPlane
#print axioms XuGap.SelectedSector.paired_of_reflection
#print axioms XuGap.SelectedSector.paired_schwarz
end XuGap.SelectedSector

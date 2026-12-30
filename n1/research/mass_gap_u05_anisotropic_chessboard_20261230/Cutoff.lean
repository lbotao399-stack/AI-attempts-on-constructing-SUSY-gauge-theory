import StripBound.Turning

/-! Reflection positivity evaluated in the same cutoff limit as the strip readings. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
def AtReflection (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (n : ℕ) (w : Fin n → Word),
    (∀ s, (∀ p ∈ w s, p.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧
      (∀ p ∈ w s, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ (w s).Pairwise (Sep δ)) →
    ∀ (c : Fin n → ℂ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖∑ s, ∑ s', star (c s) * c s' * wordVal D.R D.z i N (reflW D.θ μ (w s) ++ w s') - t‖ ≤ η

theorem on_ray {F : ℕ → ℂ} {z : ℂ} (f : Tendsto F 𝒰 (𝓝 z))
    (a : ∀ η : ℝ, 0 < η → ∀ᶠ N in (𝒰 : Filter ℕ), ∃ t : ℝ, 0 ≤ t ∧ ‖F N - t‖ ≤ η) :
    0 ≤ z.re ∧ z.im = 0 := by
  have b : ∀ ε : ℝ, 0 < ε → -ε ≤ z.re ∧ |z.im| ≤ ε := by
    intro ε h
    obtain ⟨n,hn,t,ht,e⟩ := ((Metric.tendsto_nhds.mp f (ε/2) (by positivity)).and
      (a (ε/2) (by positivity))).exists
    have k : ‖z-t‖ ≤ ε := by
      rw [← dist_eq_norm]
      have := dist_triangle z (F n) (t:ℂ)
      rw [dist_comm z (F n),dist_eq_norm (F n) (t:ℂ)] at this
      linarith
    have r := (Complex.abs_re_le_norm _).trans k
    have j := (Complex.abs_im_le_norm _).trans k
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at r
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at j
    exact ⟨by linarith [r.1],j⟩
  refine ⟨le_of_forall_pos_le_add fun ε h => by linarith [(b ε h).1],?_⟩
  exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε h => by simpa using (b ε h).2)

theorem side_nonneg (tr : Trajectory) (i : ℕ) : 0 ≤ tr.side i := by
  rw [← tr.lattice_side i 0]
  exact mul_nonneg (by positivity) (tr.a_pos _).le

theorem half_ready (g : Family D A)
    (s : Slab A (tr.side i) δ μ 0 (tr.side i/2) w) :
    (∀ p ∈ w, p.1 ∈ D.G) ∧ Inside tr i δ w ∧
    (∀ p ∈ w, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ w.Pairwise (Sep δ) := by
  have hp := side_nonneg tr i
  exact ⟨fun p h => g.ok _ (s.labels p h),
    (s.safe (by linarith) le_rfl).inside.inside,
    fun p h x hx => by simpa using (s.own p h x hx).1,s.sep⟩

theorem Settled.cross (b : Settled D A i 𝒰) (g : Family D A) (hd : 0 < δ)
    (s : Slab A (tr.side i) δ μ 0 (tr.side i/2) u)
    (t : Slab A (tr.side i) δ μ 0 (tr.side i/2) v) :
    Tendsto (fun N => wordVal D.R D.z i N (reflW D.θ μ u ++ v)) 𝒰
      (𝓝 (value D i 𝒰 (reflW D.θ μ u ++ v))) := by
  have sr := s.reflect (g.close μ)
  rw [neg_zero] at sr
  have hp := side_nonneg tr i
  exact b hd ((sr.join t (by linarith) (by linarith) hd.le).safe le_rfl le_rfl)

#print axioms StripBound.AtReflection
#print axioms StripBound.on_ray
#print axioms StripBound.side_nonneg
#print axioms StripBound.half_ready
#print axioms StripBound.Settled.cross

end StripBound
end

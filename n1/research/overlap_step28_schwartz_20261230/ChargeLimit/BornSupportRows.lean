import ChargeLimit.BornRatio

/-! The partial list entering the second column already contains
the list entering the first. Common entrywise matching therefore
has an extra consequence absent from a comparison after summation. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}
open Cube (skew square cancel weight)

lemma signs {i j : Fin 4} (h : i ≠ j) (μ : Fin 4) :
    gamma i * gamma j * gamma μ = weight μ i j • (gamma μ * gamma i * gamma j) := by
  have hs := congrArg (gamma μ * ·) (sandwich_sign h μ)
  rw [← Matrix.mul_assoc,cancel,Matrix.mul_smul,← Matrix.mul_assoc] at hs
  exact hs

lemma support_subset (μ α : Fin 4) (d : Paper.Field)
    (h : euclideanRows 0 1 μ α d = 0) : euclideanRows 1 0 μ α d = 0 := by
  cases d with
  | bilinear _ => rfl
  | strength i j t =>
    simp only [euclideanRows,Physical.Frames.block,one_smul,zero_smul,zero_add,add_zero] at *
    by_cases he : i = j
    · subst j
      rw [Cube.square,one_mul]
      rwa [Matrix.mul_assoc,Cube.square,mul_one] at h
    rw [signs he,Matrix.smul_apply,h,smul_zero]

lemma Matched.first (h : Matched D g 0 1 r c) : Matched D g 1 0 r c :=
  fun μ d hd => h μ d (fun he => hd (support_subset μ 0 d he))

theorem UV.constraint (h : UV D g) (hg : Free.Probe g) (hp : TwoPoint D z y) :
    y = 0 := by
  obtain ⟨r,c,hr,hm⟩ := h
  have he := ((hm.first.limit hg hr).const_mul z).add ((hm.limit hg hr).const_mul y)
  have h0 : Tendsto (fun _ : ℕ => (0:ℂ)) atTop
      (𝓝 (z * column 0 1 1 0 0 g + y * column 0 1 0 1 0 g)) := by
    refine he.congr' ?_
    filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
    have hh : measurement D z y (profile g (r n)) = 0 :=
      hp 0 (.inl rfl) spectator _ (profile_order hg hn)
    rw [linear D z y] at hh
    change z * (c n * _) + y * (c n * _) = 0
    linear_combination c n * hh
  have e := tendsto_nhds_unique h0 tendsto_const_nhds
  rw [column_first hg (by decide) 0,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_right (column_second hg).2

end ChargeLimit.Born

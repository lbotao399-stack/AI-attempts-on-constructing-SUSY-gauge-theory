import Su2Spatial.Approximate

/-! First choose a subsequence in a countable product of compact disks.
Then extend Cauchy convergence along this fixed subsequence. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem disk_subsequence {J : Type} [Countable J] (z : ℕ → J → ℂ) (R : J → ℝ)
    (hb : ∀ n j, ‖z n j‖ ≤ R j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, CauchySeq (fun n => z (φ n) j) := by
  let D := fun j => Metric.closedBall (0:ℂ) (R j)
  have hd := isCompact_univ_pi (s:=D) fun j => isCompact_closedBall _ _
  have hz : ∀ n, z n ∈ Set.univ.pi D := by
    intro n j _
    exact Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans (hb n j))
  obtain ⟨a,_,φ,hφ,ha⟩ := hd.tendsto_subseq hz
  exact ⟨φ,hφ,fun j => (tendsto_pi_nhds.mp ha j).cauchySeq⟩

theorem uniform_cauchy (x : ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y : ℕ → ℂ, CauchySeq y ∧
      ∀ᶠ n in atTop, ‖x n - y n‖ < ε) : CauchySeq x := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨y,hy,he'⟩ := h _ he
  obtain ⟨a,ha⟩ := eventually_atTop.mp he'
  obtain ⟨b,hb⟩ := Metric.cauchySeq_iff.mp hy _ he
  refine ⟨max a b,?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt (dist_triangle4 (x m) (y m) (y n) (x n))
  have h1 := ha m ((le_max_left _ _).trans hm)
  have h2 := ha n ((le_max_left _ _).trans hn)
  have h3 := hb m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  rw [dist_comm (y n) (x n),dist_eq_norm,dist_eq_norm (x n)]
  linarith

theorem patch_subsequence (r : ℕ → FixedRegulator) (I : ℕ → Type) [∀ b, Fintype (I b)]
    (f : ∀ b n, I b → Link (r n).geometry.n)
    (hf : ∀ b, ∀ᶠ n in atTop, Function.Injective (f b n))
    (β m : ℝ) (hβ : ∀ n, (r n).beta = β) (hm : 0 < m) (ht : m ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ b k : ℕ, ∀ v : Fin k → CoverSlot, ∀ c : (I b → SU2) → ℂ,
        Measurable c → (∃ M : ℝ, ∀ W, ‖c W‖ ≤ M) →
        CauchySeq (fun n => testIntegral (r (φ n)) m
          (patchWord (r (φ n)) v (f b (φ n)) c) Set.univ) := by
  classical
  choose D hD hb ha using fun (b N : ℕ) => patch_dense (I b) β m N hm ht (Nat.cast_nonneg N)
  letI : ∀ b N, Countable (D b N) := fun b N => (hD b N).to_subtype
  let J := Σ b : ℕ, Σ N : ℕ, Σ k : ℕ, (Fin k → CoverSlot) × (D b N)
  let z := fun (n : ℕ) (j : J) => testIntegral (r n) m
    (patchWord (r n) j.2.2.2.1 (f j.1 n) j.2.2.2.2.val) Set.univ
  let R := fun j : J => (j.2.1:ℝ) * (Real.sqrt m⁻¹)^j.2.2.1
  have h : ∀ n j, ‖z n j‖ ≤ R j := by
    rintro n ⟨b,N,k,v,c⟩
    obtain ⟨hc,bc⟩ := hb b N c.val c.property
    obtain ⟨htest,hc'⟩ := patch_cost (r n) m v (f b n) hc (Nat.cast_nonneg N) bc
    exact (test_total hm ht le_rfl Set.univ htest).2.2.trans hc'
  obtain ⟨φ,hφ,hz⟩ := disk_subsequence z R h
  refine ⟨φ,hφ,?_⟩
  rintro b k v c hc ⟨M,hM⟩
  obtain ⟨N,hN⟩ := exists_nat_gt M
  apply uniform_cauchy
  intro ε hε
  obtain ⟨d,hd,he⟩ := ha b N c hc (fun W => (hM W).trans hN.le) k ε hε
  let j : J := ⟨b,N,k,v,d,hd⟩
  refine ⟨fun n => z (φ n) j,hz j,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hf b)] with n hn
  exact he (r (φ n)) (hβ _) (f b (φ n)) hn v

end Thermal.Su2Construction
end

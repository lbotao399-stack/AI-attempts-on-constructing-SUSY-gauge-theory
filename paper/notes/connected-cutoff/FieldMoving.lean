import FieldBanach

/-! # The moving ordered tensor converges on any fixed-test trajectory

The positive times are untouched. The reflected slots are translated by
the same lattice spacing. All intermediate translations are supported in
a single compact subset of the strictly ordered region. Fixed-test
convergence yields a uniform linear estimate in the spacing.
-/
namespace Paper.Reflection
open Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology
noncomputable section
variable {k r : ℕ} {f : 𝓢(Fin k → Space,ℂ)} {g : 𝓢(Fin r → Space,ℂ)}
    (hf : TimeOrdered f) (hg : TimeOrdered g)
    (hp : ∀ u ∈ tsupport f, ∀ j, 0 < u j 3)
    (hq : ∀ u ∈ tsupport g, ∀ j, 0 < u j 3)

def pairDirection (r k : ℕ) : Fin (r+k) → Space :=
  Fin.append (fun _ => 0) (fun _ => EuclideanSpace.single 3 1)

theorem orderedPairTest_translate (t : ℝ) :
    ⇑(orderedPairTest t hf hg) = fun y => orderedPairTest 0 hf hg (y + t • pairDirection r k) := by
  funext y
  simp only [orderedPairTest_apply,pairedTest,Pi.add_apply,Pi.smul_apply,pairDirection,
    Fin.append_left,Fin.append_right,smul_zero,add_zero]
  have he (x : Space) :
      mirrorPosition 0 (x + t • EuclideanSpace.single 3 1) = mirrorPosition t x := by
    ext i
    by_cases hi : i = 3 <;> simp [mirrorPosition,hi]
    ring
  simp only [he]

theorem joinedPositions_joint_continuous :
    Continuous (fun p : ℝ × (Fin k → Space) × (Fin r → Space) => joinedPositions p.1 p.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i => simp only [joinedPositions,Fin.append_left]; fun_prop
  | right j =>
    simp only [joinedPositions,Fin.append_right]
    apply ContDiff.continuous (𝕜:=ℝ) (n:=∞)
    apply (contDiff_piLp 2).mpr
    intro μ
    simp only [mirrorPosition]
    split_ifs <;> fun_prop

include hf hg hp hq in
theorem orderedPairTest_window (M : ℝ) :
    ∃ K : Set (Fin (r+k) → Space), IsCompact K ∧
      K ⊆ {y | ∀ i j, i < j → y j 3 < y i 3} ∧
      ∀ t ∈ Set.Icc 0 M, Function.support (orderedPairTest t hf hg) ⊆ K := by
  let S := Set.Icc 0 M ×ˢ tsupport f ×ˢ tsupport g
  let J : ℝ × (Fin k → Space) × (Fin r → Space) → Fin (r+k) → Space :=
    fun p => joinedPositions p.1 p.2
  refine ⟨J '' S,(isCompact_Icc.prod (hf.1.prod hg.1)).image joinedPositions_joint_continuous,?_,?_⟩
  · rintro y ⟨⟨a,u,v⟩,⟨⟨ha,_⟩,hu,hv⟩,rfl⟩ i j hij
    change joinedPositions a (u,v) j 3 < joinedPositions a (u,v) i 3
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [joinedPositions,Fin.append_left]
        exact hg.2 hv i j hij
      | right j =>
        simp only [joinedPositions,Fin.append_left,Fin.append_right]
        change -a - u (Fin.rev j) 3 < v i 3
        linarith [hp u hu (Fin.rev j),hq v hv i]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have h : r + i.val < j.val := hij
        omega
      | right j =>
        simp only [joinedPositions,Fin.append_right]
        change -a - u (Fin.rev j) 3 < -a - u (Fin.rev i) 3
        have h : i < j := by simpa using hij
        exact sub_lt_sub_left (hf.2 hu _ _ (Fin.rev_lt_rev.mpr h)) _
  · intro t ht y hy
    obtain ⟨p,hp',rfl⟩ := pairedTest_support t f g hy
    exact ⟨(t,p),⟨ht,hp'⟩,rfl⟩

variable (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) (l : Fin (r+k) → Field)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hb : ∀ φ : 𝓢(Fin (r+k) → Space,ℂ), TimeOrdered φ →
      ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C)

include hf hg hp hq ha hz hb in
theorem orderedPairTest_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i,
      ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (orderedPairTest (a i) hf hg) -
        latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (orderedPairTest 0 hf hg)‖ ≤ a i * C := by
  obtain ⟨M,hM⟩ := hz.bddAbove_range
  have ht (n : ℕ) : a n ≤ M := hM (Set.mem_range_self n)
  obtain ⟨K,hc,ho,hs⟩ := orderedPairTest_window hf hg hp hq M
  have h0 := hs 0 ⟨le_rfl,(ha 0).le.trans (ht 0)⟩
  have hd (i : ℕ) : Function.support
      (fun y => orderedPairTest 0 hf hg (y + a i • pairDirection r k)) ⊆ K := by
    rw [← orderedPairTest_translate]
    exact hs _ ⟨(ha i).le,ht i⟩
  obtain ⟨C,hC,he⟩ := latticeShift_uniform N a β w Z l (orderedPairTest 0 hf hg)
    (pairDirection r k) hc ho h0 hd hb
  refine ⟨C,hC,fun n i => ?_⟩
  rw [orderedPairTest_translate hf hg (a i)]
  simpa only [abs_of_pos (ha i)] using he n i

include hf hg hp hq ha hz hb in
theorem orderedPairTest_difference_tendsto :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (orderedPairTest (a n) hf hg) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (orderedPairTest 0 hf hg)) atTop (𝓝 0) := by
  obtain ⟨C,_,he⟩ := orderedPairTest_uniform hf hg hp hq N a β w Z l ha hz hb
  exact squeeze_zero_norm (fun n => he n n) (by simpa only [zero_mul] using hz.mul_const C)

include hf hg hp hq ha hz in
theorem orderedPairTest_lattice_limit
    (L : 𝓢(Fin (r+k) → Space,ℂ) → ℂ)
    (h : ∀ φ : 𝓢(Fin (r+k) → Space,ℂ), TimeOrdered φ →
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ)
        atTop (𝓝 (L φ))) :
    Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l
      (pairedTest (a n) f g)) atTop (𝓝 (L (orderedPairTest 0 hf hg))) := by
  have hb' (φ : 𝓢(Fin (r+k) → Space,ℂ)) (hφ : TimeOrdered φ) :
      ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C := by
    obtain ⟨C,hC⟩ := (h φ hφ).norm.bddAbove_range
    exact ⟨C,fun n => hC (Set.mem_range_self n)⟩
  have he := orderedPairTest_difference_tendsto hf hg hp hq N a β w Z l ha hz hb'
  have h0 := h _ (orderedPairTest_timeOrdered 0 hf hg le_rfl hp hq)
  have ht := he.add h0
  simp only [sub_add_cancel,zero_add] at ht
  exact ht

include hf hg hp hq ha hz in
theorem orderedPairTest_schwinger {S : Type} [MeasurableSpace S] (P : Measure S) (T : S → QuantumTheory)
    (h : ∀ {d : ℕ} (l : Fin d → Field) (φ : 𝓢(Fin d → Space,ℂ)), TimeOrdered φ →
      Integrable (fun s => (T s).schwinger l φ) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ)
        atTop (𝓝 (∫ s, (T s).schwinger l φ ∂P))) :
    Integrable (fun s => (T s).schwinger l (pairedTest 0 f g)) P ∧
    Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (pairedTest (a n) f g))
      atTop (𝓝 (∫ s, (T s).schwinger l (pairedTest 0 f g) ∂P)) :=
  ⟨(h l _ (orderedPairTest_timeOrdered 0 hf hg le_rfl hp hq)).1,
    orderedPairTest_lattice_limit hf hg hp hq N a β w Z l ha hz
      (fun φ => ∫ s, (T s).schwinger l φ ∂P) fun φ hφ => (h l φ hφ).2⟩

end
end Paper.Reflection

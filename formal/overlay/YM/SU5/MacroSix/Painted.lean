--@upstream 1 29
/-- First row of a smooth path in `SU(2)` from the identity to `tetra q`. -/
private def arcA (q : Fin 4) (t : ℝ) : ℂ :=
  ![1,(Real.cos (Real.pi/2*t):ℂ)+(Real.sin (Real.pi/2*t):ℂ)*Complex.I,(Real.cos (Real.pi/2*t):ℂ),(Real.cos (Real.pi/2*t):ℂ)] q
private def arcB (q : Fin 4) (t : ℝ) : ℂ :=
  ![0,0,(Real.sin (Real.pi/2*t):ℂ),(Real.sin (Real.pi/2*t):ℂ)*Complex.I] q

private lemma arc_unit (q : Fin 4) (t : ℝ) : arcA q t*star (arcA q t)+arcB q t*star (arcB q t)=1 := by
  have h : (Real.cos (Real.pi/2*t):ℂ)^2+(Real.sin (Real.pi/2*t):ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi/2*t)
  have hI := Complex.I_sq
  fin_cases q <;> simp only [arcA,arcB,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.zero_eta,
    Fin.mk_one,Fin.reduceFinMk,Complex.star_def,map_add,map_mul,map_one,map_zero,Complex.conj_ofReal,Complex.conj_I]
  · ring
  · linear_combination h-(Real.sin (Real.pi/2*t):ℂ)^2*hI
  · linear_combination h
  · linear_combination h-(Real.sin (Real.pi/2*t):ℂ)^2*hI

private def orbitTurn (q : Fin 4) (t : ℝ) : SU.E := unitaryRow (arcA q t) (arcB q t) (arc_unit q t)
private lemma row_ext {a b c d : ℂ} (h) (k) (e : a=c) (f : b=d) : unitaryRow a b h=unitaryRow c d k := by
  subst e; subst f; rfl
private lemma row_origin (h) : unitaryRow 1 0 h=1 := by
  apply SU.group.mat_injective; change fund (unitaryRow 1 0 h)=fund 1
  rw [row_fund,fund_one,Matrix.one_fin_two]; simp
private lemma orbit_origin (q : Fin 4) : orbitTurn q 0=(1:SU.E) :=
  (row_ext _ (by simp) (by fin_cases q <;> simp [arcA]) (by fin_cases q <;> simp [arcB])).trans (row_origin _)
private lemma orbit_peak (q : Fin 4) : orbitTurn q 1=tetra q := by
  fin_cases q
  · exact (row_ext _ (by simp) (by simp [arcA]) (by simp [arcB])).trans (row_origin _)
  · exact row_ext _ _ (by simp [arcA]) (by simp [arcB])
  · exact row_ext _ _ (by simp [arcA]) (by simp [arcB])
  exact row_ext _ _ (by simp [arcA]) (by simp [arcB])

private lemma arc_smooth (q : Fin 4) : ContDiff ℝ ∞ (arcA q) ∧ ContDiff ℝ ∞ (arcB q) := by
  have hθ : ContDiff ℝ ∞ (fun t:ℝ ↦ Real.pi/2*t) := contDiff_const.mul contDiff_id
  have hc : ContDiff ℝ ∞ (fun t:ℝ ↦ (Real.cos (Real.pi/2*t):ℂ)) := Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hθ)
  have hs : ContDiff ℝ ∞ (fun t:ℝ ↦ (Real.sin (Real.pi/2*t):ℂ)) := Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hθ)
  fin_cases q
  · exact ⟨contDiff_const (c:=(1:ℂ)),contDiff_const (c:=(0:ℂ))⟩
  · exact ⟨hc.add (hs.mul contDiff_const),contDiff_const (c:=(0:ℂ))⟩
  · exact ⟨hc,hs⟩
  exact ⟨hc,hs.mul contDiff_const⟩

private lemma orbit_smooth (q : Fin 4) (i j : SU.F) : ContDiff ℝ ∞ fun t : ℝ ↦ fund (orbitTurn q t) i j := by
  obtain ⟨hA,hB⟩ := arc_smooth q
  have hs {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun t ↦ star (f t)) := Complex.conjCLE.contDiff.comp h
  unfold orbitTurn; simp only [row_fund]
  fin_cases i <;> fin_cases j
  · exact hA
  · exact hB
  · exact (hs hB).neg
  exact hs hA

-- manifold scopes don't force globally open. choose bounded plateau even if B unbounded closed.
theorem usesPaint (A B : Set RSpace) (h : Disjoint A B) (u : IsCompact A) (v : IsClosed B) :
    ∃ p : Fin 4 → GPhysical, ∀ q, Painted (p q) ∧ (∀ᶠ x in nhdsSet A, p q x=tetra q) ∧
      ∀ᶠ x in nhdsSet B, p q x=1 := by
--@upstream 82 87
  refine ⟨fun q ↦ orbitTurn q ∘ f,fun q ↦ ?_⟩
  let p := orbitTurn q ∘ f
  have hx : ∀ᶠ x in nhdsSet (B∪Tᶜ), p x=1 := z.mono fun x h ↦ (congrArg (orbitTurn q) h).trans (orbit_origin q)
  refine ⟨⟨HasCompactMulSupport.of_mulSupport_subset_isCompact (isCompact_closedBall (0:RSpace) r) (Set.Subset.trans ?_ ball_subset_closedBall),
    fun i j ↦ (orbit_smooth q i j).comp (contMDiff_iff_contDiff.mp f.contMDiff)⟩,
      t.mono (fun x h ↦ (congrArg (orbitTurn q) h).trans (orbit_peak q)), hx.filter_mono (nhdsSet_mono Set.subset_union_left)⟩
--@upstream 93 96
def PaintedSplit (M : Prices K) := Split M ∧
  ((∀ p : GPhysical, Painted p → GatesPrice M (restrictG Λ s p)) ∨
    ∀ p : GPhysical, Painted p → MantlesPrice M (restrictG Λ s p))

lemma paintedSplit_of_ordinary {M : Prices K} (x : Comparison M) : PaintedSplit Λ s M :=
  ⟨x.1,x.2.imp (fun w _ _ ↦ w _) (fun w _ _ ↦ w _)⟩
--@upstream 102 105

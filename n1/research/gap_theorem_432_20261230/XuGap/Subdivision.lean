import XuGap.BoostPatch

/-!
# A finite smooth decomposition of a transfer test

Use inner balls to cover the support. Each summand vanishes
outside its corresponding outer ball. The product formula
avoids division by any sum of bumps.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {ι : Type*}

theorem choose_bumps {S : Set Momentum} (hs : IsCompact S)
    (U : ι → Set Momentum) (ho : ∀ i, IsOpen (U i)) (hu : S ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (c : Fin n → Momentum) (b : ∀ i, ContDiffBump (c i)) (a : Fin n → ι),
      (∀ i, tsupport ⇑(b i) ⊆ U (a i)) ∧
      ∀ x ∈ S, ∃ i, b i x = 1 := by
  classical
  choose a ha using fun x : S => Set.mem_iUnion.mp (hu x.prop)
  choose r hr hr' using fun x : S =>
    Metric.nhds_basis_closedBall.mem_iff.mp ((ho (a x)).mem_nhds (ha x))
  let b (x : S) : ContDiffBump x.val := ⟨r x/2,r x,half_pos (hr x),half_lt_self (hr x)⟩
  let V (x : S) := Metric.ball x.val (b x).rIn
  have hc : S ⊆ ⋃ x, V x := fun y h => Set.mem_iUnion.mpr
    ⟨⟨y,h⟩,Metric.mem_ball_self (b ⟨y,h⟩).rIn_pos⟩
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover V (fun _ => Metric.isOpen_ball) hc
  let e := t.equivFin.symm
  refine ⟨t.card,fun i => (e i).val.val,fun i => b (e i).val,
    fun i => a (e i).val,fun i => ?_,fun x hx => ?_⟩
  · rw [ContDiffBump.tsupport_eq]
    exact hr' _
  · obtain ⟨u,hu,hx'⟩ := Set.mem_iUnion₂.mp (ht hx)
    obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
    refine ⟨i,?_⟩
    dsimp only
    rw [hi]
    exact (b u).one_of_mem_closedBall (Metric.ball_subset_closedBall hx')

variable {n : ℕ} {c : Fin n → Momentum} (b : ∀ i, ContDiffBump (c i))

def bumpPiece (i : Fin n) (x : Momentum) : ℂ :=
  (b i x : ℂ) * ∏ j ∈ Finset.univ.filter (· < i), (1 - (b j x : ℂ))

theorem bumpPiece_smooth (i : Fin n) : ContDiff ℝ ∞ (bumpPiece b i) := by
  have h (j : Fin n) : ContDiff ℝ ∞ (fun x => (b j x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((b j).contDiff (n := ⊤))
  have hc (s : Finset (Fin n)) :
      ContDiff ℝ ∞ (fun x => ∏ j ∈ s, (1 - (b j x : ℂ))) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const (c := (1:ℂ)) : ContDiff ℝ ∞ (fun _ : Momentum => (1:ℂ)))
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (contDiff_const.sub (h j)).mul ih
  exact (h i).mul (hc _)

theorem bumpPiece_support (i : Fin n) : tsupport (bumpPiece b i) ⊆ tsupport ⇑(b i) := by
  apply closure_mono
  intro x hx e
  exact hx (by simp [bumpPiece,e])

theorem bumpPiece_sum {x : Momentum} (h : ∃ i, b i x = 1) :
    ∑ i, bumpPiece b i x = 1 := by
  obtain ⟨i,hi⟩ := h
  have hp : ∏ j, (1-(b j x : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [Finset.prod_one_sub_ordered] at hp
  exact (sub_eq_zero.mp hp).symm

def bumpTest (χ : CompactTransfer) (i : Fin n) : CompactTransfer where
  f x := χ.f x * bumpPiece b i x
  smooth := χ.smooth.mul (bumpPiece_smooth b i)
  compact := χ.compact.mul_right

theorem smooth_subdivision (χ : CompactTransfer) (U : ι → Set Momentum)
    (ho : ∀ i, IsOpen (U i)) (hu : tsupport χ.f ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (g : Fin n → CompactTransfer) (a : Fin n → ι),
      (∀ i, tsupport (g i).f ⊆ tsupport χ.f ∩ U (a i)) ∧ ∀ x, ∑ i, (g i).f x = χ.f x := by
  obtain ⟨n,c,b,a,hb,h⟩ := choose_bumps χ.compact U ho hu
  refine ⟨n,bumpTest b χ,a,fun i => Set.subset_inter tsupport_mul_subset_left
    (tsupport_mul_subset_right.trans ((bumpPiece_support b i).trans (hb i))), fun x => ?_⟩
  change ∑ i, χ.f x * bumpPiece b i x = _
  rw [← Finset.mul_sum]
  by_cases hx : χ.f x = 0
  · rw [hx,zero_mul]
  · rw [bumpPiece_sum b (h x (subset_closure hx)),mul_one]

end XuGap

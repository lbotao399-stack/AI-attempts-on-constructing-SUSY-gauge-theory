import TargetBroadOSCore.ActualHalfDisjoinedMotionBinding432
import TargetBroadOSCore.ActualHalfDisjoinedChainRefine432
import TargetReconstruction.Periodic.ChainBounded
import TargetReconstruction.Periodic.EnergySplit
import TargetReconstruction.Words.Law

/-! Actual uniform long heat pair bound, BEFORE points/rotations/cone.
The exact #2330 ChainBounded proof is ported from Decreasing to
Disjoined. Inside each half only Euclidean separation is needed;
only cross-half tests use the time margin. Plane placement and
cell bound are literal donor theorems; all split profiles remain in
their original support, so no time-diagonal truncation. -/
namespace TargetReconstruction.Periodic.Chain.Broad
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain
open TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open scoped Topology ContDiff SchwartzMap ComplexConjugate NNReal
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V→ℂ}

omit [AddCommGroup V] [Module ℂ V] in
theorem crossMargin {u v : Word V} (h : Disjoined (u++v))
    (hu : Above u) (hv : Below v) :
    ∃ δ>0,∀ p∈u,∀ q∈v,∀ x∈tsupport p.2,∀ y∈tsupport q.2,y 3+δ≤x 3 := by
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0,∀ p∈u,∀ q∈v,
      ∀ x∈tsupport p.2,∀ y∈tsupport q.2,y 3+δ≤x 3 := by
    refine (eventually_all_finite u.finite_toSet).mpr fun p hp=>?_
    refine (eventually_all_finite v.finite_toSet).mpr fun q hq=>?_
    obtain ⟨r,hr,hs⟩ := pair_gap
      (h.1 p (List.mem_append_left _ hp)).isCompact
      (h.1 q (List.mem_append_right _ hq)).isCompact
      (fun x hx y hy=>(hv q hq y hy).trans (hu p hp x hx))
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x hx y hy
    linarith [hs x hx y hy,hδ.2]
  exact ((eventually_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0,δ∈Set.Ioi 0).and hm).exists

omit [AddCommGroup V] [Module ℂ V] in
theorem sep_move {δ : ℝ} {w : Word V} (h : w.Pairwise (Sep δ)) (a : Space) :
    (w.map (move a)).Pairwise (Sep δ) := by
  rw [List.pairwise_map]
  refine h.imp fun hpq x hx y hy=>?_
  have hxy := hpq (x-a) (shift_supp hx) (y-a) (shift_supp hy)
  convert hxy using 2; abel

omit [AddCommGroup V] [Module ℂ V] in
theorem back_sep {u v : Word V} {δ t : ℝ}
    (h : (u++v).Pairwise (Sep δ))
    (cross : ∀ p∈u,∀ q∈v,∀ x∈tsupport p.2,∀ y∈tsupport q.2,y 3+δ≤x 3)
    (ht : 0≤t) : (u++back t v).Pairwise (Sep δ) := by
  have h' := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨h'.1,sep_move h'.2.1 (-t • e₃),?_⟩
  intro p hp q hq x hx y hy
  obtain ⟨r,hr,z,hz,hyz⟩ := back_supp hq hy
  have hc := cross p hp r hr x hx z hz
  have htime : δ ≤ (x-y) 3 := by
    rw [PiLp.sub_apply]
    linarith
  exact htime.trans ((le_abs_self _).trans (by
    rw [←Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _))

omit [AddCommGroup V] [Module ℂ V] in
theorem back_disjoined {u v : Word V} (h : Disjoined (u++v))
    (hu : Above u) (hv : Below v) {t : ℝ} (ht : 0≤t) :
    Disjoined (u++back t v) := by
  obtain ⟨r,hr,hs⟩ := actualHalfCommonMargin h
  obtain ⟨η,hη,hcross⟩ := crossMargin h hu hv
  let δ := min r η
  have hδ : 0<δ := lt_min hr hη
  have hsep := back_sep (δ:=δ) (h:=hs.imp fun hpq x hx y hy=>
    (min_le_left _ _).trans (hpq x hx y hy))
    (fun p hp q hq x hx y hy=>by dsimp [δ]; linarith [hcross p hp q hq x hx y hy,min_le_right r η]) ht
  refine ⟨fun p hp=>?_,hsep.imp fun hpq=>Set.disjoint_left.2 fun x hx hy=>?_⟩
  · rcases List.mem_append.mp hp with hp|hp
    · exact h.1 p (List.mem_append_left _ hp)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact compact_shift (h.1 q (List.mem_append_right _ hq)) _
  · exact hδ.not_ge (by simpa using hpq x hx x hy)

/-- Uniform bound for one fixed roster of already small supports,
independent of the earlier translation t of the second half. -/
theorem bounded_small_disjoined {ℓ ρ : ℝ} (hℓ : 0<ℓ)
    (s : Words.SmearedLaws W) (cells : Words.CellBounded ℓ W)
    {u v : Word V} (h : Disjoined (u++v)) (hu : Above u) (hv : Below v)
    {q : ℕ} (len : (u++v).length=q)
    (hρ : 0<ρ) (hq : (q+1)*(4*ρ)≤ℓ) (small : ∀ p∈u++v,Near ρ p) :
    ∃ B : ℝ,∀ t≥0,‖W (u++back t v)‖≤B := by
  classical
  obtain ⟨C,hC⟩ := cells
  obtain ⟨r,hr,hs⟩ := actualHalfCommonMargin h
  obtain ⟨η,hη,hcross⟩ := crossMargin h hu hv
  let δ := min r η
  have hδ : 0<δ := lt_min hr hη
  let κ : Kind V := ⟨((u++v).map Prod.fst).toFinset,min ρ (min δ 1)⟩
  have hε : 0<κ.ε := lt_min hρ (lt_min hδ one_pos)
  have hA := factor_pos C hε
  obtain ⟨B,hB,H⟩ := exists_size (C.r κ.labels) (u++v)
  refine ⟨(factor C κ*B)^q,fun t ht=>?_⟩
  obtain ⟨y,_,hy⟩ := place len hℓ hρ (show κ.ε≤ρ from min_le_left _ _) hq small t 0
  let c : V×Test→Fin 4→ℤ := fun p=>cellOf ℓ (tsupport p.2)
  have hv' := back_disjoined h hu hv ht
  have hshift : List.Forall₂ (ShiftOf (-y)) (u++back t v)
      ((u++back t v).map (move (-y))) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      fun e _=>⟨rfl,fun x=>by simp [move,shift_apply]⟩)
  rw [←s.translation (-y) _ _ hv' hshift]
  have hsep := sep_move (back_sep (δ:=δ)
    (hs.imp fun hpq x hx y hy=>(min_le_left _ _).trans (hpq x hx y hy))
    (fun p hp q hq x hx y hy=>by dsimp [δ]; linarith [hcross p hp q hq x hx y hy,min_le_right r η]) ht) (-y)
  refine (hC (fun _=>κ) c _ ⟨?_,?_,?_,?_⟩).trans ?_
  · intro p hp
    obtain ⟨r,hr,he,_⟩ := (hy _ hp).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,he.symm⟩)
  · exact fun _ _=>⟨hε,(min_le_right _ _).trans (min_le_right _ _)⟩
  · exact fun _ hp=>sub_cellOf hℓ hε (hy _ hp).1
  · refine hsep.imp fun hpq _ x hx y hy=>?_
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hpq x hx y hy)
  · let f : V×Test→ℝ := fun p=>factor C κ*size (C.r κ.labels) p.2
    have key := prod_count (f:=f) (mul_pos hA hB).le (le_refl (1:ℝ)) (fun _=>false)
      ((u++back t v).map (move (-y))) (fun _ _=>mul_nonneg hA.le (size_nonneg _ _))
      fun p hp=>by
        obtain ⟨r,hr,_,hs⟩ := (hy _ hp).2
        exact mul_le_mul_of_nonneg_left ((hs _).trans (H r hr)) hA.le
    refine key.trans_eq ?_
    rw [one_pow,mul_one,List.length_map,List.length_append,back,List.length_map,←List.length_append,len]

/-- Exact broad analogue of the original Periodic.boundedNode.
Smeared laws and CellBounded come directly from the same periods,
and finite arbitrary disjoined words are split by the exact donor. -/
theorem boundedBroadFromPeriods
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (w v : Word V) (hw : HalfDisjoined w) (hv : HalfDisjoined v) :
    ∃ B : ℝ,∀ t : ℝ≥0,‖W (actualHalfReflect o w++Point.move (actualEarlierVector t) v)‖≤B := by
  obtain ⟨law,ℓ,hℓ,cells⟩ := Words.lawNode V o W d S p lim
  let u := actualHalfReflect o w
  have hu : Above u := (actualHalfReflectWord o hw).2
  have hjoin : Disjoined (u++v) := actualHalfReflectJoin o hw hv
  let q := (u++v).length
  let ρ := ℓ/(4*((q:ℝ)+1))
  have hρ : 0<ρ := by unfold ρ; positivity
  have hq : (q+1)*(4*ρ)≤ℓ := by
    have h : ρ*(4*((q:ℝ)+1))=ℓ := div_mul_cancel₀ _ (by positivity)
    linarith
  have key := refine_outer_disjoined law Periodic.splitNode hρ q
    (I:=Set.Ici (0:ℝ)) (X:=fun _=>1)
    (fun _=>[]) (fun t=>t.val)
    (fun _ _ h a b t=>by simpa using back_disjoined h a b t.property)
    (fun a b len h ha hb small=>by
      obtain ⟨B,hB⟩ := bounded_small_disjoined hℓ law cells h ha hb len hρ hq small
      exact ⟨B,fun t=>by simpa using hB t t.property⟩)
    (u:=u) (v:=v) rfl hjoin hu hv.2
  obtain ⟨B,hB⟩ := key
  refine ⟨B,fun t=>?_⟩
  simpa [u,back,Point.move,actualEarlierVector,move] using hB ⟨(t:ℝ),t.property⟩

end
end TargetReconstruction.Periodic.Chain.Broad

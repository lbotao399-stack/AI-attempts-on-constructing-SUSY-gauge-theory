import StripFiber

/-! # Freezing the fine links read by the strip

Both reflected copies use the same values on the positive strip and
independent Haar links elsewhere. The boundary spatial links are shared.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section

variable {N : ℕ+}

/-- Include the two fine links of each coarse transporter starting in
the enlarged strip, and the reflected fine edges. -/
def stripEdges (N : ℕ+) (j : ℕ) : Finset (FineEdge N) := by
  classical
  let L := traceStrip N 3 ((2+j*2)+(2+j*2))
  exact Finset.univ.filter fun e => ∃ x ∈ L, ∃ i : Fin 4,
    e = (fineSite x,i) ∨ e = (fineSite x + unitStep i,i) ∨
    e = edgeMirror (fineSite x,i) ∨ e = edgeMirror (fineSite x + unitStep i,i)

def frozenHalf (U : GaugeField (N*2)) (j : ℕ) : Measure (GaugeField (N*2)) :=
  (gaugeMeasure (N*2)).map (linkPatch (stripEdges N j) U)

instance frozenHalf_finite (U : GaugeField (N*2)) (j : ℕ) :
    IsFiniteMeasure (frozenHalf U j) := by unfold frozenHalf; infer_instance

def frozenPair (j : ℕ) (U : GaugeField (N*2))
    (z : GaugeField (N*2) × GaugeField (N*2)) : GaugeField (N*2) :=
  splice U (linkPatch (stripEdges N j) U z.1) (linkPatch (stripEdges N j) U z.2)

private theorem patchPair_measurable (s : Finset (FineEdge N)) :
    Measurable (fun p : GaugeField (N*2) × GaugeField (N*2) × GaugeField (N*2) =>
      splice p.1 (linkPatch s p.1 p.2.1) (linkPatch s p.1 p.2.2)) := by
  have h := (linkPatch_haar s).measurable
  let X := GaugeField (N*2)
  let a := fun p : X × X × X => (p.1,p.2.1)
  let b := fun p : X × X × X => (p.1,p.2.2)
  have ha : Measurable a := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hb : Measurable b := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let k := fun p : X × X × X => (p.1,linkPatch s p.1 p.2.1,linkPatch s p.1 p.2.2)
  have hk : Measurable k := measurable_fst.prodMk ((h.comp ha).prodMk (h.comp hb))
  exact (splice_haar N).measurable.comp hk

theorem frozenPair_measurable (j : ℕ) :
    Measurable (Function.uncurry (frozenPair (N:=N) j)) :=
  patchPair_measurable (stripEdges N j)

theorem frozenHalf_splice (U : GaugeField (N*2)) (j : ℕ) :
    let μ := gaugeMeasure (N*2)
    spliceMeasure U (frozenHalf U j) = (μ.prod μ).map (frozenPair j U) := by
  intro μ
  have h : Measurable (linkPatch (stripEdges N j) U) :=
    (linkPatch_haar (stripEdges N j)).measurable.comp (measurable_const.prodMk measurable_id)
  rw [spliceMeasure,frozenHalf,Measure.map_prod_map _ _ h h,
    Measure.map_map (splice_continuous U).measurable (h.prodMap h)]
  rfl

theorem frozenPair_strip (cut : Lattice N) (t : ℝ) (j : ℕ) (U : GaugeField (N*2))
    (z : GaugeField (N*2) × GaugeField (N*2)) :
    stripWeight cut t j (frozenPair j U z) = stripWeight cut t j (splice U U U) := by
  classical
  have he (e : FineEdge N) (ha : e ∈ stripEdges N j) (hb : edgeMirror e ∈ stripEdges N j) :
      frozenPair j U z e = splice U U U e := by
    simp only [frozenPair,splice,linkPatch,mirrorFineLinks_edge,if_pos ha,if_pos hb]
  unfold stripWeight
  apply congrArg Real.exp
  apply traceStrip_local
  rintro ⟨x,i⟩ hx _
  change x ∈ traceStrip N 3 ((2+j*2)+(2+j*2)) at hx
  refine congrArg₂ (· * ·) (he (fineSite x,i) ?_ ?_) (he (fineSite x + unitStep i,i) ?_ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,i,Or.inl rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,i,Or.inr (Or.inr (Or.inl rfl))⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,i,Or.inr (Or.inl rfl)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,i,Or.inr (Or.inr (Or.inr rfl))⟩

theorem frozenHalf_strip (cut : Lattice N) (t : ℝ) (j : ℕ) (U : GaugeField (N*2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ V ∂spliceMeasure U (frozenHalf U j), stripWeight cut t j V = r := by
  refine ⟨stripWeight cut t j (splice U U U),Real.exp_pos _,?_⟩
  have h : Measurable (frozenPair j U) :=
    (frozenPair_measurable (N:=N) j).comp (f:=fun x => (U,x)) (measurable_const.prodMk measurable_id)
  rw [frozenHalf_splice]
  apply (ae_map_iff h.aemeasurable (p := fun V => stripWeight cut t j V = stripWeight cut t j (splice U U U))
    (measurableSet_eq_fun (stripWeight_continuous cut t j).measurable measurable_const)).mpr
  exact ae_of_all _ (frozenPair_strip cut t j U)

end
end Paper.Reflection

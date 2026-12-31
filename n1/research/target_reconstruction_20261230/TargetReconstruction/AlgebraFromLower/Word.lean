import TargetReconstruction.AlgebraFromLower.Nodes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # The flux around a word as a sum of single-field terms -/

namespace TargetReconstruction.LowerAlgebra
open Filter Paper TargetReconstruction.Lower
open TargetReconstruction.Words (der SmearedLaws)
open scoped ComplexConjugate Topology ContDiff SchwartzMap Manifold
noncomputable section

namespace A_Word
variable {V : Type} {u w t z : Word V} {e : V × Test} {χ ψ : Test}

/-- Separate the first field from the others inside the region where χ is one. -/
theorem firstShell (hd : Disjoined (u ++ e :: (w ++ t)))
    (h : Shell χ (e :: w) (u ++ t)) :
    ∃ ψ, Shell ψ [e] (u ++ (w ++ t)) := by
  let r := u ++ (w ++ t)
  let F := (Passage.zone χ)ᶜ ∪ ⋃ b ∈ {b | b ∈ r}, tsupport b.2
  have closed : IsClosed F := isOpen_interior.isClosed_compl.union
    (r.finite_toSet.isClosed_biUnion fun b _ => isClosed_tsupport b.2)
  have sep : Disjoint F (tsupport e.2) := by
    refine Set.disjoint_right.mpr fun x hx hxF => ?_
    rcases hxF with hχ | hr
    · exact hχ (mem_interior_iff_mem_nhds.mpr (h.one e List.mem_cons_self x hx))
    obtain ⟨b,hb,hxb⟩ := Set.mem_iUnion₂.mp hr
    exact Set.disjoint_left.mp ((Passage.slot.mp hd).2.2 b hb) hx hxb
  obtain ⟨g,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) 𝓘(ℝ, Space) closed (isClosed_tsupport _) sep
  have away (x) (hx : x ∈ F) : x ∉ tsupport (⇑g) :=
    notMem_tsupport_iff_eventuallyEq.mpr (h0.filter_mono (nhds_le_nhdsSet hx))
  have sub : tsupport (⇑g) ⊆ Passage.zone χ :=
    fun x hx => by_contra fun hn => away x (.inl hn) hx
  have cg : HasCompactSupport (⇑g) := h.compact.isCompact.of_isClosed_subset
    (isClosed_tsupport _) (sub.trans (Passage.zoneSub χ))
  have cc := cg.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let ψ : Test := cc.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp g.contMDiff))
  refine ⟨ψ, ⟨cc, ?_, ?_⟩, ?_⟩
  · intro b hb x hx
    obtain rfl := List.mem_singleton.mp hb
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change (g y : ℂ) = 1
    rw [hy, Complex.ofReal_one]
  · intro b hb
    refine Set.disjoint_left.mpr fun x hx hxb => away x (.inr ?_) ?_
    · exact Set.mem_iUnion₂.mpr ⟨b,hb,hxb⟩
    · exact tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (⇑g) hx
  · intro x
    exact Complex.conj_ofReal (g x)

theorem vanishes {f : Test} (h : Disjoint (tsupport χ) (tsupport f))
    {x : Space} (hx : x ∈ tsupport f) : ∀ᶠ y in 𝓝 x, χ y = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (Set.disjoint_right.mp h hx)

/-- The difference is a real shell around the remaining word. -/
theorem tailShell (h : Shell χ (e :: w) (u ++ t))
    (hp : Shell ψ [e] (u ++ (w ++ t))) :
    Shell (χ - ψ) w ((u ++ [e]) ++ t) := by
  have sep (b) (hb : b ∈ u ++ t) : Disjoint (tsupport (χ - ψ)) (tsupport b.2) := by
    have hb' : b ∈ u ++ (w ++ t) := (List.mem_append.mp hb).elim
      (List.mem_append_left _) (fun ht => List.mem_append_right _ (List.mem_append_right _ ht))
    refine Set.disjoint_right.mpr fun x hx => notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [vanishes (h.off b hb) hx, vanishes (hp.off b hb') hx] with y hy hz
    change (χ - ψ) y = 0
    simp only [sub_apply, hy, hz, sub_self]
  refine ⟨⟨h.compact.sub hp.compact, ?_, ?_⟩, fun x => by simp [h.real, hp.real]⟩
  · intro b hb x hx
    have hb' : b ∈ u ++ (w ++ t) := List.mem_append_right _ (List.mem_append_left _ hb)
    filter_upwards [h.one b (List.mem_cons_of_mem _ hb) x hx, vanishes (hp.off b hb') hx]
      with y hy hz
    simp only [sub_apply, hy, hz, sub_zero]
  · simp only [List.forall_mem_append, List.forall_mem_singleton] at sep ⊢
    refine ⟨⟨sep.1, Set.disjoint_right.mpr fun x hx =>
      notMem_tsupport_iff_eventuallyEq.mpr ?_⟩, sep.2⟩
    filter_upwards [h.one e List.mem_cons_self x hx, hp.one e List.mem_cons_self x hx]
      with y hy hz
    change (χ - ψ) y = 0
    simp only [sub_apply, hy, hz, sub_self]

theorem insertDer (h : Shell χ w u) (hd : Disjoined z)
    (cover : ∀ b ∈ z, b ∈ w ∨ b ∈ u) (v : V) (μ : Fin 4) :
    Disjoined ((v, der μ χ) :: z) := by
  refine (Passage.slot (p := []) (s := z) (e := (v,der μ χ))).mpr
    ⟨hd, h.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (Passage.derSub μ χ), ?_⟩
  intro b hb
  rcases cover b hb with hw | hu
  · exact (Passage.zoneDer χ μ).symm.mono_right fun x hx =>
      mem_interior_iff_mem_nhds.mpr (h.one b hw x hx)
  · exact (h.off b hu).mono_left (Passage.derSub μ χ)

variable [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ} {o : Ops V} {G : Points V}
  {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}

theorem splitFlux (law : SmearedLaws W) (J : Fin 4 → V)
    (hp : ∀ v μ, Disjoined ((v, der μ ψ) :: z))
    (hr : ∀ v μ, Disjoined ((v, der μ (χ - ψ)) :: z)) :
    shellFlux W J χ z = shellFlux W J ψ z + shellFlux W J (χ - ψ) z := by
  have add (μ : Fin 4) : der μ χ = der μ ψ + der μ (χ - ψ) := by
    unfold der
    rw [← LineDeriv.lineDerivOp_add, add_sub_cancel]
  unfold shellFlux
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_add, add μ]
  exact congrArg (wt μ * ·) (by
    simpa only [one_smul, one_mul, List.nil_append] using
      law.linear_test [] z 1 (J μ) _ _ (hp _ μ) (hr _ μ))

/-- Move the derivatives to the current and use its conservation. -/
theorem emptyFlux (cl : Calc o W G d) (car : Carrier o G d J D)
    (hd : Disjoined z) (h : Shell χ [] z) : shellFlux W J χ z = 0 := by
  have ins (a : V) : Disjoined ((a,χ) :: z) :=
    (Passage.slot (p := []) (s := z) (e := (a,χ))).mpr ⟨hd,h.compact,h.off⟩
  have lin (a b : V) (c : ℂ) :
      W ((c • a + b,χ) :: z) = c * W ((a,χ) :: z) + W ((b,χ) :: z) :=
    cl.laws.linear_label [] z c a b χ (ins a)
  let L : V →ₗ[ℂ] ℂ := {
    toFun := fun a => W ((a,χ) :: z)
    map_add' := fun a b => by simpa using lin a b 1
    map_smul' := fun c a => by
      have zero : W ((0,χ) :: z) = 0 := by simpa using (lin 0 0 1).symm
      simpa [zero] using lin a 0 c }
  have hz : L (∑ μ, (if μ = 3 then Complex.I else 1 : ℂ) • d μ (J μ)) = 0 :=
    cl.zero _ car.conserved [] z χ (ins _)
  rw [map_sum] at hz
  have eq := congrArg (fun c : ℂ => -Complex.I * c) hz
  simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_zero] at eq
  unfold shellFlux
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl fun μ _ => ?_).trans eq
  have deriv : L (d μ (J μ)) = -W ((J μ,der μ χ) :: z) :=
    cl.derivative μ (J μ) [] z χ (ins _)
  have coeff : wt μ = -Complex.I * (if μ = 3 then Complex.I else 1) := by
    by_cases hμ : μ = 3 <;> simp [wt, Flux.Bump.weight, hμ]
  rw [deriv, coeff, mul_assoc, mul_neg, mul_neg]

end A_Word

theorem wordNode : WordNode := by
  intro V _ _ o W G d J D cl car field u w t
  induction w generalizing u with
  | nil =>
    intro χ hd h
    simp only [List.append_nil, hits, List.map_nil, List.sum_nil] at hd ⊢
    exact A_Word.emptyFlux cl car hd h
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    intro χ hd h
    simp only [List.append_assoc, List.cons_append] at hd ⊢
    obtain ⟨ψ,hp⟩ := A_Word.firstShell hd h
    have hr := A_Word.tailShell h hp
    have split := A_Word.splitFlux cl.laws J (A_Word.insertDer hp hd (by
      simp only [List.mem_append, List.mem_cons]
      tauto)) (A_Word.insertDer hr hd (by
      simp only [List.mem_append, List.mem_cons]
      tauto))
    have tail := ih (u ++ [(v,f)]) (χ - ψ)
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd) hr
    simp only [List.append_assoc, List.cons_append, List.nil_append] at tail
    rw [split, field u (w ++ t) v f ψ hd hp, tail]
    simp only [hits, parW, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, List.sum_cons, List.append_assoc, List.cons_append, List.nil_append]

end
end TargetReconstruction.LowerAlgebra

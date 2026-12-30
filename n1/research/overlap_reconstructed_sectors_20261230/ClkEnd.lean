import ClkWord
import TubEnd

/-!
# The set integral for arbitrary pairs of product-space Schwartz tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {C : Central T} {F : C.Λ → Sector T}

theorem fibre_average (b : Fibres C F) : Averages (family C F) := by
  intro w p
  obtain ⟨j,e⟩ := b.value w p
  have g := e Set.univ MeasurableSet.univ
  rw [setIntegral_univ,C.univ] at g
  exact ⟨j,g⟩

theorem on_event (h : Fields T) (b : Fibres C F)
    {v z : T.H} {w y : ∀ x, (F x).H} (u : Approx (family C F) v w)
    (t : Approx (family C F) z y) {E : Set C.Λ} (e : MeasurableSet E) :
    ∫ x in E, ⟪w x,y x⟫_ℂ ∂C.μ = ⟪v,C.R E z⟫_ℂ := by
  obtain ⟨X,p,r,rx⟩ := u
  obtain ⟨Y,q,s,sx⟩ := t
  have a := fibre_average b
  have i (n : ℕ) : Integrable (fun x => ⟪pkt (F x) (X n),pkt (F x) (Y n)⟫_ℂ) C.μ :=
    (average h a b.fields (q n) (p n)).1
  refine (limit_average (μ := C.μ.restrict E)
    (u := fun n x => ⟪pkt (F x) (X n),pkt (F x) (Y n)⟫_ℂ)
    (v := fun x => ⟪w x,y x⟫_ℂ) (c := ⟪v,C.R E z⟫_ℂ)
    (fun n => (i n).restrict) ?_ ?_ ?_).2
  · apply ae_restrict_of_ae
    filter_upwards [rx,sx] with x l m
    exact l.inner m
  · exact (r.inner (((C.R E).continuous.tendsto z).comp s)).congr
      fun n => (event_pkt h b e (p n) (q n)).symm
  intro ε g
  have fst : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have snd : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have m := (((r.comp fst).sub (r.comp snd)).norm.mul (s.comp fst).norm).add
    ((r.comp snd).norm.mul ((s.comp fst).sub (s.comp snd)).norm)
  simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at m
  obtain ⟨N,bN⟩ := eventually_atTop_prod_self'.mp (m.eventually (gt_mem_nhds g))
  refine ⟨N,fun j hj k hk => ?_⟩
  exact (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => norm_nonneg _)
    ((i j).sub (i k)).norm).trans
      ((difference h a b.fields (p j) (p k) (q j) (q k)).trans (bN j hj k hk).le)

theorem events : EventClaim := by
  intro T C F h b v z w y u t
  exact ⟨(pairing h (fibre_average b) b.fields u t).1,
    fun _ e => on_event h b (approximate u) (approximate t) e⟩

#print axioms ReconstructedSectors.fibre_average
#print axioms ReconstructedSectors.on_event
#print axioms ReconstructedSectors.events
end ReconstructedSectors

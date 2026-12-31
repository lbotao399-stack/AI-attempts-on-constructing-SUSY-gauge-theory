import GapAverage.Nodes
import TargetReconstruction.Root.Laws
import TargetReconstruction.AverageInputs.Settle
import TargetReconstruction.AverageInputs.Square
import TargetReconstruction.AverageInputs.SectorForms

/-! # Zero fields in a sector and the rank of two-point functions -/

noncomputable section
open MeasureTheory Filter TargetReconstruction TargetReconstruction.Average
open Module (finrank)
open scoped Topology InnerProductSpace

namespace GapAverage

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- If the second field vanishes, the two-point function vanishes on the tube and hence on the ordered supports. -/
private theorem seen_two_zero (hT : Wightman o T) (u v : V) (hv : Zero T v)
    {g h : Test} (hs : Separated g h) : seenValue T [(u,g),(v,h)] = 0 := by
  have hz := Wick.tube_zero (hT.analytic ![u,v]) fun f _ => by
    have lim := (hT.boundary ![u,v] f).2
    have z : T.word (List.ofFn fun i : Fin 2 => (![u,v] i, f i)) ⟨T.vacuum, hT.vacuum_mem⟩ = 0 := by
      change T.field u (f 0) (T.field v (f 1) _) = 0
      rw [hv, LinearMap.zero_apply, map_zero]
    rw [z, Submodule.coe_zero, inner_zero_right] at lim
    exact lim
  rw [Sector.seen_two]
  unfold Sector.smear
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  by_cases hy : y ∈ Set.pi Set.univ fun j => tsupport ((![g,h] : Fin 2 → Test) j)
  · have ht := Wick.euclidean_mem (y := y) fun i j ij => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert i j; decide
      exact hs.2.2 _ (hy 0 (Set.mem_univ _)) _ (hy 1 (Set.mem_univ _))
    rw [hz _ ht, mul_zero]
  · rw [Wick.prod_eq_zero ![g,h] hy, zero_mul]

/-- Use the linear form in the second label when the supports are ordered, and zero otherwise. -/
private theorem two_form (hT : Wightman o T) (u : V) (g h : Test) :
    ∃ L : V →ₗ[ℂ] ℂ, (Separated g h → ∀ v, L v = seenValue T [(u,g),(v,h)]) ∧ ∀ v, Zero T v → L v = 0 := by
  classical
  by_cases hs : Separated g h
  · have ord : ∀ i j : Fin 2, i < j → Separated (![g,h] i) (![g,h] j) := by
      intro i j ij
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert i j; decide
      exact hs
    let L := (Sector.formOf hT (f := ![g,h]) (by decide) ord).toLinearMap ![u,0] 1
    have e (v : V) : L v = seenValue T [(u,g),(v,h)] := by
      rw [Sector.seen_two]
      change Sector.smear T ![g,h] (Function.update ![u,0] 1 v) = _
      have upd : Function.update (![u,0] : Fin 2 → V) 1 v = ![u,v] := by
        funext i
        fin_cases i <;> simp
      rw [upd]
    exact ⟨L, fun _ => e, fun v hv => (e v).trans (seen_two_zero hT u v hv hs)⟩
  · exact ⟨0, fun h' => (hs h').elim, fun _ _ => rfl⟩

/-- The doubled words force the order of the two supports eventually. -/
private theorem eventually_separated {G : Points V} {u v : ℕ → V} {g h : ℕ → Test} {a : ℂ}
    (hs : Settles o G (fun q => [(u q, g q), (v q, h q)]) a) :
    ∀ᶠ q in atTop, Separated (g q) (h q) := by
  filter_upwards [hs.square 1 one_pos] with q ⟨_, hm, _⟩
  have hd := Settle.decreasing hm
  exact ⟨hd.1 _ (List.mem_cons_self ..), hd.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    (List.pairwise_cons.mp hd.2).1 _ (List.mem_cons_self ..)⟩

section
variable {D : Type} [AddCommGroup D] [Module ℂ D] {n : ℕ}

/-- Pointwise convergence on a basis gives convergence at each vector. -/
private theorem tendsto_of_basis (b : Module.Basis (Fin (finrank ℂ D)) ℂ D)
    (A : ℕ → D →ₗ[ℂ] (Fin n → ℂ)) (L : D →ₗ[ℂ] (Fin n → ℂ))
    (lim : ∀ i, Tendsto (fun q => A q (b i)) atTop (𝓝 (L (b i)))) (v : D) :
    Tendsto (fun q => A q v) atTop (𝓝 (L v)) := by
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ => (lim i).const_smul _

/-- A basis of the limiting range lifts to vectors whose images are eventually independent. -/
private theorem ker_bound [FiniteDimensional ℂ D] (W : Submodule ℂ D) (A : ℕ → D →ₗ[ℂ] (Fin n → ℂ)) (m : ℕ → D →ₗ[ℂ] D)
    (L : D →ₗ[ℂ] (Fin n → ℂ)) (hW : ∀ q, W ≤ (A q).ker)
    (lim : ∀ v, Tendsto (fun q => A q (m q v)) atTop (𝓝 (L v))) :
    finrank ℂ W ≤ finrank ℂ L.ker := by
  let b := Module.finBasis ℂ L.range
  choose v hv using fun i => (b i).property
  have ht : Tendsto (fun q i => A q (m q (v i))) atTop (𝓝 (L.range.subtype ∘ b)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hi := lim (v i)
    rw [hv i] at hi
    exact hi
  obtain ⟨q, hq⟩ := (ht.eventually (b.linearIndependent.map' _ L.range.ker_subtype).eventually).exists
  have hi : LinearIndependent ℂ (fun i => (A q).rangeRestrict (m q (v i))) :=
    LinearIndependent.of_comp (A q).range.subtype hq
  have hr := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hr
  have hw := Submodule.finrank_mono (hW q)
  have hq' := (A q).finrank_range_add_finrank_ker
  have hl := L.finrank_range_add_finrank_ker
  omega
end

/-- The two-point limits bound the dimension of the zero fields in almost every sector by that of the null labels in E. -/
theorem rankNode : RankNode := by
  rintro V _ _ o G T hT _ hc hn ⟨c, hc'⟩ S _ P F dec D hD ⟨n, u, m, g, h, l, E, hs, hE, hdim⟩
  let b := Module.finBasis ℂ D
  let w (p : Fin n × Fin (finrank ℂ D)) (q : ℕ) : Word V :=
    [(u q p.1, g q p.1), ((m q (b p.2) : V), h q p.1)]
  obtain ⟨φ, hφ, conv⟩ := settleNode_of squareNode meanNode V o G T hT hc S P F dec _ w
    (fun p => l p.1 (b p.2)) (fun p => hs p.1 (b p.2))
  filter_upwards [conv, Laws.kernel dec hc'] with s lim ker
  let W := ⨅ f, LinearMap.ker ((Laws.op (dec.wightman s) f).comp D.subtype)
  have mem (v : D) : v ∈ W ↔ Zero (F s) (v : V) := Submodule.mem_iInf _
  have le : E ≤ W := fun v hv => (mem v).2 (ker _ (hn _ (hE v hv)))
  choose R eval van using fun q i => two_form (dec.wightman s) (u q i) (g q i) (h q i)
  let A (k : ℕ) := (LinearMap.pi (R (φ k))).comp D.subtype
  have hW (k : ℕ) : W ≤ (A k).ker := by
    intro v hv
    exact LinearMap.mem_ker.mpr (funext fun i => van _ i _ ((mem v).1 hv))
  have ht (j : Fin (finrank ℂ D)) :
      Tendsto (fun k => A k (m (φ k) (b j))) atTop (𝓝 (LinearMap.pi l (b j))) := by
    refine tendsto_pi_nhds.mpr fun i => (lim (i,j)).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_separated (hs i (b j)))] with k hk
    exact (eval _ i hk _).symm
  have bound := ker_bound W A (fun k => m (φ k)) (LinearMap.pi l) hW
    (tendsto_of_basis b (fun k => (A k).comp (m (φ k))) (LinearMap.pi l) ht)
  rw [LinearMap.ker_pi] at bound
  have eq := Submodule.eq_of_le_of_finrank_le le (bound.trans hdim)
  intro v hv hz
  exact hE ⟨v,hv⟩ (eq.symm ▸ (mem ⟨v,hv⟩).2 hz)

end GapAverage

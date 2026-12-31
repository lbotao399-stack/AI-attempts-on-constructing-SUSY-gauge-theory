import TargetReconstruction.FluxInputs.ExchangeWedge
import TargetReconstruction.FluxInputs.ExchangeLabels
import TargetReconstruction.FluxInputs.ExchangeGeometry
import TargetReconstruction.Reconstruction.Axioms
import TargetReconstruction.VacuumSectors.FromWightman

namespace TargetReconstruction.Flux
open Paper Donor
noncomputable section

namespace Exchange

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

/-- The donor functions are holomorphic and agree with the transformed Euclidean data. -/
theorem functions (h : Wightman o T) (r : Regular T) (c : Continues T G) (n : ℕ) :
    ∃ W : (Fin n → V) → (Fin n → Fin 4 → ℂ) → ℂ,
      (∀ v, DifferentiableOn ℂ (W v) (LatticeGap.tube n)) ∧
      (∀ v (x : Fin n → GoT.E4), (∀ i j, i < j → x i 0 < x j 0) →
        W v (LatticeGap.euclid x) = oldPoints G n x v) ∧
      ∀ v z, T.continued v z = W v (fun j => toOldC (z j)) := by
  obtain ⟨U, Ω, φ, W, hw, eq⟩ := fromWightman V o T h r
  have f (v : Fin n → V) (z : Fin n → Fin 4 → ℂ) :
      T.continued v z = W n v (fun j => toOldC (z j)) := by simp only [eq, new]
  refine ⟨W n, fun v => (hw.continues n v).1, ?_, f⟩
  intro v x hx
  have e : LatticeGap.euclid x = fun j => toOldC (euclidean (fun a => point (x a)) j) := by
    funext j μ
    fin_cases μ <;> simp [LatticeGap.euclid, point, euclidean, toOldC, mul_comm]
  rw [e, ← f]
  exact c n v _ (fun i j hij => by simpa [point] using hx i j hij)

/-- Exchanging the adjacent slots commutes with changing coordinates. -/
theorem insert_swap (i : Fin k) (q : (Fin k → Fin 4 → ℂ) × (Fin 4 → ℂ)) :
    insert i q ∘ Equiv.swap i.castSucc i.succ =
      fun j => toOldC (i.succ.insertNth (α := fun _ => Fin 4 → ℂ) q.2 q.1 j) := by
  rw [← swap_insert]
  rfl

end Exchange

/-- The two orders of an odd current and a spacelike neighbour have one holomorphic extension. -/
theorem exchangeNode : ExchangeNode := by
  intro V _ _ o G ax T h r c J hJ k i u p x y hp hy hxy
  obtain ⟨W, dW, hW, eq⟩ := Exchange.functions h r c (k+1)
  obtain ⟨e, he, hw⟩ := Exchange.at_wedge i hp x y hy hxy
  let L := i.castSucc.insertNth (α := fun _ => V) J u
  let R := i.succ.insertNth (α := fun _ => V) J (Function.update u i (o.par (u i)))
  have st (z : Fin (k+1) → GoT.E4) (hz : Function.Injective z) :
      oldPoints G (k+1) z L = oldPoints G (k+1) (z ∘ Equiv.swap i.castSucc i.succ) R :=
    Exchange.statistics ax (point_injective.comp hz) hJ i u
  obtain ⟨N, oN, sub, E, dE, left, right⟩ := Exchange.wedge (toAxioms V o G ax)
    W dW hW (i := i.castSucc) (j := i.succ) rfl L R st he isCompact_singleton
    (Set.singleton_subset_iff.mpr hw)
  have d := Exchange.insert_diff i
  refine ⟨Exchange.insert i ⁻¹' N, E ∘ Exchange.insert i, oN.preimage d.continuous,
    sub (Set.mem_singleton _), dE.comp d.differentiableOn (fun _ hq => hq), ?_, ?_⟩
  · intro q hq ht
    exact (left _ hq (Exchange.tube_map ht)).trans (eq L _).symm
  · intro q hq ht
    have m := Exchange.tube_map ht
    rw [← Exchange.insert_swap i q] at m
    have a := right _ hq m
    rw [Exchange.insert_swap] at a
    exact a.trans (eq R _).symm

end
end TargetReconstruction.Flux

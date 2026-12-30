import MassLift.Subseq

/-! Moving rows in a positive form, with an asymptotically conjugate reflected row. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {ι : Type} [Fintype ι]

theorem moving_form {A : ℕ → ι → ι → ℂ} {x y : ℕ → ι → ℂ}
    (b : ∀ j k, LateBound (fun N => A N j k))
    (h : ∀ c : ι → ℂ, real_positive (fun N => ∑ j, ∑ k, star (c j) * c k * A N j k))
    (r : ∀ k, LateBound (fun N => x N k))
    (d : ∀ j, Tendsto (fun N => y N j - star (x N j)) atTop (𝓝 0)) :
    real_positive (fun N => ∑ j, ∑ k, y N j * x N k * A N j k) := by
  apply real_positive.subsequence
  intro p hp
  let v (N : ℕ) : ι ⊕ (ι × ι) → ℂ :=
    Sum.elim (x (p N)) (fun jk => A (p N) jk.1 jk.2)
  have bound : ∀ j, LateBound (fun N => v N j) := by
    rintro (j|⟨j,k⟩)
    · exact (r j).select hp
    · exact (b j k).select hp
  obtain ⟨q,z,hq,hz⟩ := finite_limits v bound
  let c := fun j => z (Sum.inl j)
  let M := fun j k => z (Sum.inr (j,k))
  let t := p ∘ q
  have ht : StrictMono t := hp.comp hq
  have hx (j : ι) : Tendsto (fun i => x (t i) j) atTop (𝓝 (c j)) := hz (.inl j)
  have ha (j k : ι) : Tendsto (fun i => A (t i) j k) atTop (𝓝 (M j k)) := hz (.inr (j,k))
  have hy (j : ι) : Tendsto (fun i => y (t i) j) atTop (𝓝 (star (c j))) := by
    have e : Tendsto (fun i => y (t i) j - star (x (t i) j)) atTop (𝓝 0) :=
      (d j).comp ht.tendsto_atTop
    simpa only [sub_add_cancel,zero_add] using e.add (hx j).star
  have left : Tendsto (fun i => ∑ j, ∑ k, star (c j) * c k * A (t i) j k)
      atTop (𝓝 (∑ j, ∑ k, star (c j) * c k * M j k)) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ => (ha j k).const_mul _
  have right : Tendsto (fun i => ∑ j, ∑ k, y (t i) j * x (t i) k * A (t i) j k)
      atTop (𝓝 (∑ j, ∑ k, star (c j) * c k * M j k)) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      ((hy j).mul (hx k)).mul (ha j k)
  refine ⟨q,hq,((h c).select ht).stable ?_⟩
  simpa only [sub_self] using left.sub right

#print axioms MassLift.moving_form

end MassLift
end

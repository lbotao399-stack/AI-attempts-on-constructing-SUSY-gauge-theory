import ChargeLimit.IntrinsicDecode

/-! Continuity for each fixed qualified index. Convergence of the
six raw complex readings suffices, without exact identities or
a charge realization at any finite stage. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {f : Test} {n : ℕ} {α : Fin 2}
variable {a : Six} {ι : Type*} {l : Filter ι} {r : ι → Six}

structure Approximates (l : Filter ι) (r : ι → Six) (a : Six) : Prop where
  divS : Tendsto (fun k => (r k).divS) l (𝓝 a.divS)
  divT : Tendsto (fun k => (r k).divT) l (𝓝 a.divT)
  weight : Tendsto (fun k => (r k).weight) l (𝓝 a.weight)
  energy : Tendsto (fun k => (r k).energy) l (𝓝 a.energy)
  actS : Tendsto (fun k => (r k).actS) l (𝓝 a.actS)
  actT : Tendsto (fun k => (r k).actT) l (𝓝 a.actT)

lemma Approximates.det (h : Approximates l r a) :
    Tendsto (fun k => (r k).det) l (𝓝 a.det) :=
  (h.divT.mul h.actS).sub (h.divS.mul h.actT)

lemma Approximates.w (h : Approximates l r a) (ha : a.good) :
    Tendsto (fun k => (r k).w) l (𝓝 a.w) :=
  Real.continuous_sqrt.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp (h.energy.div h.weight ha.2))

lemma Approximates.z (h : Approximates l r a) (ha : a.good) (hd : a.det ≠ 0) :
    Tendsto (fun k => (r k).z) l (𝓝 a.z) :=
  ((h.divT.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (h.w ha))).mul
    h.weight).div h.det hd

lemma Approximates.y (h : Approximates l r a) (ha : a.good) (hd : a.det ≠ 0) :
    Tendsto (fun k => (r k).y) l (𝓝 a.y) :=
  ((h.divS.neg.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (h.w ha))).mul
    h.weight).div h.det hd

theorem Approximates.eventually {z y w : ℂ} (h : Approximates l r a) (ha : a.good)
    (hs : System a z y w) : ∀ᶠ k in l, (r k).good ∧ (r k).det ≠ 0 ∧ 0 < (r k).w := by
  filter_upwards [h.divT.eventually_ne ha.1,h.weight.eventually_ne ha.2,
    h.det.eventually_ne (hs.invertible ha),(h.w ha).eventually (lt_mem_nhds (hs.pos ha))]
    with k ht hp hd hw
  exact ⟨⟨ht,hp⟩,hd,hw⟩

end ChargeLimit.Intrinsic

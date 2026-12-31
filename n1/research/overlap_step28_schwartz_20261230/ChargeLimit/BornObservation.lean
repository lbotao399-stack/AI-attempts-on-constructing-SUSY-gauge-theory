import ChargeLimit.BornMeans

/-! Consequences of a charged law involving only coefficients and
numbers. No sectors are chosen in subsequent comparisons. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → QuantumTheory}
open LatticeWard

structure Observed (D : Data) (M : Moment.Functional) (z y w : ℂ) : Prop where
  second : AtOrder D M 2
  third : AtOrder D M 3
  conserved : TwoPoint D z y
  nonzero : z = 0 → y = 0 → False
  positive : ∃ (α : Fin 2) (n : ℕ) (f : Test) (hf : f ∈ supported n),
    M (normWord α (supported.compact hf)) ≠ 0
  energy : ∀ (α : Fin 2) {f : Test} (hf : HasCompactSupport (⇑f)),
    M (derivativeWord α hf) = (‖w‖:ℂ)^2 * M (normWord α hf)
  action : ∀ (α : Fin 2) {n : ℕ} {f : Test} (hf : f ∈ supported n),
    M (actionWord z y α n (supported.compact hf)) = w * M (normWord α (supported.compact hf))

open GNS

theorem observe (h : ChargedLaw L z y w Interacting) :
    ∃ M, Observed L.table M z y w := by
  obtain ⟨S,_,P,U,hl,hb,hc⟩ := h
  haveI := hl.probability
  let W := fun s => (hc s).1.1
  have hm : Averages P U L.table 2 := by
    intro l q hq
    obtain ⟨hi,ht⟩ := hl.limits l q hq
    exact ⟨hi,tendsto_nhds_unique (hl.converges.limit l q hq) ht⟩
  have hs : ∀ᵐ s ∂P, WightmanData (sector (U s)) :=
    Eventually.of_forall fun s => numbers_of_sector (W s) (fun _ _ _ _ => rfl)
  have hh := (hl.bounded_mean hs hb).2
  obtain ⟨M,hM⟩ := (raw_three W hh).represents
  refine ⟨M,Born.at_order W hh hM (by decide),Born.at_order W hh hM (by decide),?_,?_,
    mean_response hM hc,fun α _ hf => mean_energy hM hc α hf,
    fun α _ _ hf => mean_action hM hc α hf⟩
  · apply (averaged_iff hm (Eventually.of_forall W) z y).mpr
    filter_upwards with s
    obtain ⟨a,hz,hy,_⟩ := (hc s).1.2
    rw [← hz,← hy]
    exact a.conserved
  obtain ⟨s,_⟩ := (Eventually.of_forall (f:=ae P) W).exists
  obtain ⟨a,hz,hy,_⟩ := (hc s).1.2
  exact fun hz' hy' => active_coefficients (W s) (connected_of_interacting _ (hc s).2)
    a (hz.trans hz') (hy.trans hy')

lemma law_nonzero (h : ChargedLaw L z y w Interacting) : w ≠ 0 := by
  obtain ⟨S,_,P,U,hs,_,hc⟩ := h
  haveI := hs.probability
  obtain ⟨s,hu⟩ := (Eventually.of_forall (f:=ae P) hc).exists
  obtain ⟨a,_,_,rfl⟩ := hu.1.2
  exact a.w_ne

end ChargeLimit.Born

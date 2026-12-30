import SectorGap.Response
import SectorGap.ZeroLift
import LatticeDag.XiTransfer

/-!
# Recover the ring square on the entire original selection

On A the measured field has a fixed lattice name. Hence its ordered
two-letter word already has an iterated limit before the torus transfer
chooses further subsequences. This removes both refinements on A and
identifies the value for every ring witness and every agreeing mass.
The refinement for P is untouched.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap LatticeGap.Xi LatticeDag.Xi

namespace SectorGap

variable {P : Programme} {X : Auxiliary P} {b : ℂ} {V : Label} {δ t : ℝ}
  {tr : Trajectory} {R : Renormalization tr} {s : Selection P.R}

theorem ordered_limit (s : Selection P.R) (a : Agrees P.R R) (V : Label)
    {f g : Test} (o : TimeOrdered ![f,g]) :
    IterLim (fun i N => corrA R (s.p i) (s.c N) [(V,f),(V,g)]) (s.S 2 ![V,V] ![f,g]) := by
  obtain ⟨B,h⟩ := (a.sub s.hp s.hc).limit s.limit
  obtain ⟨h₁,h₂⟩ := h 2 ![V,V] ![f,g] o
  have k : IterLim
      (fun i N => corrA R (s.p i) (s.c N)
        (List.ofFn fun j : Fin 2 => ((![V,V] j),(![f,g] j))))
      (s.S 2 ![V,V] ![f,g]) := by
    simp only [corrA_ofFn]
    exact ⟨fun i => B i 2 ![V,V] ![f,g],h₁,h₂⟩
  simpa only [List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ] using k

theorem Agrees.refl (R : Renormalization tr) : Agrees R R := by
  intro k V f _
  exact Eventually.of_forall fun i => by simp

theorem Response.value (h : Response X s V δ t) {f g : Test} (o : TimeOrdered ![f,g]) :
    s.S 2 ![V,V] ![f,g] = (t:ℂ) * (∫ x, f x) * ∫ x, g x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q,e,hq,he,_,hA,_⟩ := h
  exact ((ordered_limit s (Agrees.refl _) V o).sub hq he).unique (hA f g o)

theorem Response.full (h : Response X s V δ t) (a : Agrees P.R R)
    {f g : Test} (o : TimeOrdered ![f,g]) :
    IterLim (fun i N => corrA R (s.p i) (s.c N) [(V,f),(V,g)])
      ((t:ℂ) * (∫ x, f x) * ∫ x, g x) := by
  rw [← h.value o]
  exact ordered_limit s a V o

/-- Uniformity of the answer concerns the value after the two limits.
The eventual cutoff in the last conjunct may depend on the mass and
on the period. -/
def Calibrated (P : Programme) (s : Selection P.R) (b : ℂ) (V : Label) (δ t : ℝ) : Prop :=
  (∀ S ξ, RingAt (P.limit s).T S ξ → b^2 * ξ = (t:ℂ)) ∧
  (∀ f g : Test, TimeOrdered ![f,g] →
    s.S 2 ![V,V] ![f,g] = (t:ℂ) * (∫ x, f x) * ∫ x, g x ∧
      ∀ {u : Trajectory} (Y : Renormalization u), Agrees P.R Y →
        IterLim (fun i N => corrA Y (s.p i) (s.c N) [(V,f),(V,g)])
          ((t:ℂ) * (∫ x, f x) * ∫ x, g x)) ∧
  ∃ f g : Test, TimeOrdered ![f,g] ∧ (∫ x, f x) = 1 ∧ (∫ x, g x) = 1 ∧
    s.S 2 ![V,V] ![f,g] = (t:ℂ) ∧
    ∀ {u : Trajectory} (Y : Renormalization u), Agrees P.R Y →
      ∀ d < δ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
        d < (corrA Y (s.p i) (s.c N) [(V,f),(V,g)]).re

theorem calibrate_full (k : FixedPlus X b V δ) (en : EnergyZero (P.limit s).T)
    (h : Response X s V δ t) : Calibrated P s b V δ t := by
  obtain ⟨f,g,o,hf,hg⟩ := LatticeDag.Xi.exists_ordered
  have read {r} (a : Response X s V δ r) :
      s.S 2 ![V,V] ![f,g] = (r:ℂ) := by simpa [hf,hg] using a.value o
  refine ⟨?_,fun f g ord => ⟨h.value ord,fun _ a => h.full a ord⟩,
    f,g,o,hf,hg,read h,?_⟩
  · intro S ξ a
    obtain ⟨re,z⟩ := k.response s en a
    exact re.symm.trans ((read z).symm.trans (read h))
  intro u Y a d hd
  have lim := h.full a o
  rw [hf,hg,mul_one,mul_one] at lim
  obtain ⟨B,inner,outer⟩ := lim
  have z : Tendsto (fun i => (B i).re) atTop (𝓝 t) :=
    (Complex.continuous_re.tendsto (t:ℂ)).comp outer
  filter_upwards [inner,z.eventually (lt_mem_nhds (hd.trans_le h.2.1))] with i hi hB
  exact ((Complex.continuous_re.tendsto _).comp hi).eventually (lt_mem_nhds hB)

end SectorGap

#print axioms SectorGap.ordered_limit
#print axioms SectorGap.Response.value
#print axioms SectorGap.Response.full
#print axioms SectorGap.calibrate_full

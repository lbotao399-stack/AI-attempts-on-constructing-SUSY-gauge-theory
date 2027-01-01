import OriginalFields.TwoLimits

/-! The same selection reads the exactly centered massless correlators. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

def ReadsPlain (D : Notes tr) (S : Schwinger) : Prop :=
  ∃ (p c : ℕ → ℕ) (B : ℕ → Schwinger), StrictMono p ∧ StrictMono c ∧
    ∀ w, FieldNodes.Ordered w →
      (∀ᶠ i in atTop, Tendsto (fun N => Xi.corrA D.R (p i) (c N) w)
        atTop (𝓝 (FieldNodes.val (B i) w))) ∧
      Tendsto (fun i => FieldNodes.val (B i) w) atTop (𝓝 (FieldNodes.val S w))

theorem ordinary_agreement (a : Leaves R z₀ D) (h : FieldNodes.Ordered w) :
    ∀ᶠ i in atTop, Tendsto (fun N => Xi.corrA D.R i N w - Xi.corrA R i N w) atTop (𝓝 0) := by
  have e := MassLift.all_labels a.conventions.span (StripBound.recenter_both a)
    (StripBound.disjoint_tests h) (StripBound.letters w)
  filter_upwards [e] with i x
  refine x.congr fun N => ?_
  have r (σ : Trajectory) (T : Renormalization σ) :
      T.corr i N (StripBound.letters w) (StripBound.testsOf w) = Xi.corrA T i N w := by
    rw [← LatticeDag.Xi.corrA_ofFn]
    exact congrArg (Xi.corrA T i N) (StripBound.recover w)
  rw [MassLift.gap,r,r]

theorem ordinary_reads (a : Leaves R z₀ D) (q : LatticeGap.Selection R) :
    ReadsPlain D q.S := by
  obtain ⟨B,b⟩ := selected_time q
  refine ⟨q.p,q.c,B,q.hp,q.hc,?_⟩
  intro w h
  obtain ⟨f,g⟩ := b w h
  refine ⟨?_,g⟩
  filter_upwards [f,q.hp.tendsto_atTop.eventually (ordinary_agreement a h)] with i e t
  have r := (t.comp q.hc.tendsto_atTop).add e
  rw [zero_add] at r
  exact r.congr fun N => sub_add_cancel _ _

theorem ReadsPlain.gram (r : ReadsPlain D S) (h : FiniteTail D) (a : ∀ j, FieldNodes.Positive (W j)) :
    Gram (schwingerMatrix D S 0 W) := by
  obtain ⟨p,c,B,hp,hc,u⟩ := r
  exact cone_at_limit (B := B) hp hc (fun x y => u _ (time_doubled D (a x) (a y)))
    (tail_cone h fun j => time_upper (a j))

#print axioms OriginalFields.ReadsPlain
#print axioms OriginalFields.ordinary_agreement
#print axioms OriginalFields.ordinary_reads
#print axioms OriginalFields.ReadsPlain.gram

end OriginalFields
end

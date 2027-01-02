import Su2Iteration.Levels
import Su2Block.Borel

/-! One product of free Haar coordinates over each final field. The inverse to this change of variables recovers the ordered path and all discarded links. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator)

def nested : (j : ℕ) → (Config (period r j) → ℂ) → r.gaugeConfig → ℂ
  | 0, f => f
  | j+1, f => nested j (integrateFiber (n:=period r j) f)

structure History (j : ℕ) where
  X : Type
  [space : MeasurableSpace X]
  law : Measure X
  [prob : IsProbabilityMeasure law]
  assemble : X × r.gaugeConfig ≃ᵐ Config (period r j)
  haar : MeasurePreserving assemble (law.prod (linkMeasure r.geometry.n)) (linkMeasure (period r j))
  target : ∀ w V, coarsen r j (assemble (w,V)) = V
  slice : ∀ {F : Config (period r j) → ℂ}, Bounded (period r j) F →
    ∀ V, nested r j F V = ∫ w, F (assemble (w,V)) ∂law

attribute [instance] History.space History.prob

def noHistory : History r 0 where
  X := Unit
  law := Measure.dirac ()
  assemble := MeasurableEquiv.punitProd
  haar := by
    letI := links_probability r.geometry.n
    refine ⟨measurable_snd,?_⟩
    change ((Measure.dirac ()).prod (linkMeasure r.geometry.n)).map Prod.snd = linkMeasure r.geometry.n
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  target _ _ := rfl
  slice := by
    intro F _ V
    rw [integral_dirac]
    rfl

variable {r} {j : ℕ}

def History.extend (h : History r j) : History r (j+1) where
  X := Fiber (period r j) × h.X
  law := (fiberHaar (period r j)).prod h.law
  assemble := MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl _).prodCongr h.assemble).trans (coordinates (period r j)).symm)
  haar := by
    letI := links_probability r.geometry.n
    exact (rebuild_haar _).comp (((MeasurePreserving.id _).prod h.haar).comp
      (measurePreserving_prodAssoc (fiberHaar (period r j)) h.law (linkMeasure r.geometry.n)))
  target := by
    intro w V
    change coarsen r j (path (rebuild (h.assemble (w.2,V)) w.1)) = V
    rw [rebuild_path,h.target]
  slice := by
    intro F hf V
    let A : Fiber (period r j) × h.X → Config (period r (j+1)) :=
      fun w => rebuild (h.assemble (w.2,V)) w.1
    have hm : Measurable A :=
      (coordinates (period r j)).symm.measurable.comp
        (measurable_fst.prodMk (h.assemble.measurable.comp (measurable_snd.prodMk measurable_const)))
    change nested r j (integrateFiber (n:=period r j) F) V =
      ∫ w, F (A w) ∂(fiberHaar (period r j)).prod h.law
    rw [h.slice (Bounded.fiber (n:=period r j) hf) V,integral_prod_symm _ (hf.compose hm)]
    rfl

def history (r : FixedRegulator) : (j : ℕ) → History r j
  | 0 => noHistory r
  | j+1 => (history r j).extend

end XuGap.Su2Construction.Block
end

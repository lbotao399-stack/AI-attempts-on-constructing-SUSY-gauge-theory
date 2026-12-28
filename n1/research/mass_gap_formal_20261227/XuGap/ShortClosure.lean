import XuGap.ShortLocal
import XuGap.WilsonClosure

/-!
# The local time columns form a closed subspace in the weighted norm

First take the adjoint of each entire energy block. The convergence
of both columns then follows from a single polynomial majorant.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
    {D B A : ℝ → H →L[ℂ] H} {m k n : ℕ} {C K L : ℝ}
    {f : TimeTest} {p : Bool} {r : ℝ}
    {h : SliceGrowth D m C} {g : SliceGrowth B k K} {a : SliceGrowth A n L}
variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {Z : ContinuumSector J Λ ι}

def ShortSupport (Z : ContinuumSector J Λ ι) (e : GapScale) (r : ℝ) (p : Bool)
    (D : ℝ → H →L[ℂ] H) : Prop :=
  CoherentSlice J e D ∧ ∃ m K, ∃ w : SliceGrowth D m K,
    SliceLocalized J e Z.ground w Z.fields r p (timeBump columnBump)

theorem ShortSupport.localize (d : ShortSupport Z e r p D) (a : SliceGrowth D m C) :
    SliceLocalized J e Z.ground a Z.fields r p (timeBump columnBump) := by
  obtain ⟨_,_,_,w,l⟩ := d
  intro y v
  rw [J.column_scale e Z.ground w a _ y 1 (one_smul _ _).symm,
      J.column_scale e Z.ground w.star a.star _ y 1 (one_smul _ _).symm,
      one_smul,one_smul]
  exact l y v

theorem ShortSupport.add (d : ShortSupport Z e r p D) (b : ShortSupport Z e r p B) :
    ShortSupport Z e r p (D+B) := by
  obtain ⟨hd,_,_,w,l⟩ := d
  obtain ⟨hb,_,_,t,i⟩ := b
  refine ⟨?_,_,_,w.add t,l.plus i rfl⟩
  intro c a hc ha
  simp only [Pi.add_apply,compressed,mul_add,add_mul]
  rw [show _ * D a * _ = _ from hd hc ha,show _ * B a * _ = _ from hb hc ha]

theorem ShortSupport.smul (d : ShortSupport Z e r p D) (z : ℂ) :
    ShortSupport Z e r p (z • D) := by
  obtain ⟨hd,_,_,w,l⟩ := d
  refine ⟨?_,_,_,w.scale z,l.scaled z rfl⟩
  intro c a hc ha
  simp only [Pi.smul_apply,compressed,mul_smul_comm,smul_mul_assoc]
  rw [show _ * D a * _ = _ from hd hc ha]

theorem ShortSupport.limit {Y : ℕ → ℝ → H →L[ℂ] H}
    (hY : ∀ i, ShortSupport Z e r p (Y i)) (b : ∀ i, SliceGrowth (Y i) m C)
    (w : SliceGrowth D k K)
    (hy : ∀ c : ℝ, 0 < c → Tendsto (fun i => Y i c) atTop (𝓝 (D c))) :
    ShortSupport Z e r p D := by
  refine ⟨?_,_,_,w,?_⟩
  · intro c d hc hd
    have h₀ := (tendsto_const_nhds (x := J.cut (c*e))).mul (hy d (hc.trans_le hd))
    refine tendsto_nhds_unique (h₀.mul tendsto_const_nhds) ((hy c hc).congr' ?_)
    exact Eventually.of_forall fun i => ((hY i).1 hc hd).symm
  intro y v
  have a (j : ℕ) := hy (1+(j:ℝ)) (by positivity)
  have a' (j : ℕ) := (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (a j)
  have ht := J.timeColumn_limit e Z.ground w b a (timeBump columnBump) y
  have hb := J.timeColumn_limit e Z.ground w.star (fun i => (b i).star) a'
    (timeBump columnBump) y
  exact LocalVector.limit (fun i => (hY i).localize (b i) y v)
    (((ContinuousLinearMap.apply ℂ H v).continuous.tendsto _).comp ht)
    (((ContinuousLinearMap.apply ℂ H v).continuous.tendsto _).comp hb)

#print axioms XuGap.ShortSupport.localize
#print axioms XuGap.ShortSupport.add
#print axioms XuGap.ShortSupport.smul
#print axioms XuGap.ShortSupport.limit

end XuGap

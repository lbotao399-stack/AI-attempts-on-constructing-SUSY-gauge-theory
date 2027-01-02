import GeneratedRatios.Rows

/-! Measurability of all six physical rows in (10.9), the signed selected affine subtraction and the positive mean square. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {Z F B C K : Type} [MeasurableSpace Z] {D : Z → Rows F B C K}
variable [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]

theorem Inputs.raw (p : Inputs D) (i : RawRow F B C K) : Measurable fun z => rawValue (D z) i := by
  rcases i with f | b | q | q | k | q
  · exact ((p.fineBase f).sub (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun c _ => (p.pull (.inl (f,a,c))).mul (p.fine (f,a,c)))).add
      ((Finset.measurable_sum _ fun a _ =>
        Finset.measurable_sum _ fun c _ => (p.pull (.inl (f,a,c))).pow_const 2).div_const _)
  · exact (((p.κ.mul ((p.n b).pow_const 2)).div_const _).sub
      (Finset.measurable_sum _ fun c _ => (p.pull (.inr (b,c))).mul (p.noise (b,c)))).add
      ((Finset.measurable_sum _ fun c _ => (p.pull (.inr (b,c))).pow_const 2).div_const _)
  · exact ((Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
      (p.carry (q,a,c)).mul (p.coarse (q,a,c))).sub ((Finset.measurable_sum _ fun a _ =>
        Finset.measurable_sum _ fun c _ => (p.carry (q,a,c)).pow_const 2).div_const _)).sub
        (p.coarseBase q)
  · simp only [rawValue,mismatchEnergy,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun a _ => Finset.measurable_sum Finset.univ fun c _ =>
      (p.carry (q,a,c)).mul ((Finset.measurable_sum Finset.univ fun i _ =>
        (p.M i (q,a,c)).mul (p.all i)).sub (p.coarse (q,a,c)))
  · exact ((p.compl k).pow_const 2).div_const _
  exact (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    (p.carry (q,a,c)).mul (Finset.measurable_sum _ fun i _ =>
      (p.defect (q,a,c) i).mul (p.carry i))).div_const _

theorem energy {H A : Type} (v : Z → H → Rows F B C K) (w : H → ℝ)
    (sel : H → A → Bool) (cur mean : Z → H → A → ℝ)
    (p : ∀ h, Inputs (fun z => v z h))
    (u : ∀ h i, Measurable fun z => cur z h i) (m : ∀ h i, Measurable fun z => mean z h i)
    (i : EnergyRow H F B C K A) :
    Measurable fun z => energyValue (v z) w sel (cur z) (mean z) i := by
  rcases i with ⟨h,l|i|i⟩
  · exact measurable_const.mul ((p h).raw l)
  · simp only [energyValue]
    split
    · exact ((u h i).pow_const 2).neg.div_const _
    exact measurable_const
  simp only [energyValue]
  split
  · exact ((m h i).pow_const 2).div_const _
  exact measurable_const

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Inputs.raw
#print axioms XuGap.GeneratedRatios.energy

import FrameRotations.Paths
import LatticeDag.Split.Ring.FreeModel

/-! Polynomial dependence of the actual inverse spin substitutions, without a degree cutoff on the ambient polynomial algebra. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

def spinMap (g : G) : Spin →ₐ[ℂ] Spin :=
  MvPolynomial.aeval (Sum.elim (fun α => ∑ β, ((g.1⁻¹).1 α β) • μ β)
    fun α => ∑ β, ((g.2⁻¹).1 α β) • μb β)

theorem spin_pol (p : Spin) : RotPol fun g => spinMap g p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [spinMap,MvPolynomial.aeval_C]
    exact .const _
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a =>
    simp only [map_mul]
    refine a.mul ?_
    simp only [spinMap,MvPolynomial.aeval_X]
    cases i with
    | inl α =>
      simp only [Sum.elim_inl]
      refine RotPol.sum _ fun β => RotPol.scale ?_ (.const _)
      have h : Pol fun g : G => g.1.1 α β :=
        ⟨.X (true,α,β),fun g => by simp [entries]⟩
      exact h.inv
    | inr α =>
      simp only [Sum.elim_inr]
      refine RotPol.sum _ fun β => RotPol.scale ?_ (.const _)
      have h : Pol fun g : G => g.2.1 α β :=
        ⟨.X (false,α,β),fun g => by simp [entries]⟩
      exact h.inv

def colourMap (g : G) : Module.End ℂ Lett :=
  cw ((spinMap g).toLinearMap.prodMap (spinMap g).toLinearMap)

theorem colour_pol (v : Lett) : RotPol fun g => colourMap g v := by
  have e (g : G) : colourMap g v =
      ∑ c : Fin 3, LinearMap.single ℂ (fun _ : Fin 3 => Spin × Spin) c
        (spinMap g (v c).1,spinMap g (v c).2) := by
    ext c <;> simp [LinearMap.single_apply,Finset.sum_apply,Pi.single_apply,colourMap,cw]
  simp only [e]
  refine RotPol.sum _ fun c => RotPol.linear ?_ _
  have t (g : G) : (spinMap g (v c).1,spinMap g (v c).2) =
      LinearMap.inl ℂ Spin Spin (spinMap g (v c).1) +
        LinearMap.inr ℂ Spin Spin (spinMap g (v c).2) := by simp
  simp only [t]
  exact ((spin_pol _).linear _).add ((spin_pol _).linear _)

end FrameRotations

#print axioms FrameRotations.spin_pol
#print axioms FrameRotations.colour_pol

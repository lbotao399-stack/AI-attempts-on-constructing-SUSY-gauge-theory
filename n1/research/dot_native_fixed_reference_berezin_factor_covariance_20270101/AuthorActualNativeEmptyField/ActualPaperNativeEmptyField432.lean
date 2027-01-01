import YM.CF.Laic.Inch
set_option autoImplicit false
namespace Paper
open YM YM.Lattice YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.SU YM.CF.Fock YM.CF.Rush
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 500000
theorem actualPaperNativeEmptyPay432(n:Side)(k:ℕ)(f g:ℝ)(h:0≤f):
    CardK n k 0 f g:=by
  refine ⟨fun i t a b=>?_,?_,fun i=>?_⟩
  · ext z
    simp
  · intro i j k z w
    simp [Nacre.halo]
    change 0=twist (matter w) 0
    rw [map_zero]
  simp [balance]
  exact h
theorem actualPaperNativeEmptyField432(n:Side)(k:ℕ):
    colorX (0:Toy k n)=0:=by
  have he:CardK n k 0 0 0:=actualPaperNativeEmptyPay432 n k 0 0 le_rfl
  let V:=colorX (0:Toy k n)
  have ht:V=V+V:=by
    have hx:=(carK (0:Toy k n) 0 he.1 he.1 he.2.1 he.2.1).2.2.1
    simpa only [add_zero] using hx
  exact add_left_cancel (show V+V=V+0 from (add_zero V).symm ▸ ht.symm)
end
end Paper
#print axioms Paper.actualPaperNativeEmptyPay432
#print axioms Paper.actualPaperNativeEmptyField432

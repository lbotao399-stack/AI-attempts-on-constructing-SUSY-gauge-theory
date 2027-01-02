import ActualSameTagTail
/-! Actual Haro.hue on both identical tags, with the full postprojection
kernel. Candidate source, native replay pending. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
attribute [local instance] opCStarAlgebra
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic
open YM.CF.Haro YM.CF.Tap.Charged
variable {c f:Side}(j:ℕ)(e:Even j)(h:2≤j)
variable {ι:Type*}(S:ι→Male)(K:WG ι)(p:∀ i n,K i n 1=0)(i:ι)
variable (G:Ratio c f)(ho:Odd G.count.val){t:ℝ}
variable (Y:cro G t)(W:Meter TailB G t)(V:Meter Grave G t)
variable (F:Op (Single f))(tag:Bool)
lemma sameHue(v:∀ b,Along j G.count ho (Thread j) b (S i) G 1)
    (s:Y.val=1)(z:fulfills G ho t (j:=j) S K i W V Y):
    let P:=skewE j (S i) (!tag) f 1
    let X:=fan G ho (Thread j) j (!tag) (S i) []
    let Z:=cwing tag X
    let C:=cwing tag P
    finiteSame G Y W F tag univ=Zᵀ*(Cᵀ*F*C)*Z:=by
  intro P X Z C
  have hh(b):cops G Y W univ b=skewE j (S i) (!b) f 1*
      fan G ho (Thread j) j (!b) (S i) []:=by
    rw [←hue j e h S K p i G ho Y W V v s z b]
    ext x y
    simp only [cops,openQ,arch,Matrix.of_apply,Matrix.sum_apply]
  rw [same_sum]
  cases tag
  · simp only [saltSame,if_false,hh,P,X,Z,C,cwing,Matrix.transpose_mul]
    simp_rw [Matrix.mul_assoc]
  · simp only [saltSame,if_true,hh,P,X,Z,C,cwing]
    rw [show ∀ A:Matrix (Single f) (Single c) ℂ,Aᴴ=(A.map star)ᵀ from fun A=>by ext; rfl]
    simp_rw [Matrix.map_mul,Matrix.transpose_mul,Matrix.mul_assoc]
end YM.CF.Haro.Charged

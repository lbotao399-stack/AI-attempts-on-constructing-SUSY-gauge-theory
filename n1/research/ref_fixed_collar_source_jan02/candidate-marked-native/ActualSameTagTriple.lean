import YM.CF.Haro.Keeps
import ActualSameTagOathAssembly
import ActualSameTagCoilH

/-! Exact same-type triple product price. The actual native input Risk
comes from coilH_same; this receiver works without any neutral source
assumption and preserves the original coarse path gauge. Uncompiled. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.SameTag
open Function Filter Metric Finset Matrix SU Fock Scroll Haro Cube Lat Lattice RG Jet Tulip Skye Prism
open YM.CF.Oath.SameTag
open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff BigOperators
attribute [local instance] opCStarAlgebra
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {n:ℕ}{z:E}{u v w c:ℝ}

def ccL : Op Slot→L[ℝ] Op Slot :=
  (show Op Slot→ₗ[ℝ] Op Slot from
    ⟨⟨cc,cc_add⟩,cc_rsmul⟩).toContinuousLinearMap

lemma ccL_norm : ‖ccL‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖cc A‖≤1*‖A‖
  rw [norm_cc,one_mul]

def transL : Op Slot→L[ℝ] Op Slot :=
  ccL.comp (starL' ℝ).toContinuousLinearMap

lemma transL_apply (A:Op Slot):transL A=Aᵀ := by
  change cc (star A)=Aᵀ
  rw [cc,star_star]

lemma starL_norm : ‖(starL' ℝ (A:=Op Slot)).toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  exact le_of_eq (norm_star A)

lemma transL_norm : ‖transL‖≤1 := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul ccL_norm starL_norm (norm_nonneg _) zero_le_one)

lemma risk_linear (L:Op Slot→L[ℝ] Op Slot)(hL:‖L‖≤1)
    (F:E→Op Slot)(A:Op Slot)(h:Risk n F A z u v):
    Risk n (L ∘ F) (L A) z u v := by
  refine ⟨(L.le_opNorm A).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hL (norm_nonneg A)).trans (by simpa using h.1)
  · have he:(fun x=>L (F x)-L A)=L∘(fun x=>F x-A) := by
      funext x; simp
    rw [he]
    exact (h.2.linear L hL).mono (by ring_nf; exact le_rfl)

def leftArm (b:Bool)(A:Op Slot):Op Slot := if b then star A else Aᵀ
def rightArm (b:Bool)(A:Op Slot):Op Slot := if b then cc A else A

lemma risk_left (b:Bool)(F:E→Op Slot)(A:Op Slot)(h:Risk n F A z u v):
    Risk n (leftArm b ∘ F) (leftArm b A) z u v := by
  cases b
  · simpa [leftArm,transL_apply] using risk_linear transL transL_norm F A h
  · exact risk_linear (starL' ℝ).toContinuousLinearMap starL_norm F A h

lemma risk_right (b:Bool)(F:E→Op Slot)(A:Op Slot)(h:Risk n F A z u v):
    Risk n (rightArm b ∘ F) (rightArm b A) z u v := by
  cases b
  · exact h
  · exact risk_linear ccL ccL_norm F A h

def triple (b:Bool)(A K B:Op Slot):Op Slot := leftArm b A*K*rightArm b B

lemma tripleRisk (b:Bool)(F K G:E→Op Slot)(A C B:Op Slot)
    (hF:Risk n F A z u v)(hK:Risk n K C z u c)(hG:Risk n G B z u w)
    (hu:u≤1):
    Risk n (fun x=>triple b (F x) (K x) (G x)) (triple b A C B)
      z u (3*wheel_l n*(3*wheel_l n*v*c)*w) := by
  exact roam_p _ _ _ _ (roam_p _ _ _ _ (risk_left b F A hF) hK hu)
    (risk_right b G B hG) hu

/-- Right path factor is conjugated for a true pair, and unchanged for
a false pair. The original path Allows estimate is preserved exactly. -/
lemma path_right (b:Bool)(M:E→Op Slot)
    (h:Allows n (fun x=>M x-1) z u):
    Allows n (fun x=>rightArm b (M x)-1) z u := by
  cases b
  · exact h
  · have he:(fun x=>rightArm true (M x)-1)=ccL ∘(fun x=>M x-1) := by
      funext x; simp [rightArm,ccL,cc_sub,cc_one]
    rw [he]
    exact (h.linear ccL ccL_norm).mono (by ring_nf; exact le_rfl)

lemma path_triple_difference (b:Bool)(F K G M:E→Op Slot)(A C B:Op Slot)
    (hF:Risk n F A z u v)(hK:Risk n K C z u c)(hG:Risk n G B z u w)
    (hM:Allows n (fun x=>M x-1) z u)(hu:u≤1):
    Allows n (fun x=>triple b (F x) (K x) (G x)-
        triple b A C B*rightArm b (M x))
      z ((1+wheel_l n)*(3*wheel_l n*(3*wheel_l n*v*c)*w)*u) := by
  let R:=3*wheel_l n*(3*wheel_l n*v*c)*w
  let T:=triple b A C B
  have hR:=tripleRisk b F K G A C B hF hK hG hu
  have ht:=leaf_h (fun _ : E=>T) (fun x=>rightArm b (M x)-1)
    (allows_const _ hR.1) (path_right b M hM)
  have he:(fun x=>triple b (F x) (K x) (G x)-T*rightArm b (M x))=
      (fun x=>triple b (F x) (K x) (G x)-T) -
      (fun x=>T*(rightArm b (M x)-1)) := by
    funext x
    simp only [Pi.sub_apply,mul_sub,mul_one]
    abel
  rw [he,sub_eq_add_neg]
  exact (hR.2.add (norY _ ht)).mono (le_of_eq (by unfold R; ring))


lemma taxi_path {c:Side}(u0:Ket SU.Aux)(hu0:‖u0‖=1)(b:Bool)
    (V:Pane c)(i j:Rock c)(T:Op Slot):
    taxiSame u0 b V i j T =
      T*rightArm b (mater (travel V (node i.1) (shiftH (node i.1) (node j.1)))) := by
  let U:=SU.matter (travel V (node i.1) (shiftH (node i.1) (node j.1)))
  let J:=Jc u0
  obtain ⟨hJ1,hJ2⟩:=Unitary.mem_iff.mp (SU.Pair.full_laws u0 hu0).2.2
  cases b
  · change star J*((J*T)*U.val)=T*U.val
    rw [←mul_assoc,←mul_assoc,hJ1,one_mul]
  · change ((T*star J)*U.val)*J=T*cc U.val
    have hmove:J*(cc U.val)=U.val*J :=
      left_pair_cancel J U.val (transposeUnitary U)
        (Jc_invariant u0 (travel V (node i.1) (shiftH (node i.1) (node j.1))))
    rw [mul_assoc T, mul_assoc (star J),←hmove,←mul_assoc,hJ1,one_mul]


-- Explicit physical gauge undo. The branch charge determines which
-- endpoint unitary is conjugated, unlike the mixed path's right adjoint.
lemma undo_true_gauge (D H:UNI Slot)(P Q:E→Op Slot)
    (p:Allows n (fun x=>P x-Q x) z u):
    Allows n (fun x=>star D.val*(P x-Q x)*cc H.val) z u := by
  exact ship_x D.val (cc H.val) D.property (ccU H).property _ p

lemma undo_false_gauge (D H:UNI Slot)(P Q:E→Op Slot)
    (p:Allows n (fun x=>P x-Q x) z u):
    Allows n (fun x=>star (cc D.val)*(P x-Q x)*H.val) z u := by
  exact ship_x (cc D.val) H.val (ccU D).property H.property _ p

end YM.CF.Haro.SameTag

import YM.CF.Haro.Keeps
import ActualSameTagTriple
import ActualSameTagOathAssembly

/-! Actual same-tag analogue of Haro.photon on one physical short
chart. Source candidate only; native closure not yet compiled. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.SameTag
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
attribute [local instance] opCStarAlgebra
open Tap Hake Urn Yaw Levier Proa Rill Skye Precision Jet Scree
open YM.CF.Oath.SameTag
variable {N P B:Side}{G:Ratio (mid N B) (mid P B)}
variable {t:ℝ}(p:0<t)(W:Meter TailB G t)(F:InkD (mid P B))
variable (X Y:Support (Domain P B))(r s:Prism.Rock (mid P B))(i j:Prism.Rock (mid N B))
variable (b:Bool)(C Q:Toll (Iota G))
variable (ha:Suite (badge _) (pinH G t true) (pinH G t false) X C (W (true,b) X))
variable (hb:Suite (badge _) (pinH G t true) (pinH G t false) Y Q (W (true,b) Y))
variable (hg:∀ V g,F (Lattice.gauge g V)=paintR false false (tradew _ g) (F V))
variable (u0:Ket SU.Aux)(hu0:‖u0‖=1)
variable (T:Rill.Arch G t)(hT:verQ G T)

lemma flatChargeCommute (a:SU.E):
    Commute (if b then turnTrue (Jc u0) (lyricSameMat T W p b r s F 1 X Y i j)
      else turnFalse (Jc u0) (lyricSameMat T W p b r s F 1 X Y i j))
      (mater a) := by
  let g:Seat (mid P B)→SU.E:=fun _=>a
  have h1:Lattice.gauge g (1:Pane (mid P B))=1:=funext fun i=>by simp [Lattice.gauge,g]
  have h2:herb G g T=T:=by
    apply Subtype.ext
    change (Peaks.july G g T.val.1,gauge _ T.val.2)=T.val
    rw [hT]
    unfold Peaks.july
    rw [h1,show gauge (Peaks.scaleG G g) (1:Pane (mid N B))=1 from
      funext fun i=>by simp [Lattice.gauge,Peaks.scaleG,g]]
    rfl
  let A:=SU.matter a
  let K:=lyricSameMat T W p b r s F 1 X Y i j
  obtain ⟨hJ1,hJ2⟩:=Unitary.mem_iff.mp (SU.Pair.full_laws u0 hu0).2.2
  cases b
  · have he:=lyricSameMat_false_cov T W p r s F 1 X Y g (hg 1 g) C Q ha hb i j
    rw [h1,h2] at he
    have ht:K=cc A.val*K*star A.val:=by
      simpa [K,g,Peaks.scaleG,Haro.putX,cc] using he
    simp only [if_false]
    change Commute (turnFalse (Jc u0) K) A.val
    have hq:turnFalse (Jc u0) K=A.val*turnFalse (Jc u0) K*star A.val := by
      conv_lhs=>rw [ht]
      exact false_to_mixed _ _ _ _ (transposeUnitary A) (Jc_invariant u0 a)
    calc
      turnFalse (Jc u0) K*A.val = (A.val*turnFalse (Jc u0) K*star A.val)*A.val :=
        congrArg (·*A.val) hq
      _ = _ := by rw [mul_assoc, A.property.1,mul_one]
  · have he:=lyricSameMat_true_cov T W p r s F 1 X Y g (hg 1 g) C Q ha hb i j
    rw [h1,h2] at he
    have ht:K=A.val*K*A.valᵀ:=by simpa [K,g,Peaks.scaleG,Haro.putX] using he
    simp only [if_true]
    change Commute (turnTrue (Jc u0) K) A.val
    have hq:turnTrue (Jc u0) K=A.val*turnTrue (Jc u0) K*star A.val := by
      conv_lhs=>rw [ht]
      exact true_to_mixed _ _ _ _ hJ1 hJ2 A.property.1 (Jc_invariant u0 a)
    calc
      turnTrue (Jc u0) K*A.val = (A.val*turnTrue (Jc u0) K*star A.val)*A.val :=
        congrArg (·*A.val) hq
      _ = _ := by rw [mul_assoc,A.property.1,mul_one]

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {n:ℕ}{z:E}{u v w c:ℝ}
variable (g:Seat (mid N B)→SU.E)(V:E→Pane (mid N B))
variable (U:E→Pane (mid P B))(Z:E→Rill.Arch G t)

lemma photonSame
    (hA:Risk n (fun x=>fyL G b W (bring p (herb G (g∘(ratio G).parent) (Z x))) X r i)
      (fyL G b W (bring p T) X r i) z u v)
    (hB:Risk n (fun x=>fyL G b W (bring p (herb G (g∘(ratio G).parent) (Z x))) Y s j)
      (fyL G b W (bring p T) Y s j) z u w)
    (hK:Risk n (fun x=>mileT r s b b (F (gauge (g∘(ratio G).parent) (U x))))
      (mileT r s b b (F 1)) z u c)
    (hPath:Allows n (fun x=>mater (travel (gauge g (V x)) (node i.1)
      (shiftH (node i.1) (node j.1)))-1) z u)(hu:u≤1):
    ∀ a d:SU.Slot,Allows n (fun x=>
      (lyricSameMat (Z x) W p b r s F (U x) X Y i j-
       taxiSame u0 b (V x) i j (lyricSameMat T W p b r s F 1 X Y i j)) a d)
      z ((1+wheel_l n)*(3*wheel_l n*(3*wheel_l n*v*c)*w)*u) := by
  let I:=g∘(ratio G).parent
  let K:=lyricSameMat T W p b r s F 1 X Y i j
  let L(x:E):=lyricSameMat (herb G I (Z x)) W p b r s F (gauge I (U x)) X Y i j
  let R(x:E):=taxiSame u0 b (gauge g (V x)) i j K
  let D:=SU.matter (g (node i.1))
  let H:=SU.matter (g (node j.1))
  have hx:Allows n (fun x=>L x-R x) z
      ((1+wheel_l n)*(3*wheel_l n*(3*wheel_l n*v*c)*w)*u) := by
    have h:=path_triple_difference b _ _ _ _ _ _ _ hA hK hB hPath hu
    cases b
    · simpa [L,R,K,triple,leftArm,rightArm,lyricSameMat_false,taxi_path _ hu0] using h
    · simpa [L,R,K,triple,leftArm,rightArm,lyricSameMat_true,taxi_path _ hu0] using h
  have hscale:Peaks.scaleG G I=g:=funext fun i=>by simp [I,Peaks.scaleG,Ratio.embed_parent]
  intro a d
  cases b
  · have h1:=undo_false_gauge D H L R hx
    have h2:(fun x=>star (cc D.val)*(L x-R x)*H.val)=
        fun x=>lyricSameMat (Z x) W p false r s F (U x) X Y i j-
          taxiSame u0 false (V x) i j K := by
      funext x
      have hc:=lyricSameMat_false_cov (Z x) W p r s F (U x) X Y I
        (hg (U x) I) C Q ha hb i j
      rw [hscale] at hc
      have ht:=taxiSame_false_cov u0 hu0 (V x) i j K
        (fun a=>by simpa using flatChargeCommute p W F X Y r s i j false C Q ha hb hg u0 hu0 T hT a) g
      unfold L R
      rw [hc,ht]
      simp [D,H,Haro.putX,cc_mul,cc_star,mul_assoc,←mul_sub,←sub_mul]
    rw [h2] at h1
    exact cape_l _ h1 a d
  · have h1:=undo_true_gauge D H L R hx
    have h2:(fun x=>star D.val*(L x-R x)*cc H.val)=
        fun x=>lyricSameMat (Z x) W p true r s F (U x) X Y i j-
          taxiSame u0 true (V x) i j K := by
      funext x
      have hc:=lyricSameMat_true_cov (Z x) W p r s F (U x) X Y I
        (hg (U x) I) C Q ha hb i j
      rw [hscale] at hc
      have ht:=taxiSame_true_cov u0 (V x) i j K
        (fun a=>by simpa using flatChargeCommute p W F X Y r s i j true C Q ha hb hg u0 hu0 T hT a) g
      unfold L R
      rw [hc,ht]
      simp [D,H,Haro.putX,mul_assoc,←mul_sub,←sub_mul,transposeUnitary]
    rw [h2] at h1
    exact cape_l _ h1 a d
end YM.CF.Haro.SameTag

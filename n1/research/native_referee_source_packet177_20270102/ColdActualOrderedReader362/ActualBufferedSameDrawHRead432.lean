import ActualBufferedSameDrawRead432
/-! Literal original same-draw mark advancement. Actual pushMark from
one uniform forest and original whole tag/link density is the exact
normalized mark on the original coarse denZ. Fine parities arbitrary.
No independent fit or arbitrary hRead. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.Rush YM.CF.Drapes YM.CF.Vault YM.CF.Buffered YM.CF.Buffered.Advance YM.Tree YM.Lattice YM.RG YM.Wilson YM.Push.SectorMeasure MeasureTheory Matrix Function
open Reed (Fine think)
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1800000
set_option autoImplicit false
variable {M H B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{G:Ratio (Scree.mid M B) (Scree.mid H B)}
local notation "Nc"=>Scree.mid M B
local notation "Nf"=>Scree.mid H B
variable {R:GramM (Scree.mid M B)}{A:Loom (Scree.mid M B)}{X:GramM (Scree.mid H B)}{A':Loom (Scree.mid H B)}{T:StepData (More (Scree.mid M B)) (More (Scree.mid H B))}{q:YM.Push.SectorMeasure.Chi}{d:ℝ}
theorem actualBufferedSameDrawHRead432(Q:Op SU.Slot)(hQ:star Q=Q)(hw:Odd G.count.val)(hG:G.count=L)
    (hP:P.roundZ≤(Nc).val)(he:0<e)
    (hTrial:∀ (F:Forest (ratio G))(V:Orbit Nc)(W:Orbit Nf),JointB G (seine G F q d (A' W) (A V),A V) e)
    {r:ℕ}(hp:Stencil.LaurentRadius j G.count r)(hA:Measurable A)(hB:T.patch.Branches T.kernel SU.group)
    (hd:0<d)(hd':2*d<Next.SectorChange.firstRadius SU.group)
    (f:Mark Nc){S:Support (More Nc)}{b:Bool}(hf:AtSupport b S f)(W:Orbit Nf):
    (∫ V:Orbit Nc,actualBufferedNativeLetterRead432 Nc (f (Advance.drawn A V))
        (Scree.integrated (m:=M) (C:=H) (B:=B) (L:=L) (j:=j) P A X A' G T q d Q V W) ∂city Nc)=
      actualBufferedNativeLetterRead432 Nf
        (Advance.pushMark G T j Q X.J.M hw q d X.beta A f (Advance.drawn A' W)) (Scree.denZ (m:=H) (B:=B) (L:=L) (j:=j) X P A' W):=by
  let c:=actualBufferedNativeReadRight432 Nf (Scree.denZ (m:=H) (B:=B) (L:=L) (j:=j) X P A' W)
  let U:=Advance.gathered G j Q X.J.M hw q d f
  have hY:Integrable (fun V:Orbit Nc=>T.density X.beta W.1 V.1 • U (Advance.drawn A' W) (Advance.drawn A V)) (city Nc):=Env.integrableX
    (Env.scale (Env.along (slice_env T X.beta hB W.1) measurable_fst)
      (Env.along (g:=fun V:Orbit Nc=>(Advance.drawn A' W,Advance.drawn A V))
        (Advance.env_gathered G j Q X.J.M hw q d hp hd hd' f hf.env)
        (measurable_const.prodMk (drawn_m A hA)))) (city Nc)
  change _=c (Advance.pushMark G T j Q X.J.M hw q d X.beta A f (Advance.drawn A' W))
  simp_rw [actualBufferedSameDrawRead432 Q hQ hw hG hP he hTrial f hf]
  rw [outright G T j Q X.J.M hw q d X.beta A hp hA hB hd hd' f hf.env]
  change (∫ V:Orbit Nc,T.density X.beta W.1 V.1 • c (U (Advance.drawn A' W) (Advance.drawn A V)) ∂city Nc)=
    c (∫ V:Orbit Nc,T.density X.beta W.1 V.1 • U (Advance.drawn A' W) (Advance.drawn A V) ∂city Nc)
  rw [←c.integral_comp_comm hY]
  apply integral_congr_ae
  filter_upwards [] with V
  exact (map_smul c _ _).symm


end
end Paper
#print axioms Paper.actualBufferedSameDrawHRead432

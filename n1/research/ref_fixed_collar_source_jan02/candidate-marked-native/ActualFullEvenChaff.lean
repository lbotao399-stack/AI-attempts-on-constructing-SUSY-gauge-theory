import ActualFullEvenStartup
import ActualEvenSymMesh
import ActualEvenAnchorSum
import YM.CF.Chaff.Mite
/-! Source candidate: full even rooted physical startup conversion.
Directly adapts the original Chaff derivative and tariff proofs.
All guards and root assignments are unchanged; no strict native replay. -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxHeartbeats 550000
noncomputable section

-- Adapted original Chaff/Temp.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e v K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
def floorP(m B:Side)(p:0≤e):Briar m B e:=⟨1, Tulip.guard0 p⟩
def polarU (m B:Side)(p:0≤e)(x:Pane (CSide m B)):Briar m B e:= if h:Guard x e then ⟨x,h⟩ else floorP m B p
lemma claw(U:Pane Λ)(g:Guard U e): polarU m B p U=⟨U,g⟩:=dif_pos g
include h
lemma floorQ (g:1≤K)(x:Briar m B e)(T:Finset (Dwell Λ)): H≥1→ ‖crumb (D x).val T‖ ≤ H⁻¹^T.card*C:=by -- include h manually
 -- tune includes
 intro u
 have hp:0<H:=zero_lt_one.trans_le u; have he:D x=D x:=rfl -- h erased. edit
 have hF: ‖dilF H (D x)‖ ≤ C:= (h.jets ℝ (fun _=>x) Set.univ isOpen_univ (fun i _ j=> allows_const _ ((CStarRing.norm_of_mem_unitary (SU.fund_U ..)).trans_le g)) 0 (Set.mem_univ _)).value
 have hg:= (norm_entry (dilF H (D x)).val T ∅).trans hF; change ‖crumb (dilF H (D x)).val T‖ ≤ C at hg; rw [dil_p,norm_mul, norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le] at hg; apply le_of_mul_le_mul_left (a:=H^T.card) (hg.trans (le_of_eq ?_)) (by positivity); rw [inv_pow,←mul_assoc,mul_inv_cancel₀ (pow_pos hp _).ne',one_mul]
omit h
lemma cPick {D E:Type}[LinearOrder D][Fintype D][NormedAddCommGroup E][NormedSpace ℝ E]{A:E→ Dough D}{x:E}(p:Allows n (fun i=>dilF H (A i)) x C)(u:0<H)(T:Finset D): Allows n (fun i=>crumb (A i).val T) x (H⁻¹^T.card * C):=by
 let W: Dough D →ₗ[ℝ] ℂ:=⟨⟨fun i=> crumb i.val T,fun _ _=> crumb_add ..⟩,fun _ _=> crumb_scaleR ..⟩ -- tune
 let L:= W.toContinuousLinearMap; have he:Allows n (fun i=>crumb (dilF H (A i)).val T) x (1*C):=by refine Allows.linear (F:=Dough D) L p ?_; apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro i; rw [one_mul]; exact norm_entry ..
 let s:=H⁻¹^T.card; have ht:= he.smul s; rw [one_mul,abs_of_pos (pow_pos (inv_pos.mpr u) _)] at ht; apply ht.germ (Eventually.of_forall fun i=>?_ ); dsimp only; rw [dil_p,Complex.real_smul,←mul_assoc]; simp [s,u.ne']
include h
abbrev VStar(n:ℕ)(K:ℝ):Prop:=∀(m:Side)(X:Pane m),∀ v:tangD m,‖v‖≤1 →TransK n (RG.increment X) v K
lemma cosy (q:VStar n K)(u:0<a)(l:a≤1)(U:Pane Λ)(g:∀ i:Γ,‖i‖<a →Guard (RG.increment U i) e):∀ i:tangD Λ, ‖i‖<a → Allows n (fun y=>dilF H (D (polarU m B p (RG.increment U y)))) i C:=by
 intro i t; let f:= polarU m B p ∘ RG.increment U; let Z:=ball (0:tangD Λ) a; refine h.jets (tangD Λ) f Z isOpen_ball (fun x h y=>?_ ) i (mem_ball_zero_iff.mpr t); have he:=mem_ball_zero_iff.mp h; apply (q Λ U x (he.le.trans l) y).germ; filter_upwards [isOpen_ball.mem_nhds h] with z hz; unfold f; rw [Function.comp_apply,claw p _ (g _ (mem_ball_zero_iff.mp hz))]
def bedH(p:0≤e)(D:Briar m B e→Cipher Λ)(X:Γ):= Pastry.pane (D (polarU m B p (RG.increment 1 X)))-Pastry.pane (D (floorP m B p))
lemma Music_p(i:Briar m B e)(g:Court m B): Pastry.pane (D (routeS g i))=Pastry.pane (D i):=by rw [h.gauge]; exact Pastry.center_b ..
lemma quest(p:0≤e)(u:SU.group.El) (v:Γ)(g:Guard (RG.increment (1:Pane Λ) v) e): bedH p D (fun i=> SU.group.adjoint u (v i))=bedH p D v:=by -- tune G notation
 unfold bedH; apply congrArg (fun y=> y-Pastry.pane (D (floorP m B p))); let V:=RG.increment (1:Pane Λ) v; let U:Court m B:=fun _=>u; rw [show RG.increment (1:Pane Λ) (fun i=>SU.group.adjoint u (v i))=Lattice.gauge U V from ?_,claw p _ (g.cov U),claw p _ g]; exact Music_p h ⟨V,g⟩ U
 funext i; simp only [RG.increment, V, Pi.one_apply,mul_one, Lattice.gauge]; exact Next.SectorChange.exp_adjoint ..
variable {t:ℝ}(q:VStar n K)(u:0<a)(l:a≤1)(g:∀ i:tangD (CSide m B),‖i‖<a→Guard (RG.increment 1 i) e)
include g q h l u
lemma fruitL(p:0≤e)(j:1 ≤n)(X:0 ≤t)(v:0<H): PhysicalNext.JointLoad.Heir.Portrait (bedH p D) 0 n t (a/2) (C+C):=by
 have he(i:Γ)(hx:‖i‖<a): Allows n (fun i=> Pastry.pane (D (polarU m B p (RG.increment 1 i)))) i C:=by
    have h' := cPick (A:=fun i=>D (polarU m B p (RG.increment 1 i))) (cosy p h q u l (1:Pane Λ) g i hx) v ∅; rw [card_empty,pow_zero,one_mul] at h'; exact h'
 have hp:a/2<a:=half_lt_self u; have ht:polarU m B p (RG.increment 1 0)=floorP m B p:=by rw [show RG.increment 1 0=(1:Pane Λ) from (funext fun i=>by simp [RG.increment]),claw p _ (guard0 p)]; rfl
 let D':=bedH p D
 have hh:= (he 0 (by rwa [norm_zero])).value; rw [ht] at hh
 have hK(i:Γ)(hx:‖i‖<a): Allows n D' i (C+C):= Newt.subtract_p (he i hx) (allows_const i hh)
 refine ⟨fun i x=>let p:=hK i (x.trans_lt hp); ⟨p.1,p.2⟩,by simp only [bedH,ht,sub_self],?_⟩
 change ‖fderiv ℝ D' 0-0‖ ≤ _; have hv: fderiv ℝ D' 0=0:=by
    apply ContinuousLinearMap.ext; apply Stationary.slot_fixed Thera.yet_one (fderiv ℝ D' 0); intro y z
    let L:Γ→L[ℝ]Γ:= ContinuousLinearMap.pi (fun i=> (SU.group.adjoint y).toContinuousLinearMap ∘L ContinuousLinearMap.proj i)
    apply Stationary.chain_fixed L _ ((hK 0 (by rwa [norm_zero])).smooth.differentiableAt (by exact_mod_cast (by omega: n≠0))) z
    filter_upwards [ball_mem_nhds 0 u] with x hx using quest h p _ _ (g _ (mem_ball_zero_iff.mp hx))
 rw [hv,sub_zero,norm_zero]; exact mul_nonneg (add_nonneg h.pos h.pos) X
end YM.CF.Chaff.FullEvenStartup


-- Adapted original Chaff/Pulse.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
abbrev sailX(P:BudgetPoint)(X:Support N):= Lattice.halo (2*P.B) X
abbrev taleX(P:BudgetPoint)(X:Support N):= Lattice.halo (3*P.B) X
lemma arms_e (S:Support N) : sailX P S⊆ taleX P S:=Corona.halo_mono (by omega) le_rfl
lemma link_l (S:Support N)(v:12 ≤P.B): RG.inspected (sailX P S)⊆ taleX P S:= Subset.trans (Yaw.touchK _) (by
 unfold sailX taleX; intro i hi; obtain ⟨u,h,g⟩:=halo_spec.mp hi; obtain ⟨q,f,t⟩:=halo_spec.mp h; exact halo_spec.mpr ⟨q,f,(separation_triangle _ u _).trans (by omega)⟩)
lemma fenceW (S:Support N){U W:Wilson.Config SU.group N}(p: Agrees (inspected S) U W) (z:ℝ): pingS z S U ↔ pingS z S W:=by -- U bind
 have he(i:Face (Per N))(l:¬ Disjoint S (touched i)):faceValue U i=faceValue W i:=by
    apply travel_local _ _ U W; apply agrees_mono p; intro y g; refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩); rw [if_neg l]; exact List.mem_toFinset.mpr g
 exact ⟨fun v i w=> he i w ▸ v i w,fun v i w=> (he i w).symm ▸ v i w⟩
include A pH l
lemma fare_H (T:Stamp m B)(X:Pane Λ)(g:pingS P.threshold (sailX P T) X)(y: Ids Λ) : Agrees T (R (X,y)) X:=by
 intro i hv hx; apply A.lamp; let f:= Lattice.halo (2*P.B) T; have he:pingS a f X:= fun b u=>(g b u).trans_le pH; apply Disjoint.mono_right _ (show Disjoint (flags a X) f from (show Disjoint f _ from ping_le he).symm) -- tune
 apply Corona.halo_mono (show c ≤2*P.B by omega); exact insert_subset hv (singleton_subset_iff.mpr hx)
def pulseQ (p:0≤e)(R:Scree.Loom Λ)(F:Briar m B e→ Cipher Λ)(P:BudgetPoint)(S:Stamp m B):InkD Λ:=
 let U(x:Pane Λ):= polarU m B p (R (x,Classical.arbitrary _)); let b:= hollow (n:=Dwell Λ) (Pastry.pane (F (floorP m B p)))
 Set.indicator {x:Pane Λ|pingS P.threshold (sailX P S) x} fun x:Pane Λ=> F (U x)-b -- unused S' issue
include v h
lemma base_P {y:Briar m B e}(i:Pane Λ)(f:pingS P.threshold (sailX P S) i)(u: Agrees S i y.val): pulseQ p R D P S i= D y-hollow (Pastry.pane (D (floorP m B p))):=by
 unfold pulseQ; rw [Set.indicator_of_mem (show i∈ _ from f)]; let Z:=Classical.arbitrary (Ids Λ); let X:= R (i,Z); have he:= A.paid (i,Z); change D (polarU m B p X)-_= _; rw [show polarU m B p X= _ from claw p X (he.shrink v.le)]; apply congrArg (fun w=> w-hollow (n:=Dwell Λ) _)
 exact h.locality _ _ (fun j t k=> (fare_H A pH l S i f Z j t k).trans (u j t k)) -- tune
local notation "Φ" => pulseQ p R D P S
lemma currentX (v':12 ≤ P.B):LocalOn (taleX P S) Φ:=by
 intro x y k; let Z:= sailX P S
 have he:= fenceW Z (agrees_mono k (Finset.coe_subset.mpr (link_l _ v'))) P.threshold -- tune
 by_cases q:pingS P.threshold Z x
 · have hy:= he.mp q; let t:=Classical.arbitrary (Ids Λ); let X:=R (x,t); let w:Briar m B e:=⟨X,(A.paid _).shrink v.le⟩; have hu:Agrees S x w.val:=fun j ht hx=>(fare_H A pH l S x q t j ht hx).symm
   rw [base_P p h A pH v l x q hu]; exact Eq.symm (base_P p h A pH v l y hy (fun i hi ht=> (k _ (halo_subset _ S hi) (halo_subset _ S ht)).symm.trans (hu _ hi ht)))
 simp only [pulseQ]; rw [Set.indicator_of_notMem (show x∉_ from q),Set.indicator_of_notMem (show y∉_ from fun y'=>q (he.mpr y'))]
lemma φs_b (i:Pane Λ) : Flour (camp S) (Φ i).val:=by
 unfold pulseQ; by_cases z:i ∈ {x:Pane Λ|pingS P.threshold (sailX P S) x}; swap; · rw [Set.indicator_of_notMem z]; exact Flour.trivial
 rw [Set.indicator_of_mem z]; exact (Pastry.stretch (camp S)).sub_mem (h.grammar _) ((stretch_ok (hollow _)).2 (Flour.grainE.smul _))
lemma φs_g (i: Pane Λ)(u:Court m B) : Φ (Lattice.gauge u i)=paintR false false (tradew Λ u) (Φ i):=by
 have hv:=pingB (X:=sailX P S) (e:=P.threshold) i u; by_cases z:pingS P.threshold (sailX P S) i; swap; · unfold pulseQ; rw [Set.indicator_of_notMem (show i∉_ from z),Set.indicator_of_notMem (show Lattice.gauge u i∉_ from mt hv.mp z)]; exact Eq.symm (map_zero _)
 let t:=Classical.arbitrary (Ids Λ); let y:Briar m B e:=⟨R (i,t),(A.paid _).shrink v.le⟩; have hu:Agrees S i y.val:=fun j h t'=> (fare_H A pH l S i z t j h t').symm
 have he:Agrees S (Lattice.gauge u i) (routeS u y).val:=fun j t v=>by change _* _ * _= _* _* _; exact congrArg (fun x'=> u _ * x' * (u _)⁻¹) (hu j t v)
 rw [base_P p h A pH v l (gauge u i) (hv.mpr z) he, base_P p h A pH v l i z hu,h.gauge,map_sub,show paintR false false (tradew Λ u) (hollow _)=_ from Pastry.fold_hollow ..] -- tune
lemma pulse_m : Measurable Φ:=by
 let z:=Classical.arbitrary (Ids Λ); let X(x:Pane Λ):= R (x,z); have he:Measurable X:= A.bill.comp (measurable_id.prodMk measurable_const)
 let f(x:Pane Λ):= polarU m B p (X x); have hq:Measurable f := by
    apply Measurable.subtype_mk; change Measurable fun i=> (polarU m B p (X i)).val; simp_rw [claw p (X _) ((A.paid _).shrink v.le)]; exact he
 exact (Measurable.indicator ((h.continuous_T.measurable.comp hq).sub measurable_const) (ping_o (e:=P.threshold) (X:= sailX P S)).measurableSet)
end YM.CF.Chaff.FullEvenStartup


-- Adapted original Chaff/Hub.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) (t:Grove (terr _) S)
def riseH(P:BudgetPoint)(m:ℕ):=P.threshold*(1+m:ℝ)^P.power
def efflux(P:BudgetPoint)(X:Support (More N))(i:Seat N)(e:Skye.reach N): tangD N→L[ℝ] SU.group.Color := if e.1∈ X then Lyre.width P i e • ContinuousLinearMap.proj e else 0 -- tune ns
include t y
lemma life_s (P:BudgetPoint)(i:Skye.reach Λ):‖efflux P S o i‖ ≤ riseH P S.card:=by
 have hx:0 ≤ riseH P S.card:=mul_nonneg P.threshold_pos.le (by positivity)
 unfold efflux; split; swap; · rwa [norm_zero]
 next v=> apply ContinuousLinearMap.opNorm_le_bound _ hx; intro x; rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (Lyre.width_pos P _ _).le]; refine mul_le_mul ?_ (norm_le_pi_norm x i) (norm_nonneg _) hx; unfold riseH Lyre.width; have hu:= P.threshold_pos; gcongr; exact (t.lim _ v _ y).le
private def catchV(P:BudgetPoint)(X:Stamp m B)(o:Seat Λ): Γ→L[ℝ]Γ:= ContinuousLinearMap.pi (efflux P X o)
lemma tall_v (P:BudgetPoint): Allows n (catchV (m:=m) P S o) 0 (riseH P S.card):=by
 have ht:0≤riseH P S.card:=mul_nonneg P.threshold_pos.le (by positivity); apply allows_linear
 · refine ContinuousLinearMap.opNorm_le_bound _ ht fun x=>?_ ; apply (pi_norm_le_iff_of_nonneg (mul_nonneg ht (norm_nonneg _))).mpr; intro i; change ‖(efflux P S o i) x‖ ≤ _; exact ((efflux P S o i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (life_s o y t P i) (norm_nonneg _))
 rw [map_zero,norm_zero]; exact ht
omit t y
lemma wind_p {v':ℝ}{Υ:Support (More N)}(u:Pane N)(X:tangD N→L[ℝ]tangD N)(p:pingS v' Υ u):∀ᶠ y:tangD N in 𝓝 0,pingS v' Υ (RG.increment u (X y)):=by
 let τ (y:tangD N):=RG.increment u (X y); have he:τ 0=u:=by unfold τ; rw [map_zero]; funext i; simp [RG.increment]
 have h:Continuous τ:=continuous_pi (fun i=> (SU.group.lieExp_cont.comp ((continuous_apply i).comp X.continuous)).mul continuous_const)
 exact (he ▸ h.tendsto 0 : Tendsto τ (𝓝 0) (𝓝 u)).eventually (ping_o.mem_nhds p) -- tune
local notation "Φ"=> pulseQ p R D P S
local notation "α"=> riseH P S.card
local notation "Ψ" V=> RG.increment V ∘ Prism.trunk P o
include A h l v pH
variable (q: P.order=n)
include p q
lemma girth_L (Z:Finset (Dwell Λ))(u:Pane Λ)(hp:1≤K)(v':pingS P.threshold (sailX P S) u): crumb (Φ u).val Z= crumb (D (polarU m B p (R (u,Classical.arbitrary _)))).val Z - if Z=∅ then Pastry.pane (D (floorP m B p)) else 0:=by
 unfold pulseQ; rw [Set.indicator_of_mem (show u∈_ from v')]; simp only [crumb]; change _- ((_:ℂ) • (1:FC (Dwell Λ))) Z ∅=_; by_cases e:Z=∅<;>simp [e,Matrix.one_apply] -- tune
include o t y
lemma trunk_p (U: Pane Λ)(u:pingS P.threshold (sailX P S) U)(τ:Ids Λ): let X:= R (U,τ); ∀ i:Γ, Agrees S ((Ψ U) i) (RG.increment X (catchV P S o i)) :=by
 intro V i j s k; unfold RG.increment; rw [show V j=U j from fare_H A pH l S U u τ j s k]; rw [show catchV P S o i j = efflux P S o j i from rfl, efflux,if_pos (by exact s)]; rfl
lemma expense (U:Pane Λ)(u:pingS P.threshold (sailX P S) U)(k:VStar n K)(g:1≤K)(k':1≤H)(Z:Finset (Dwell Λ)):
 Signs P o (fun i=> crumb (Φ (RG.increment U i)).val Z) ((composeCost n (H⁻¹^Z.card*C) α )+if Z=∅ then C else 0):=by
 obtain ⟨ε,f,s',w⟩:= toll_y v; let M:=catchV (m:=m) P S o; let x:=Classical.arbitrary (Ids Λ); let V:= R (U,x); have hv:Guard V s:= A.paid _; let J:= RG.increment V; let X:=fun i=>D (polarU m B p (J i)); let tH:=cosy p h k f s' V (w _ V hv); have hx: Allows n (fun i=> crumb (X (M i)).val Z) 0 (composeCost n (H⁻¹^Z.card*C) α) :=by
    have hp:‖M 0‖ < ε:=by rwa [map_zero,norm_zero]
    exact (cPick (A:=X) (tH (M 0) hp) (zero_lt_one.trans_le k') Z).comp (tall_v o y t P) -- tune b
 let c' := Pastry.pane (D (floorP m B p)); have ht: Allows n (fun _:Γ=> if Z=∅ then c' else (0:ℂ)) 0 (if Z=∅ then C else 0):=by
    apply allows_const; split_ifs; · have hz:= floorQ h g (floorP m B p) ∅ k'; rw [card_empty,pow_zero,one_mul] at hz; exact hz
    simp
 apply Prism.skills; rw [q]; refine (Newt.subtract_p hx ht).germ ?_; have hk:= trunk_p p h A pH v l o y t q U u x -- argument order
 filter_upwards [wind_p U (Prism.trunk P o) u,M.continuous.continuousAt.eventually (p:=fun v=>v∈ball (0:Γ) ε) (show ball (0:Γ) ε∈ 𝓝 (M 0) from by rw [map_zero]; exact ball_mem_nhds _ f)] with i y' e
 have hp:= hk i; have hu := base_P (y:=⟨J (M i),w _ V hv _ (mem_ball_zero_iff.mp e)⟩) p h A pH v l _ y' hp; change crumb (X (M i)).val Z-_=crumb (Φ _).val Z; unfold X; rw [claw p _ (w _ V hv _ (mem_ball_zero_iff.mp e)),hu]; unfold crumb; unfold c'; by_cases z:Z=∅<;>simp [z,Subalgebra.coe_sub, hollow,J] 
end YM.CF.Chaff.FullEvenStartup


-- Adapted original Chaff/Scent.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) (t:Grove (terr _) S)
open Prism
local notation "β"=> P.threshold
local notation "ζ"=> P.B
local notation "Π"=> P.power
def ailed(q:ℕ):ℝ:= 16*(2* (2*q:ℕ)+1:ℝ)^5 * Fintype.card PlaqAxes
lemma ailP(b:ℕ):0 ≤ ailed b:=by unfold ailed; positivity
lemma galeP (u:Pane N) (f: Seat N→ SU.E)(x:tangD N): Lattice.gauge f (RG.increment u x)=RG.increment (Lattice.gauge f u) (fun j=>SU.group.adjoint (f j.1) (x j)):=by funext i; simp only [RG.increment,Next.SectorChange.exp_adjoint,Lattice.gauge]; group
lemma hailF {s:ℝ}(hB:0 ≤ s)(U:Pane Λ)(p:Grove (terr _) S) (v:o∈ S)(g:pingS s (sailX P S) U)(t: 4*P.B<(Domain m B).val)(u:S.card≤ P.B):∃ z:Court m B,∀ i:reach Λ,i.1∈ S→SU.group.chord (Lattice.gauge z U i)≤ailed P.B*s:=by
 let b:= P.B; let F (z:Site ξ)(p:PlaqAxes):= Pressure.toll U (z,p)
 have ht(y':Site ξ)(g':separation o y'≤ 2*P.B)(V:PlaqAxes):F y' V ≤ s:= (LT.lt.le (g (y',V) (fun u=> Finset.disjoint_left.mp u (halo_spec.mpr ⟨o,v,g'⟩) (Work.E01.base_touched (y',V))))) -- tune
 obtain ⟨z,V⟩:= Work.E08.axial_patch o U b (2*b) (by have hp:0<b:=P.B_pos; omega) (by change 2*(2*b)< (Domain m B).val; unfold b; omega) s hB ht
 refine ⟨z,fun i q=> ?_⟩; exact V i (((p.lim _ v i.1 q).le).trans u) -- tune
-- Chart norm ray mix
abbrev dex (a c:ℝ):Prop:= ∀ u : SU.group.El, SU.group.chord u ≤ c → SU.group.lieExp (SU.group.plog (SU.group.mat u))=u∧‖SU.group.plog (SU.group.mat u)‖ ≤ a * SU.group.chord u
abbrev Brink(n:ℕ)(g D:ℝ):Prop:=∀{E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E] (p:E→SU.group.Color)(x:E)(s),0<s→s ≤g→Allows n p x s→∀ a:SU.group.Color, ‖a‖≤ s→ Allows n (fun y=> Char.mount (p y,a)) x (D*s) ∧ ∀ᶠ y in 𝓝 x, SU.group.lieExp (Char.mount (p y,a))=SU.group.lieExp (p y)*SU.group.lieExp a
lemma braved (v:1≤ n):∃ b d:ℝ,0<b∧0<d∧ Brink n b d:=Char.pass_n SU.group n v
abbrev black_t(P:BudgetPoint):= ailed P.B * P.threshold
def leanP(P:BudgetPoint)(x:ℝ):= x*black_t P+riseH P P.B
lemma lean_P(P:BudgetPoint){b:ℝ}(q:0≤b):0<leanP P b:= by refine add_pos_of_nonneg_of_pos (mul_nonneg q (mul_nonneg (ailP _) P.threshold_pos.le)) (mul_pos P.threshold_pos (by positivity))
variable {r C0 t' tH z:ℝ} (pn:0≤C0)(u:dex C0 t')(g: black_t P ≤ t')(q:P.order=n)(u':Brink n tH r)(p':0<r)(hu: leanP P C0 ≤ tH)
local notation "α"=> leanP P C0
local notation "κ"=> r* α
local notation "Δ"=> pulseQ p R D P S
include pn u g q u' p' hu y t
lemma pool_s (X: Pane Λ)(ht:pingS β (sailX P S) X)(hl: S.card≤P.B)(hw:4*P.B < (Domain m B).val):∃ (L:Γ→Γ)(Y:Court m B), Allows n L 0 κ ∧∀ᶠ i:Γ in 𝓝 0, Agrees S (RG.increment 1 (L i)) (Lattice.gauge Y (RG.increment X (Prism.trunk P o i))):=by
 have hf:=P.threshold_pos; have hx:= lean_P P pn; obtain ⟨z,f⟩:=hailF (S:=S) (P:=P) o hf.le X t y ht hw hl
 let V:=Lattice.gauge z X; let U(j:reach Λ):= SU.group.plog (SU.group.mat (V j)); let Q(j:reach Λ):Γ→L[ℝ] SU.group.Color:= (SU.group.adjoint (z j.1)).toContinuousLinearMap.comp (efflux P S o j); have he(i:reach Λ):Allows n (Q i) 0 α:=by
    have ho: ‖Q i‖ ≤ riseH P S.card:=by unfold Q; apply (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul ?_ (life_s o y t P i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)); apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]; exact (SU.group.norm_adjoint ..).le -- tune
    have hv : riseH P S.card≤ riseH P P.B:=by unfold riseH; gcongr
    exact allows_linear (ho.trans (hv.trans (le_add_of_nonneg_left (mul_nonneg pn (mul_nonneg (ailP _) hf.le))))) (by rw [map_zero,norm_zero]; exact hx.le)
 let L(x:Γ):Γ:=fun i=>if i.1∈ S then Char.mount (Q i x,U i) else 0
 have hv(i:reach Λ)(p:i.1∈ S):Allows n (fun y=>L y i) 0 κ ∧ ∀ᶠ x in 𝓝 0, SU.group.lieExp (L x i)= SU.group.lieExp (Q i x)* V i:=by
    have w:= f i p; obtain ⟨x,hk⟩:=u (V i) (w.trans g); simp_rw [L,if_pos p]; rw [← show SU.group.lieExp (U i)=V i from x]; exact u' (Q i) 0 _ hx hu (he i) _ (hk.trans ((mul_le_mul_of_nonneg_left w pn).trans (le_add_of_nonneg_right (mul_nonneg hf.le (by positivity)))))
 refine ⟨L,z,allows_pi (mul_nonneg p'.le hx.le) (fun i=> ?_),?_⟩
 · by_cases h:i.1∈S; exact (hv i h).1; unfold L; simp only [if_neg h]; exact allows_const _ (by rw [norm_zero]; positivity)
 have h(i:reach Λ):∀ᶠ x in 𝓝 0, i.1∈S → SU.group.lieExp (L x i)=SU.group.lieExp (SU.group.adjoint (z i.1) (Prism.trunk P o x i))* V i:=by
    by_cases l:i.1∈ S; swap; · exact Eventually.of_forall fun x v=> (l v).elim
    have hb(x): Q i x= SU.group.adjoint (z i.1) (Prism.trunk P o x i):=by unfold Q; rw [efflux,if_pos l]; rfl
    filter_upwards [(hv i l).2] with x g; rw [g,hb]
    intro; rfl
 filter_upwards [eventually_all.mpr h] with x v; rw [galeP]; intro j hj hk; unfold RG.increment; rw [Pi.one_apply,mul_one]; exact v j hj
variable (k:VStar n K)(f:0<H){b:ℝ}(b0:0<b)(lq:b≤1)(w:∀ i:tangD (CSide m B),‖i‖< b→Guard (RG.increment 1 i) e)(g':r*leanP P C0 ≤ b/2)
include h p A pH v l k f b0 lq w g'
lemma scent_C (X:Pane Λ)(hx:pingS β (sailX P S) X)(hl:S.card≤P.B)(hw:4* P.B < (Domain m B).val):
 Signs P o (fun x=> Pastry.pane (Δ (RG.increment X x))) (composeCost n (2*(C+C)*κ^2) 1):=by
 obtain ⟨L,y0,he,V⟩:= pool_s o y t pn u g q u' p' hu X hx hl hw
 let U(x):= RG.increment X (Prism.trunk P o x); have hs:0<κ:=mul_pos p' (lean_P P pn); have hg:κ<b:=g'.trans_lt (half_lt_self b0); let M(x):= κ⁻¹ • L x; have hp:=he.smul κ⁻¹; rw [abs_of_pos (inv_pos.mpr hs),inv_mul_cancel₀ hs.ne'] at hp
 have hm:‖M 0‖ ≤1:=hp.value; have he': ‖L 0‖ < b:=he.value.trans_lt hg; have hn:= P.order_ge; rw [q] at hn
 have ht:= Newt.portrait (f:= bedH p D) (by omega: n ≥ 2) (fruitL h k b0 lq w p (by omega) hs.le f) hs.le g' (hg.le.trans lq) hm
 apply Prism.skills; rw [q]; refine (ht.comp (f:=M) hp).germ ?_
 filter_upwards [wind_p X (Prism.trunk P o) hx, he.smooth.continuousAt.norm.eventually (gt_mem_nhds he'), V] with i vx ht k' -- tune X binder
 have hi: ‖L i‖< b:=ht; let T:=RG.increment (1:Pane Λ) (L i); let X' := Lattice.gauge y0 (U i); let z:Briar m B e:=⟨T,w _ hi⟩; have hw : Agrees S X' z.val:=fun j g z=> (k' j g z).symm
 have hy:= base_P p h A pH v l X' ((pingB (U i) y0).2 vx) hw -- v0 missing
 let C' := (D z); let K':= D (floorP m B p); have hs:(bedH p D (κ • M i))= Pastry.pane C'-Pastry.pane K':=by unfold M; rw [smul_inv_smul₀ hs.ne']; unfold bedH; rw [claw p _ (w _ hi)]
 change bedH p D _= Pastry.pane (Δ (U i)); have he: Pastry.pane (Δ (U i))=Pastry.pane (Δ X'):=by unfold X'; rw [φs_g p h A pH v l]; exact (Pastry.center_b ..).symm
 rw [hs,he,hy]; exact (congrArg (fun c:ℂ=>Pastry.pane C'-c) (Pastry.hullB (n:=Dwell Λ) _)).symm
end YM.CF.Chaff.FullEvenStartup


-- Adapted original Chaff/Load.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) (t:Grove (terr _) S)
variable {r Y V:ℝ}
private abbrev Tun:= Bool × (SpinIdx × SU.Slot)
def mealz:= Fintype.card Tun
lemma foot_M(X: Stamp m B) : (camp (n:=Λ) X).card ≤ X.card*mealz:=by
 let f (i:Dwell Λ): Site ξ × Tun := (node i.2.1.1, i.1,i.2.1.2,i.2.2); have he:Injective f:=by
    rintro ⟨b,⟨⟨x,p⟩,i⟩⟩ ⟨c,⟨⟨y,q⟩,j⟩⟩ v; change (_,_)=(_,_ ) at v; have h:node x=node y:= (Prod.mk.inj v).1; have hv:x=y:=(assembly Λ).embed_injective (add_right_cancel h); simpa only [f,Prod.mk.injEq,hv,true_and] using v -- h.
 rw [← Finset.card_image_of_injective (camp X) he]; let A:= X ×ˢ (univ:Finset Tun); have ht:A.card=X.card*mealz:=by simp [A,mealz]
 refine (card_le_card ?_).trans_eq ht; intro j z; obtain ⟨i,y,rfl⟩:=mem_image.mp z; exact mem_product.mpr ⟨(mem_filter.mp y).2,mem_univ _⟩
lemma paceZ {μ:ℝ}(X:Stamp m B)(T:ℝ)(u:μ*mealz ≤ T)(p:0≤ μ):
 ∑ i∈ (camp (n:=Λ) X).powerset,μ^i.card ≤ rent T X:=by
 let S:=camp (n:=Λ) X; let P:= μ+1; have hp:1≤P:= le_add_of_nonneg_left p
 rw [show ∑ i∈ S.powerset,μ^i.card=P^S.card from ?_]; swap; · simpa only [prod_const] using (Finset.prod_add_one (f:=fun _=>μ) S).symm
 apply ((pow_le_pow_left₀ (zero_le_one.trans hp) (Real.add_one_le_exp μ) _).trans (pow_le_pow_right₀ (Real.one_le_exp p) (foot_M X))).trans
 rw [←Real.exp_nat_mul]; unfold rent; apply Real.exp_monotone; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) X.card] -- tune
private lemma expense_x {T:Finset (Dwell Λ)}(e: T⊆ camp (n:=Λ) S)(P:BudgetPoint)(V:ℝ)(p:0 ≤ V)(u:o∈ S)(q: Grove (terr _) S) : tariff P o V T ≤ (1+ S.card:ℝ)^P.power*V^T.card:=by
 have he:endL o T ≤ S.card:= Finset.sup_le fun i v=> (q.lim _ u _ (mem_filter.mp (e v)).2).le; unfold Scree.tariff; gcongr
def taxH (P:BudgetPoint)(m:ℕ)(C κ:ℝ):ℝ:= if m≤ P.B then composeCost P.order (2*(C+C)*κ^2) 1 else composeCost P.order C (riseH P m)+ C
def buyT (P:BudgetPoint)(m:ℕ)(C H:ℝ)(k:ℕ):ℝ:= composeCost P.order (H⁻¹^k*C) (riseH P m)
abbrev levyP (m B:Side)(P:BudgetPoint)(S:Stamp m B)(C H κ:ℝ)(i:Finset (Dwell (CSide m B))):= if i=∅ then taxH P S.card C κ else if i⊆ camp S then buyT P S.card C H i.card else 0
lemma ψtax (P:BudgetPoint)(n:ℕ)(u:0≤C)(b:ℝ):0 ≤ taxH P n C b:=by
 have he:= P.threshold_pos; unfold taxH; split<;>unfold composeCost<;> try unfold riseH
 all_goals positivity
lemma levy_pos (P:BudgetPoint)(U:Stamp m B)(u:0 ≤ C)(l:0<H)(b:ℝ) :∀ i, 0 ≤ levyP m B P U C H b i:=by
 intro i; unfold levyP; have hp:=P.threshold_pos; split; exact ψtax _ _ u _; split; unfold buyT composeCost riseH; positivity
 exact le_rfl
lemma kernelL {I:Type*}[Fintype I][DecidableEq I]{N:Finset I→ℝ}{P:Finset I}{f:Finset I→ ℝ}(h:∀ i:Finset I, f i≠0 → i⊆P) (u:∀ i⊆P, i≠∅ → f i ≤ N i)(g:0 ≤N ∅): (∑ i:Finset I,f i)≤ f ∅ + ∑ i∈ P.powerset,N i:=by
 let T:=P.powerset; have he:(∅:Finset I)∈T:=by simp [T]
 rw [← sum_subset T.subset_univ (fun x _ g=>by_contra fun i=>g (mem_powerset.mpr (h x i))), ←add_sum_erase _ _ he]; apply add_le_add_right; exact (sum_le_sum (fun i p=>u i (mem_powerset.mp (mem_of_mem_erase p)) (ne_of_mem_erase p))).trans (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun i _ g'=>by rw [show i=∅ by contrapose! g'; exact mem_erase_of_ne_of_mem g'.ne_empty ‹_›]; exact g))
def payP(P:BudgetPoint)(u:ℕ):ℝ:= (1+u:ℝ)^P.power
lemma shootB (S:Stamp m B)(p':0≤Y)(k:H>0)(V:ℝ)(hv:0≤V)(pT:0≤r)(ht:r≤1)(l:Y* H⁻¹ ≤ r*V)(u:0≤C)(M:ℕ)(b q:ℝ)(v:V*mealz≤b)(o:Seat Λ)(z:o∈S)(h:Grove (terr _) S):
 (∑ i:Finset (Dwell Λ), Scree.tariff P o Y i * levyP m B P S C H q i) ≤ taxH P S.card C q + r* (rent b S* (payP P S.card * composeCost P.order C (riseH P S.card))):=by
 let α:=composeCost P.order C (riseH P S.card); let Z:=payP P S.card; let L(i:Finset (Dwell Λ)):=Scree.tariff P o Y i*levyP m B P S C H q i
 have hp:0≤α:=by unfold α riseH composeCost; have he:=P.threshold_pos; positivity
 have hZ:0≤ Z:=by unfold Z payP; positivity
 let F(i:Finset (Dwell Λ)):=r* (V^i.card*(Z*α))
 have hf(i:Finset (Dwell Λ))(g:i ⊆ camp S)(hA:i ≠∅): L i≤ F i:=by
    let X:= i.card; have he: H⁻¹^i.card *α = levyP m B P S C H q i:=by unfold levyP buyT; rw [if_neg hA,if_pos g]; unfold α composeCost; ring
    have hw:0 ≤ H⁻¹:= (inv_pos.mpr k).le
    have hy: Y^i.card * H⁻¹ ^i.card ≤ r*V^i.card:=by rw [←mul_pow]; apply (pow_le_pow_left₀ (mul_nonneg p' hw) l _).trans; rw [mul_pow]; exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one pT ht (show 1 ≤ i.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hA))).trans_eq (pow_one _)) (pow_nonneg hv _)
    have hh:= expense_x (m:=m) o g P Y p' z h -- B implicit tune args
    unfold L; rw [←he]; calc
     _ ≤ (Z*Y^X)*(H⁻¹^X*α):=mul_le_mul_of_nonneg_right hh (by positivity)
     _ = (Y^X*H⁻¹^X)*(Z*α):=by ring
     _ ≤ _:= (mul_le_mul_of_nonneg_right hy (mul_nonneg hZ hp)).trans_eq (mul_assoc ..) -- assoc
 have hm:= kernelL (P:=camp (n:=Λ) S) (f:=L) (N:=F) (fun i u=>?_) hf (by simp only [F]; positivity); swap; · by_cases h:i=∅; simp [h]; by_contra p; unfold L at u; rw [levyP,if_neg h,if_neg p,mul_zero] at u; exact u rfl
 have he: L ∅ = taxH P S.card C q:=by unfold L Scree.tariff endL; simp [levyP]
 change ∑ i:Finset (Dwell Λ),L i≤ taxH _ _ _ _+r* (rent b S* (Z*α)); rw [he] at hm; refine hm.trans (add_le_add_right ?_ _); unfold F; rw [←mul_sum, ←sum_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (paceZ S b v hv) (mul_nonneg hZ hp)) pT


-- Adapted original Chaff/Echo.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) (t:Grove (terr _) S)
variable {r Y V x μ b θ C' ρ:ℝ} {M:ℕ}
lemma polyF (n:ℕ)(p:0<a):∃ c:ℝ,0≤c∧∀ i:ℕ,(1+i:ℝ)^n ≤ c*Real.exp (a*i):=by
 obtain ⟨c,u,h⟩:= Jet.stash 0 le_rfl n (show 0<2*a by linarith); refine ⟨_,u,fun i=>?_⟩; have hf:= h 1 zero_le_one i i le_rfl; rw [show 2*a/2=a by ring] at hf; let r:= (1+i:ℝ); have he: Real.exp (a*i)* (1+i:ℝ)^n≤Real.exp (a*i)* mercury i n 0 1:=by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; unfold mercury; apply le_mul_of_one_le_left (by positivity); rw [mul_zero,Real.exp_zero,mul_one,mul_one]; have h: (1:ℝ) ≤ n.factorial:=by exact_mod_cast Nat.factorial_pos _
    exact one_le_mul_of_one_le_of_one_le h (by simp)
 apply le_of_mul_le_mul_left ((he.trans hf).trans (le_of_eq ?_)) (Real.exp_pos _); rw [mul_one, mul_left_comm,← Real.exp_add]; congr 2; ring
lemma tuneR(K n:ℕ)(p:0<a):∃ V:ℝ,0 ≤ V∧∀ (P:BudgetPoint), P.power=K→ P.order=n→∀ (i:ℕ)(C:ℝ),0 ≤ C→ payP P i*(composeCost P.order C (riseH P i))+ C ≤ V*(Real.exp (a*i)*C):=by
 obtain ⟨X,t,g⟩:= polyF (K+K*n) p; let M:= n.factorial*(2:ℝ)^n; have hM:0 ≤ M:=by unfold M; positivity
 refine ⟨M*X+1,by positivity,fun P b c i C u=>?_⟩; rw [add_mul,one_mul]; unfold payP composeCost riseH; rw [b,c]; apply add_le_add
 · let q:ℝ:=(1+i:ℝ)^K; have hx:q ≥ 1:=one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i]); have ht:1+P.threshold*q≤2*q:=(by rw [two_mul]; exact add_le_add hx (mul_le_of_le_one_left (zero_le_one.trans hx) P.threshold_le)); change q*((n.factorial:ℝ)*C*(1+P.threshold*q)^n) ≤ _; have hy: 0 ≤ (1+P.threshold*q):=by have he:=P.threshold_pos; positivity
   calc
    _ ≤ q*(n.factorial*C*(2*q)^n):=by gcongr
    _ = M*C*(1+i:ℝ)^(K+K*n):=by unfold q M; rw [pow_add,mul_pow,pow_mul]; ring
    _ ≤ _:= (mul_le_mul_of_nonneg_left (g i) (mul_nonneg hM u)).trans_eq (by ring)
 exact le_mul_of_one_le_left u (Real.one_le_exp (mul_nonneg p.le (Nat.cast_nonneg _)))
open Fief
lemma pay_g (T:Stamp m B)(h:Grove (terr _) T)(g:0<b)(t:2*P.supportExponent*(tileN 3)≤ b/2* (P.B:ℝ)):Real.exp (P.supportExponent* coverNumber P.B (taleX P T)) ≤ Real.exp (P.supportExponent*tileN 3)*rent (b/2) T:=by
 let F:= idrat (Domain m B); have ht (x:Site ξ): F.parent x=x:=by nth_rw 1 [←show F.embed x=x from glass ..]; exact Ratio.embed_parent ..
 have he:T.image F.parent=T:=by ext; simp [ht]
 nth_rw 1 [←he]; unfold taleX; exact fen F T P.B 3 P.B_pos _ P.supportExponent g P.exponent_pos.le (by change 2*P.supportExponent*(tileN 3)≤ b/2* (↑(1:ℕ):ℝ)* P.B; simp only [Nat.cast_one,mul_one]; exact t) h
/-- helper bill piece, integrate into spine. -/
abbrev cliff (P:BudgetPoint)(a C κ V t:ℝ)(U:Stamp m B):= taxH P U.card C κ+ t *(rent a U*(payP P U.card* composeCost P.order C (riseH P U.card)))
def HopeN(P:BudgetPoint)(a V t κ:ℝ):ℝ:= Real.exp (P.supportExponent * tileN 3)*(composeCost P.order (4*κ^2) 1+ Real.exp (-a*P.B)*V+t*V)
lemma hope_ng (p:0≤ V)(t:0≤ r): 0≤ HopeN P a V r θ:=by unfold HopeN composeCost; positivity
lemma told_S (S:Stamp m B)(v':0 ≤ V)(u:0 ≤ C)(f:0< b)(t:0≤r)(h:Grove (terr _) S)(x:payP P S.card*(composeCost P.order C (riseH P S.card))+C ≤ V*(rent b S*C))(y:2*P.supportExponent*(tileN 3)≤ b*(P.B:ℝ)) :
 P.mass (taleX P S) (cliff (m:=m) P b C θ μ r S) ≤ HopeN P b V r θ*(rent (4*b) S*C):=by
 let q:=Real.exp (P.supportExponent*tileN 3); have hv:=pay_g S h (b:=2*b) (by positivity) (by rw [show 2*b/2=b by ring]; exact y); rw [show 2*b/2=b by ring] at hv; let V':=cliff (m:=m) P b C θ μ r S; let Y:=composeCost P.order C (riseH P S.card); let t':=payP P S.card; let T (a:ℝ):=rent a S; let W:=T (4*b)
 have hU:1≤T b:= rent_one f.le S; have ht:1 ≤ t':= one_le_pow₀ (by simp); have hw:0 ≤ Y:=by unfold Y riseH composeCost; have he:=P.threshold_pos; positivity
 have hh:T b*T b*T b ≤ W:=by unfold T W rent; simp only [←Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg f.le (Nat.cast_nonneg (α:=ℝ) S.card)]
 have he:T b*(r*(T b*(t'*Y))) ≤ r*V*(W*C) :=by
    have hy:= (le_add_of_nonneg_right u).trans x; change t'*Y≤ V*(T b*C) at hy
    let R:=T b; have h:0 ≤R :=zero_le_one.trans hU; apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy h) t) h).trans
    have hℓ:=mul_le_mul_of_nonneg_left hh (show 0 ≤ r*V*C by positivity); linarith -- maybe slow
 unfold BudgetPoint.mass; have hi:0≤V':= add_nonneg (ψtax _ _ u _) (mul_nonneg t (mul_nonneg (rent_pos ..).le (mul_nonneg (one_pos.trans_le ht).le hw)))
 refine (mul_le_mul_of_nonneg_right hv hi).trans ?_; set K1:=composeCost P.order (4*θ^2) 1; let K2:=Real.exp (-b*P.B)*V; have hk:0≤ K1:=by unfold K1 composeCost; positivity
 change q*T b*(taxH _ _ _ _+r*(T b*(t'*Y))) ≤ q*(K1+K2+r*V)*(W*C); rw [mul_assoc,mul_assoc q]; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
 rw [mul_add,add_mul]; apply add_le_add _ he; rw [add_mul]; unfold taxH; split_ifs with g
 · rw [show composeCost _ _ _= K1*C from (show composeCost P.order (2*(C+C)*θ^2) 1=_ by unfold K1 composeCost; ring)]
   have hv:T b≤ W:=rent_up (by linarith : b ≤4*b) _; have hg:0≤ W:= (rent_pos ..).le; unfold K2; nlinarith [mul_le_mul_of_nonneg_right hv (mul_nonneg hk u), mul_nonneg (mul_nonneg (Real.exp_pos (-b*P.B)).le v') (mul_nonneg hg u)]
 have hv: T b*(composeCost P.order C (riseH P S.card)+C) ≤ T b*(V*(T b*C)):= mul_le_mul_of_nonneg_left ((add_le_add_left (le_mul_of_one_le_left hw ht) C).trans x) (rent_pos ..).le -- add_le_add orientation tune
 apply hv.trans; refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hk (mul_nonneg (rent_pos ..).le u))); have hh: T b*T b ≤ Real.exp (-b*P.B)* W:=by
    unfold W T rent; simp only [←Real.exp_add]; apply Real.exp_monotone; have ht:(P.B:ℝ)≤ S.card:= Nat.cast_le.mpr (le_of_lt (not_le.mp g)); nlinarith [mul_nonneg f.le (Nat.cast_nonneg (α:=ℝ) S.card)]
 have hy:=mul_le_mul_of_nonneg_right hh (mul_nonneg v' u); unfold K2; linarith
end YM.CF.Chaff.FullEvenStartup


-- Adapted original Chaff/Moon.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) (t:Grove (terr _) S)
variable {r Y V x μ b θ C' ρ:ℝ} {M:ℕ}
abbrev neatP(P:BudgetPoint)(x:Scree.Hub N):Scree.Hub N:=⟨(x.val.1,taleX P x.val.2),halo_subset _ _ x.property⟩ -- tune
local notation "Y'"=> (pulseQ p R D P S)
variable (N':Nice n P e K C' θ)(k':1≤H) (Yf:0≤Y)(W0:0≤μ)(X0:0≤r)(p':r≤1)(L:Y* H⁻¹ ≤ r * μ)(q:μ * mealz ≤ b)(T: 4*P.B < (Domain m B).val)
include A pH v l h N' k' Yf W0 X0 p' L q T y
lemma Burn_p : EvenPressB P (n:=Λ) (neatP P ⟨(o,S),y⟩) Y' Y (cliff (m:=m) (B:=B) P b C θ μ r S):=by
 have hp0:0<H:=zero_lt_one.trans_le k'
 by_cases k:C=0
 · have he:D=0:=funext fun i=>by
    apply Ione.pimp_Q; intro j; change crumb (D i).val j=crumb (0:FC _) j; have hv:=floorQ h N'.κ i j k'; rw [k,mul_zero] at hv; change crumb _ _=0; exact norm_le_zero_iff.mp hv
   rw [he, k, show pulseQ p R (0:Briar m B e→Cipher Λ) P S=0 from ?_,show cliff (m:=m) P b 0 θ μ r S=0 from ?_]; exact EvenPressB.ofNeutral (Vale.rinse ..); swap
   · funext i; unfold pulseQ; by_cases p:i∈{U|pingS P.threshold (sailX P S) U}; rw [Set.indicator_of_mem p]; apply Subtype.ext; change (0:FC _)- (Pastry.pane (0:Dough (Dwell Λ)) • 1)=0; rw [show Pastry.pane (0:Dough (Dwell Λ))=(0:ℂ) from rfl,zero_smul,sub_zero]; exact Set.indicator_of_notMem p _ -- tune cases
   unfold cliff taxH; split<;> simp [composeCost]
 have hu:=h.grove k; let Z:=levyP m B P S C H θ
 refine ⟨currentX p h A pH v l N'.inflow,fun X=> (φs_b p h A pH v l X).lift ?_,pulse_m p h A pH v l, φs_g p h A pH v l,⟨Z,levy_pos P S h.pos hp0 _,fun U hx X=>?_,shootB S Yf hp0 μ W0 X0 p' L h.pos 0 b θ q o y hu⟩⟩
 · intro i u; exact mem_filter.mpr ⟨mem_univ _,halo_subset _ _ (mem_filter.mp u|>.2)⟩
 let x':= RG.increment U; change Signs _ o _ (Z X); let Z' := Y'; have hQ:=N'.orderX; have hy:= Vow.grow_b (arms_e S) (show pingS P.threshold (taleX P S) U from hx)
 unfold Z levyP; split_ifs with u eA
 · rw [u]; unfold taxH; split_ifs with kL
   · obtain ⟨d,hD,hB⟩:=N'.test; obtain ⟨j,r,jQ,rQ,w1,k',J⟩:= N'.arcs; obtain ⟨g,hG,gK,h0,W⟩:=N'.guardP; rw [w1,hQ]; rw [w1] at h0; exact scent_C p h A pH v l o y hu N'.purse hD hB hQ k' rQ J N'.knot hp0 hG gK (W m B) h0 U hy kL T
   have ht:= expense p h A pH v l o y hu hQ U hy N'.knot N'.κ k' ∅; simpa only [←hQ,↓reduceIte,card_empty,pow_zero,one_mul] using ht
 · have ht:= expense p h A pH v l o y hu hQ U hy N'.knot N'.κ k' X; simpa only [←hQ,if_neg u,add_zero,buyT] using ht
 apply Prism.mint (A:=fun _=> (0:ℂ)) _ _; · exact Prism.hail (show ‖(0:ℂ)‖ ≤ 0 from norm_zero.le)
 exact Eventually.of_forall fun i=> Eq.symm ((φs_b p h A pH v l (x' i)).door (fun v=> eA (mem_powerset.mp (mem_filter.mp v).1))) -- namespace n implicit tune
end YM.CF.Chaff.FullEvenStartup


-- Adapted original Chaff/Night.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) (t:Grove (terr _) S)
variable {r Y V x μ b θ C' ρ:ℝ} {M:ℕ}
open Gloss Maize Ione Salt Hive Vow
private lemma Λpane (f:Sweep N)(x:Cipher N): Pastry.pane (Ione.suit_Y f x)=payZ f (Pastry.pane x):=by
 let r:= detX f.s; let b:= f.charge; let S:= Levier.spinU b f.s; let W:= prepU (castX f) S (xtra b) N; let V:= Scree.spice W r
 let L:Dough (LeanV (Single N)):= ⟨windX (b.xor r) x.val,Wtrans _ (fineShape x)⟩; change Pastry.pane (Pastry.fold V L)=_; rw [center_b]
 change crumb (windX (b.xor r) x.val) ∅=cSignX (b.xor r) (Pastry.pane x); cases b.xor r <;> rfl
lemma waxK(f: Era m) : shotV f (floorP m B p)=floorP m B p:=by apply Subtype.ext; change flashA _ (1:Pane Λ)=1; rw [revoke]; funext i; simp [Lattice.pull,Step.read] -- tune
variable (f: Era m)
local notation "sZ"=> netB m B f
lemma levelD (U:Briar m B e)(V:Pane Λ)(g:Agrees S U.val V): Agrees (linkQ f S) (shotV f U).val (flashA sZ V):=by apply Skye.flashD; rwa [show (linkQ f S).map _=S by ext; simp [linkQ,actS]] -- meta
variable {Y':Briar m B e→Cipher (CSide m B)} {M':ℝ}
include v A l pH h
lemma spoke_F (k:InscribedFull K e n (linkQ f S) H Y' M') (g:∀ i, Y' (shotV f i)= suit_Y sZ (D i))(U:Pane Λ): pulseQ p R Y' P (linkQ f S) (flashA sZ U)=suit_Y sZ (pulseQ p R D P S U):=by
 have he: pingS P.threshold (sailX P (linkQ f S)) (flashA sZ U) ↔ pingS P.threshold (sailX P S) U:=by rw [show sailX P (linkQ f S)= _ from walkA sZ S (2*P.B)]; exact Salt.glowA P.threshold (sailX P S) sZ U
 by_cases u:pingS P.threshold (sailX P S) U; swap; · unfold pulseQ; rw [Set.indicator_of_notMem (show U∉_ from u), Set.indicator_of_notMem (show flashA sZ U∉_ from mt he.mp u)]; exact Eq.symm (map_zero _)
 let y:=Classical.arbitrary (Ids Λ); let V:Briar m B e:=⟨R (U,y),(A.paid _).shrink v.le⟩; have hL: Agrees S V.val U:= fare_H A pH l S U u y; have hQ:=levelD f V U hL
 rw [base_P (y:=shotV f V) p k A pH v l _ (he.mpr u) (fun i p q=>(hQ i p q).symm), base_P (y:=V) p h A pH v l U u (fun i p q=>(hL i p q).symm), g,map_sub, show Y' (floorP _ _ _)= _ from waxK p f ▸ g (floorP m B p),Λpane sZ]
 apply congrArg; apply Subtype.ext; change _ = sings _ _ _; rw [singT]; change _= twist _ (windX _ ((_:ℂ) • (1: FC _))); rw [win_c, twist_scalar,win_i,map_one]; rfl -- tune
omit v A l pH h
-- salad
abbrev δWeight(n:Side)(i:Scree.Hub n):ℝ:= (i.val.2.card:ℝ)⁻¹
def itemsF(p:0≤e)(R:Scree.Loom Λ)(F:Oil (e:=e) m B)(P:BudgetPoint)(i:Scree.Hub Λ): InkD Λ:= δWeight Λ i • pulseQ p R (F i.val.2) P i.val.2
def MarkF(p:0≤e)(R:Scree.Loom Λ)(F:Oil (e:=e) m B)(P:BudgetPoint): RegBudget Λ:= Larch.sunY univ (neatP P) (itemsF p R F P)
include v A l pH
lemma spark_D(i:Scree.Hub Λ)(F:Oil (e:=e) m B)(u:∀ x, F (linkQ f i.val.2) (shotV f x)=suit_Y sZ (F i.val.2 x))(w:Stamp m B→ℝ)(U:Pane Λ)(k:∀ i:Stamp m B,InscribedFull K e n i H (F i) (w i)): itemsF p R F P (moveHub sZ i) (flashA sZ U)=suit_Y sZ (itemsF p R F P i U):=by
 change δWeight _ _ • _=suit_Y _ (δWeight _ _ • _); rw [map_smul,←spoke_F p (k _) A pH v l f (k _) u U, show δWeight Λ (moveHub sZ i)=δWeight Λ i from (by unfold δWeight moveHub; simp)]; rfl
abbrev MotionY(F:Oil (e:=e) m B):Prop:=∀ (f: Era m) (S:Stamp m B) (x:Briar m B e),F (linkQ f S) (shotV f x)= suit_Y (netB m B f) (F S x)
lemma star_M (F:Oil (e:=e) m B)(k:MotionY F)(w:Stamp m B→ℝ) (t:∀ i:Stamp m B,InscribedFull K e n i H (F i) (w i))(U:Pane Λ)(i:Scree.Hub Λ): MarkF p R F P (moveHub sZ i) (flashA sZ U)= suit_Y sZ (MarkF p R F P i U):=by
 let e:=scope_q sZ; let W:=itemsF p R F P; unfold MarkF Larch.sunY; rw [Finset.sum_apply,Finset.sum_apply,sum_filter,sum_filter,map_sum]; conv_lhs => rw [←Equiv.sum_comp e]
 apply sum_congr rfl; intro j _; rw [show neatP P (e j)=e (neatP P j) from ?_]; · rw [show moveHub sZ i=e i from rfl]; simp only [Equiv.apply_eq_iff_eq]; split; exact spark_D p A pH v l f j F (k f j.val.2) _ U t; exact Eq.symm (map_zero _)
 exact Subtype.ext (Prod.ext rfl (walkA sZ j.val.2 _))
end YM.CF.Chaff.FullEvenStartup


-- Adapted original Chaff/Image.lean.
namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) (t:Grove (terr _) S)
variable {r Y V x μ b θ C' ρ:ℝ}
open Gloss Maize Ione Salt Hive Vow
section gen
variable {α:Type*}[DecidableEq α][Fintype α]
lemma sumH {Y:Type*}[AddCommMonoid Y](F:Scree.Hub N→Y): ∑ i:Scree.Hub N,F i=∑ S:Support (More N),∑ i:S,F ⟨(i.val,S),i.property⟩:=by
 let q(zi:Σ (S:Support (More N)), (S:Finset (Seat N))):Scree.Hub N:=⟨(zi.2.val,zi.1),zi.2.property⟩ -- tune
 let e:(Scree.Hub N)≃(Σ (S:Support (More N)), (S:Finset (Seat N))):={ toFun:=fun i=>⟨i.val.2,i.val.1,i.property⟩, invFun:=q,left_inv:=fun _=>rfl,right_inv:=fun i=>by rcases i with ⟨i,x⟩; rfl }
 rw [Finset.sum_sigma']; exact (Equiv.sum_comp e.symm F).symm -- tune
lemma drillL {I J:Type*}[Fintype I][Fintype J][LinearOrder J](F:I→ℂ): ∑ i,hollow (n:=J) (F i)=hollow (∑ i,F i):=by apply Subtype.ext; change (Dough J).val (∑ i:I,hollow (F i))= _; rw [map_sum]; exact (sum_smul ..).symm
private lemma fazo (w:Scree.Hub Λ): w.val.2= w.val.2:=rfl
end gen
variable {F:Oil (e:=e) m B}{w:Stamp m B→ℝ}
variable(t': ∀ i:Stamp m B,InscribedFull K e n i H (F i) (w i))(wC:∀ i,hitE (4*b) w i ≤ C)(hf: MotionY F)
include t' A pH v l hf
variable (M:Nice n P e K C' θ)(u:1 ≤ H)(u0:0 ≤Y)(u1:0≤r)(u2:r≤1)(u3:0 ≤ V)(u4:0≤ μ)(u5:μ*mealz≤ b)(u6:Y*H⁻¹≤r*μ)(T':∀ (n:ℕ)(C:ℝ),0 ≤ C → payP P n*(composeCost P.order C (riseH P n))+C ≤ V*(Real.exp (b*n)*C))(bq:0<b)(y0:4*P.B<(Domain m B).val)(hQ:2*P.supportExponent*(Fief.tileN 3)≤ b*(P.B:ℝ))
include M u u0 u1 u2 u3 u4 u5 u6 T' bq y0 hQ wC
local notation "Ψ"=>MarkF p R F P
local notation "Yq"=> HopeN P b V r θ
lemma hubCost : EvenIncX (fun i=> i∈ Set.range (netB m B)) (MarkF p R F P) P Y (HopeN P b V r θ*C):=by -- Prop lam T tune
 let T:=neatP (N:=Λ) P; let F':=itemsF p R F P; let w'(i:Scree.Hub Λ):= cliff (m:=m) P b (w i.val.2) θ μ r i.val.2; let v'(i:Scree.Hub Λ):= |δWeight Λ i| *w' i; have he(i:Scree.Hub Λ):EvenPressB P (T i) (F' i) Y (v' i):= Ione.EvenSource.scaleEven P (Burn_p p (t' _) A pH v l i.val.1 i.property M u u0 u4 u1 u2 u6 u5 y0) _
 refine ⟨(Larch.EvenSource.featEven _ _ _ _ _ _ (fun i _=>he i) ?_).weight,fun s z x hx X V=>?_⟩
 · intro i; change ∑ j:Scree.Hub Λ with (T j).val.1=i,P.mass (T j).val.2 (v' j)≤ _; rw [sum_filter,sumH]; apply le_trans _ (mul_le_mul_of_nonneg_left (wC i) (hope_ng u3 u1)); unfold hitE hit0; rw [sum_filter,mul_sum]; apply sum_le_sum; intro S _; change ∑ x:S, (if x.val=i then P.mass (taleX P S) (_ * cliff (m:=m) P b (w S) θ μ r S) else 0) ≤ _
   split_ifs with hv
   · let x:S:= ⟨i,hv⟩; rw [sum_eq_single x,if_pos (show x.val=i from rfl)]; swap; · intro q _ y; rw [if_neg]; exact fun v=> y (Subtype.ext v)
     swap; · simp
     have h:x.val∈ S:=hv; let U:=w S; by_cases z:w S=0; · refine le_of_eq ?_; unfold BudgetPoint.mass; rw [z]; simp only [cliff]; unfold composeCost taxH; split<;>simp [composeCost] -- tune
     apply le_trans _ (told_S (μ:=μ) S u3 (t' S).pos bq u1 ((t' S).grove z) (T' _ _ (t' S).pos) hQ); unfold BudgetPoint.mass; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; apply mul_le_of_le_one_left
     · unfold cliff; have hp:=P.threshold_pos; have hf:0 ≤ w S:= (t' S).pos; refine add_nonneg (ψtax _ _ hf _) ?_; unfold rent payP riseH composeCost; positivity
     have ht: (1:ℝ) ≤ S.card:= Nat.one_le_cast.mpr (card_pos.mpr ⟨_,h⟩); change |(S.card:ℝ)⁻¹| ≤1; rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ ht
   rw [sum_eq_zero,mul_zero]; intro x _; rw [if_neg (show x.val ≠ i from fun v=>hv (v ▸ x.property))]
 obtain ⟨i,e⟩:=z; subst s; rw [star_M p A pH v l i F hf _ t' V]; exact (Ione.tama _ x hx _).symm
omit M u u0 u1 u2 u3 u4 u5 u6 T' bq y0 hQ wC hf
include u
lemma κZ(g:1≤K): F ∅=0:=by
 have h:=t' ∅; have ht:w ∅=0:=by by_contra p; exact Finset.not_nonempty_empty (by exact Phase.populated (h.grove p))
 funext i; apply Ione.pimp_Q; intro j; have hh:= floorQ h g i j u; rw [ht,mul_zero] at hh; exact norm_le_zero_iff.mp hh
lemma φs_A {z:Briar m B e}(k:1≤K)(r:pingS P.threshold univ z.val)(W:Briar m B e→ Cipher Λ)(U:∀ i,W i=∑ j,F j i) :
 exponentL P Ψ z.val=W z - hollow (Pastry.pane (W (floorP m B p))):=by
 let M:=neatP (N:=Λ) P; let Z:=itemsF p R F P; have he(i:Scree.Hub Λ): numbE P.threshold i.val.2 (Ψ i) z.val= Ψ i z.val:= Set.indicator_of_mem (show z.val ∈ {U:Pane Λ|pingS P.threshold i.val.2 U} from grow_b (subset_univ _) r) _
 unfold exponentL; simp_rw [he]; change ∑ i:Scree.Hub Λ, (∑ j:Scree.Hub Λ with M j=i,Z j) z.val= _; simp_rw [Finset.sum_apply]; rw [sum_fiberwise_of_maps_to (g:=M) (s:=(univ:Finset (Scree.Hub Λ))) (t:=univ) _ (fun i=> Z i z.val)] -- tune
 swap; · simp
 rw [sumH,U,U (floorP ..),pane_f,← drillL,←sum_sub_distrib]; apply sum_congr rfl; intro V _; by_cases hV:V=∅ 
 · subst V; have hh:=κZ A pH v l t' u k; simp only [hh]; change ∑ x:(∅:Finset (Site ξ)),_=0-hollow (Pastry.pane 0); rw [show Pastry.pane (0:Cipher Λ)=0 from rfl,show hollow _=(0:Cipher Λ) from (by apply Subtype.ext; exact zero_smul ..),sub_zero];  simp
 have hp:0< V.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hV); simp_rw [Z,itemsF, Pi.smul_apply,δWeight]; rw [base_P p (t' V) A pH v l z.val (grow_b (subset_univ _) r) (fun _ _ _=>rfl),sum_const];  rw [card_univ,Fintype.card_coe,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
end YM.CF.Chaff.FullEvenStartup


namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Cube Lattice Tenant Gully Ave Scree Jet Phase Branch RG
variable {m B:Side}{e:ℝ}
lemma markF_original (p:0≤e)(R:Scree.Loom (CSide m B))
    (F:Oil (e:=e) m B)(P:BudgetPoint):
    YM.CF.Chaff.FullEvenStartup.MarkF p R F P = YM.CF.Chaff.MarkF p R F P:=rfl
end YM.CF.Chaff.FullEvenStartup

namespace YM.CF.Chaff.FullEvenStartup
open YM.CF.Chaff YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Finset Lattice MeasureTheory RG
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Classical Kronecker
open Pressure
open Cube Lat Tenant Tulip Gully Spire Scroll Scree Jet Ave Skye Gas Pastry Dial Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B N: Side}{a e K H C:ℝ}{n:ℕ}
local notation "Λ" => CSide m B
local notation "ξ"=> Domain m B
local notation "G"=>SU.group
open Phase Branch
variable {D:Ave.Briar m B e→ Scree.Cipher (CSide m B)}{S:Stamp m B}
variable (p:0≤e)(h:InscribedFull K e n S H D C)
local notation "Γ"=> tangD Λ
variable {s:ℝ}{R:Scree.Loom (CSide m B)}{P:BudgetPoint}{c:ℕ}(A:Roof (CSide m B) a s c R)(pH: P.threshold ≤ a)(v:s < e)(l:c≤P.B)
open MultiNext.SignedSource
variable (o:Seat (CSide m B))(y:o∈S) 
variable {r Y V x μ b θ C' ρ:ℝ}
open Gloss Maize Ione Salt Hive Vow
open Hom Vale Vale.Grace Kea Nova RP RP.Str Spark
open Wilson Precision Next.Free Gauge Paige Vault Brace
variable {L:Patch}{Z:Teller SU.group}{W:ChartRatio SU.group}{N0:Postal}(D':Grace Z L W){X:Grasp D'.U B e}{R':Scree.Loom (CSide m B)}{k:ℕ}{u:ℝ}

/-- New auxiliary native state, separately identified with the transformed
physical raw source. No false equality with untransformed heat FC. -/
structure FullLives (I:RegBudget Λ) (t v:ℝ)(P:BudgetPoint)
    (R:Loom Λ)(X:Grasp D'.U B e)(s':ℝ)(Ω:Briar m B e→Cipher Λ):Prop where
  weight: EvenIncX (LabelB m B) I P H v
  rest: ∃ q:0≤e, ∀ (β:ℝ)(i:Orbit Λ), Rue.FleetS P.threshold i.1 →
    denZ (fulvia I s' (Vale.launch D'.L β P Λ)) X R i =
      ((Nova.primal Z.top.clip ξ β P.threshold i.1:ℝ):ℂ) •
        setD X (polarU m B q i.1) (Ω (polarU m B q i.1))

variable (pX:X.roundZ ≤ Λ.val)(hy:Z.top.clip.direct≤1)
include A p v pH pX hy l
/-- Same actual regular source and exact FleetS density, with the true
full even exponent on both sides. -/
lemma livesFull (t:ℝ)(Ω:Briar m B e→Cipher Λ)
    (O:PlotFull K n H e Ω x b)(T':Opera P n e x H Y K b r)
    (y0:4*P.B<(Domain m B).val):
    ∃ s:ℝ, ∃ I:RegBudget Λ, FullLives (H:=Y) D' I t r P R X s Ω := by
  obtain ⟨F,w,u,g,V,hM⟩:=O.seed
  let T:=Pastry.pane (Ω (floorP m B p))
  have hv:T=(↑T.re:ℂ):=by
    refine Complex.ext rfl ?_
    change T.im=0
    unfold T
    rw [V,pane_f]
    simp_rw [Complex.im_sum]
    apply sum_eq_zero
    intro i _
    exact YM.CF.Chaff.rama hM ..
  obtain ⟨C',r',U,θ,b',μ,h1,h2,h3,h4,h5,h6,h7,h8,h9,p1,p2,p3,p4,p5⟩:=T'.costs
  let F':=MarkF p R F P
  have hr:=hubCost p A pH v l u (fun i=>p4.symm ▸ g i)
    hM h1 h2 h3 h4 h5 h6 h7 h8 h9 p1 p2 y0 p3
  have H':∀ z:Briar m B e,pingS P.threshold univ z.val→
      exponentL P F' z.val=Ω z-hollow (↑T.re):=by
    intro z s
    rw [←hv]
    exact φs_A p A pH v l u h2 h1.κ s Ω V
  let s':=T.re
  exact ⟨s',F',⟨p5.symm ▸ hr,p,fun β i v1=>
    dusk_m D' β A pH v pX hy p F' s' _ H' i v1⟩⟩

end YM.CF.Chaff.FullEvenStartup

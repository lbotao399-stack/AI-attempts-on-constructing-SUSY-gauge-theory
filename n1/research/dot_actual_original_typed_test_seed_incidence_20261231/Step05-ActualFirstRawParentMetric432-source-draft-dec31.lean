import Step05ActualFirstRawCompoundResidue432
import OriginalActualNativeInverseShell851

/-! Exact physical RAW torus metric relative to true compound
coarse parent distance, used by existing native inverse shell.
Actual raw anchor x and axis/color orientation inject, no
coarse fiber guessed. Native replay separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeInverseShell851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualFirstRawParentMetric432 (hL:0<L)(hNM:N.val=L*M.val)
    (i j:FineCol N):
    (nativeSupDist i.1.1 j.1.1:ℝ)≤
      2*(L:ℝ)*actualFirstCompoundColumnDist432 N M L cutN i j+2*(L:ℝ):=by
  let x:=i.1.1
  let y:=j.1.1
  let p:=compoundNativeParent N M L cutN x
  let q:=compoundNativeParent N M L cutN y
  let D:=nativeSupDist p q
  obtain ⟨z,hz,hbound⟩:=nativeSupSpec p q
  let u:=actualFirstRawCompoundResidue432 N L cutN x
  let v:=actualFirstRawCompoundResidue432 N L cutN y
  let w:Fin 4→ℤ:=fun a=>2*(L:ℤ)*z a+v a-u a
  have hw:∀a,|w a|≤(2*L*(D+1):ℕ):=by
    intro a
    have hu:=actualFirstRawCompoundResidueBound432 N L cutN hL x a
    have hv:=actualFirstRawCompoundResidueBound432 N L cutN hL y a
    have hZ:=abs_le.mp (hbound a)
    unfold w
    apply abs_le.mpr
    push_cast
    constructor <;> nlinarith
  have hshift:torusShift x w=y:=by
    funext a
    have hpq:=congrFun hz a
    change p a+(z a:ZMod M.val)=q a at hpq
    have hqInt:(((q a).val:ℤ):ZMod M.val)=
      ((((p a).val:ℤ)+z a:ℤ):ZMod M.val):=by
      simpa [Int.cast_add,ZMod.natCast_zmod_val] using hpq.symm
    obtain ⟨c,hc⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hqInt
    have hN2:(N*2).val=2*N.val:=by change N.val*2=2*N.val;omega
    have hNM':(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
    have hdiv:((N*2).val:ℤ)∣
      (2*(L:ℤ)*((q a).val:ℤ))-(2*(L:ℤ)*((p a).val:ℤ)+2*(L:ℤ)*z a):=by
      refine ⟨c,?_⟩
      rw [hN2]
      push_cast at *
      nlinarith [hc,hNM']
    have he:= (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (N*2).val).mpr hdiv
    change x a+(w a:ZMod (N*2).val)=y a
    rw [actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM x a,
      actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM y a]
    push_cast at he ⊢
    dsimp [w,u,v,p,q] at *
    rw [he]
    ring
  have hm:nativeSupDist x y≤2*L*(D+1):=by
    unfold nativeSupDist
    exact Nat.find_min' _ ⟨w,hshift,hw⟩
  change (nativeSupDist x y:ℝ)≤2*(L:ℝ)*(D:ℝ)+2*(L:ℝ)
  have hh:(nativeSupDist x y:ℝ)≤2*(L:ℝ)*((D:ℝ)+1):=by exact_mod_cast hm
  linarith

/-- Exact raw anchor and orientation used by the compiled
native shell theorem. Color has only three choices, embeds
in Fin4 without multiplying by number of windows. -/
def actualFirstRawColumnOrient432 (q:FineCol N):Fin 4×Fin 4:=
  (q.1.2,Fin.castLE (by decide : 3≤4) q.2)

theorem actualFirstRawColumnOrientInjective432:
    Function.Injective (fun q:FineCol N=>(q.1.1,actualFirstRawColumnOrient432 N q)):=by
  intro i j h
  rcases i with ⟨⟨x,a⟩,c⟩
  rcases j with ⟨⟨y,b⟩,d⟩
  simp only [actualFirstRawColumnOrient432,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,hc⟩:=h
  have he:c=d:=Fin.ext (congrArg Fin.val hc)
  subst d
  rfl

theorem actualFirstRawInverseShell432
    (hL:0<L)(hNM:N.val=L*M.val)(a:ℝ)(ha:0<a)(i:FineCol N):
    ∑j:FineCol N,Real.exp (-a*actualFirstCompoundColumnDist432 N M L cutN i j)≤
      Real.exp (a*(2*(L:ℝ))/(2*(L:ℝ)))*nativeShellConstant (a/(2*(L:ℝ))):=
  actualNativeMetricShell (fun q:FineCol N=>q.1.1) (actualFirstRawColumnOrient432 N)
    (actualFirstRawColumnOrientInjective432 N) (actualFirstCompoundColumnDist432 N M L cutN)
    a (2*(L:ℝ)) (2*(L:ℝ)) ha (by exact_mod_cast Nat.mul_pos (by decide : 0<2) hL)
    (actualFirstRawParentMetric432 N M L cutN hL hNM) i

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawInverseShell432

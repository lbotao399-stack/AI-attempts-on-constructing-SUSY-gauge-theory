import ActualPortHeatPairProjectionAction432
/-! The literal rank-two quaternionic pair projector: star projection,
trace2, exact antiunitary intertwining and orthogonal cross products.
Every premise is supplied by the true paired Hermitian roster. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatPairProjectionHermitian432(u v:n→ℂ):
    IsSelfAdjoint (actualPortHeatPairProjection432 u v):=by
  change star (actualPortHeatPairProjection432 u v)=_
  ext i j
  simp only [Matrix.star_apply,actualPortHeatPairProjection432,star_add,star_mul,star_star]

theorem actualPortHeatPairProjectionIdempotent432(u v:n→ℂ)
    (hu:dotProduct (fun i=>star (u i)) u=1)
    (hv:dotProduct (fun i=>star (v i)) v=1)
    (hUV:dotProduct (fun i=>star (u i)) v=0)
    (hVU:dotProduct (fun i=>star (v i)) u=0):
    IsStarProjection (actualPortHeatPairProjection432 u v):=by
  let P:=actualPortHeatPairProjection432 u v
  obtain ⟨hPu,hPv⟩:=actualPortHeatPairProjectionUnit432 u v hu hv hUV hVU
  constructor
  · change P*P=P
    have h:∀x:n→ℂ,(P*P)*ᵥ x=P *ᵥ x:=by
      intro x
      have hA: P *ᵥ x = (dotProduct (fun i=>star (u i)) x) • u+
        (dotProduct (fun i=>star (v i)) x) • v:=
        actualPortHeatPairProjectionAction432 u v x
      calc
        _= P *ᵥ (P *ᵥ x):=by rw [Matrix.mulVec_mulVec]
        _= P *ᵥ ((dotProduct (fun i=>star (u i)) x) • u+
            (dotProduct (fun i=>star (v i)) x) • v):=congrArg (fun z=>P *ᵥ z) hA
        _= (dotProduct (fun i=>star (u i)) x) • u+
            (dotProduct (fun i=>star (v i)) x) • v:=by
          rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hPu,hPv]
        _=P *ᵥ x:=hA.symm
    ext i j
    simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i
  · exact actualPortHeatPairProjectionHermitian432 u v

theorem actualPortHeatPairProjectionTrace432(u v:n→ℂ)
    (hu:dotProduct (fun i=>star (u i)) u=1)
    (hv:dotProduct (fun i=>star (v i)) v=1):
    trace (actualPortHeatPairProjection432 u v)=2:=by
  change (∑i, (u i*star (u i)+v i*star (v i)))=2
  rw [Finset.sum_add_distrib]
  rw [show (∑i,u i*star (u i))=dotProduct (fun i=>star (u i)) u by
    unfold dotProduct;apply sum_congr rfl;intro i hi;ring,
    show (∑i,v i*star (v i))=dotProduct (fun i=>star (v i)) v by
      unfold dotProduct;apply sum_congr rfl;intro i hi;ring,hu,hv]
  norm_num

theorem actualPortHeatPairProjectionRightForm432(J:Op n)(hr:cc J=J)
    (hsk:Jᵀ= -J)(hJ:J*J= -1)(u v:n→ℂ)(hv:v= -actualPortPairConjVector432 J u):
    actualPortHeatPairProjection432 u v*J= fun i j=>u i*v j-v i*u j:=by
  have hu:J *ᵥ (fun i=>star (u i))= -v:=by rw [hv];simp [actualPortPairConjVector432]
  have hV:J *ᵥ (fun i=>star (v i))=u:=by
    have h:=actualPortPairConjSquare432 J hr hJ u
    unfold actualPortPairConjVector432 at h
    rw [hv]
    unfold actualPortPairConjVector432
    simp only [Pi.neg_apply,star_neg]
    change J *ᵥ (-(fun i=>star ((J *ᵥ (fun k=>star (u k))) i)))=u
    rw [Matrix.mulVec_neg,h,neg_neg]
  ext i j
  simp only [Matrix.mul_apply,actualPortHeatPairProjection432,add_mul,Finset.sum_add_distrib]
  have hx:∑k, u i*star (u k)*J k j= u i*(-(J *ᵥ (fun k=>star (u k))) j):=by
    calc
      _=u i*(∑k,star (u k)*J k j):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _=_:=by
        congr 1
        unfold Matrix.mulVec dotProduct
        rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        have h:=congrFun (congrFun hsk j) k
        change J k j= -J j k at h
        rw [h]
        ring
  have hy:∑k,v i*star (v k)*J k j= v i*(-(J *ᵥ (fun k=>star (v k))) j):=by
    calc
      _=v i*(∑k,star (v k)*J k j):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _=_:=by
        congr 1
        unfold Matrix.mulVec dotProduct
        rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        have h:=congrFun (congrFun hsk j) k
        change J k j= -J j k at h
        rw [h]
        ring
  rw [hx,hy,hu,hV,Pi.neg_apply,neg_neg]
  ring

theorem actualPortHeatPairProjectionIntertwine432(J:Op n)(hr:cc J=J)
    (hsk:Jᵀ= -J)(hJ:J*J= -1)(u v:n→ℂ)(hv:v= -actualPortPairConjVector432 J u):
    actualPortHeatPairProjection432 u v*J=J*cc (actualPortHeatPairProjection432 u v):=by
  have h:=congrArg cc (actualPortHeatPairProjectionForm432 J hr hJ u v hv)
  rw [cc_mul,hr] at h
  rw [actualPortHeatPairProjectionRightForm432 J hr hsk hJ u v hv,h]
  ext i j
  simp [cc,star_sub,star_mul] <;> ring
end
end Paper
#print axioms Paper.actualPortHeatPairProjectionIdempotent432
#print axioms Paper.actualPortHeatPairProjectionTrace432
#print axioms Paper.actualPortHeatPairProjectionRightForm432
#print axioms Paper.actualPortHeatPairProjectionIntertwine432

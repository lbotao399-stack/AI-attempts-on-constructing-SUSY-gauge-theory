import ActualSameTagFullRow
import ActualSameTagMassTemplate
set_option autoImplicit false
noncomputable section
namespace YM.CF.Tap.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn
variable {m:ℕ}{a:ℝ}{F:Cover→Pal}{W:Momentum→Pal}
lemma readRevTrans(h:RailP m F a)(r:Reads F W):
    Reads (revTrans F) (fun p=>(W (-p))ᵀ):=by
  refine ⟨(readsP (rail_revTrans h)).sumK,fun p hp i j=>?_⟩
  have hn:(-p)∈baseCube:=by
    obtain ⟨h1,h2⟩:=hp
    refine ⟨by simpa [physical,star_neg] using congrArg Neg.neg h1,fun i=>?_⟩
    simpa using h2 i
  rw [Matrix.transpose_apply,←r.readK (-p) hn j i]
  unfold Laurent.read
  rw [←(Equiv.neg Cover).tsum_eq]
  exact tsum_congr fun x=>by simp [revTrans,mode_opposite,mode_inverse]

lemma readRevConj(h:RailP m F a)(r:Reads F W):
    Reads (revConj F) (fun p=>(W (-p)).map star):=by
  refine ⟨(readsP (rail_revConj h)).sumK,fun p hp i j=>?_⟩
  have hn:(-p)∈baseCube:=by
    obtain ⟨h1,h2⟩:=hp
    refine ⟨by simpa [physical,star_neg] using congrArg Neg.neg h1,fun i=>?_⟩
    simpa using h2 i
  rw [Matrix.map_apply,←r.readK (-p) hn i j]
  unfold Laurent.read
  rw [map_tsum (starRingEnd ℂ)]
  · exact tsum_congr fun x=>by rw [map_mul,show star (mode (-p) x)=mode p x from by rw [Rush.mode_negate p hp.1,star_star]]; rfl
  · exact Summable.of_norm_bounded (h i j).falls.2.1
      (fun x=>by rw [norm_smul,Laurent.mode_real _ _ hn.1,one_mul])


lemma readProjectedSame(j:ℕ)(hj:1≤j)(M:Male)(b:Bool)
    (h:RailP m F a)(r:Reads F W):
    Reads (projectedSame j M b F) (cookedSame j M b W):=by
  obtain ⟨C,hC,hP⟩:=pawn_p j m hj (!b)
  let P:=Paw j M (!b)
  let Y(p:Momentum):Pal:=if !b then boot j M p else 1-boot j M p
  have hp:RailP m P C:=hP M
  have hY:Reads P Y:=hel_pawn j hj M (!b)
  cases b
  · have H:=reads_fold (foldYP (rail_revTrans hp) h) hp
      (reads_fold (rail_revTrans hp) h (readRevTrans hp hY) r) hY
    refine ⟨H.sumK,fun p hp i j=>?_⟩
    exact (H.readK p hp i j).trans (by simp [Y,cookedSame])
  · let Q:=revConj P
    have hQ:RailP m Q C:=rail_revConj hp
    have hZ:Reads Q (fun p=>(Y (-p)).map star):=readRevConj hp hY
    have H:=reads_fold (foldYP (rail_revTrans hQ) h) hQ
      (reads_fold (rail_revTrans hQ) h (readRevTrans hQ hZ) r) hZ
    refine ⟨H.sumK,fun p hp i j=>?_⟩
    have hn:(-p)∈baseCube:=by
      refine ⟨by simpa [physical,star_neg] using congrArg Neg.neg hp.1,fun i=>?_⟩
      simpa using hp.2 i
    have hstar(q:Momentum)(hq:q∈baseCube):star (boot j M q)=boot j M q:=by
      obtain ⟨_,hS⟩:=firm_bar j M.val M.property (base_subset_realCube zone_pos hq)
      rw [boot,op_star_kron,hS,star_one]
    have hleft:((Y (-(-p))).map star)ᵀ=1-boot j M p:=by
      rw [neg_neg]
      change star (1-boot j M p)=_
      rw [star_sub,star_one,hstar p hp]
    have hright:(Y (-p)).map star=(1-boot j M (-p))ᵀ:=by
      ext i j
      have he:=Matrix.ext_iff.mp (hstar (-p) hn) j i
      simp [Y,Matrix.star_apply] at he ⊢
      exact congrArg (fun z=>(if i=j then 1 else 0)-z) he
    exact (H.readK p hp i j).trans (by rw [hleft,hright]; rfl)
end YM.CF.Tap.Charged

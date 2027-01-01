import ActualOldPairedQuaternionicDetPhaseGerm432
import ActualCompressedOutputGraph432

/-! Actual old rectangular compressionLambda phase receiver.
The old physical transitionRow and paired domain columns e,
not author hard2 quotient. Real spin-blind actual AF/AG,
quaternionic B and paired section supply intertwining below.
Native source-only. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualStationaryRectangularRows948
noncomputable section
variable {F G J:Type}[Fintype F][DecidableEq F][Fintype G][DecidableEq G]
 [Fintype J][DecidableEq J]

theorem actualOldCompressionPairedIntertwine432
    (AF:Matrix J F ℂ)(B:Matrix F F ℂ)(AG:Matrix J G ℂ)
    (e:Matrix (F⊕G) J ℂ)(Js:Matrix (F⊕G) (F⊕G) ℂ)(Jp:Matrix J J ℂ)
    (hRow:transitionRow AF B AG*Js=Jp*((transitionRow AF B AG).map star))
    (hPair:e*Jp=Js*(e.map star)):
    (transitionRow AF B AG*e)*Jp=
      Jp*((transitionRow AF B AG*e).map star):=by
  calc
    _=transitionRow AF B AG*(e*Jp):=Matrix.mul_assoc _ _ _
    _=transitionRow AF B AG*(Js*(e.map star)):=by rw [hPair]
    _=(transitionRow AF B AG*Js)*(e.map star):=(Matrix.mul_assoc _ _ _).symm
    _=(Jp*((transitionRow AF B AG).map star))*(e.map star):=by rw [hRow]
    _=Jp*(((transitionRow AF B AG*e).map star)):=by
      rw [Matrix.mul_assoc,Matrix.map_mul]

theorem actualOldCompressionLambdaPairedReal432
    (AF:Matrix J F ℂ)(B:Matrix F F ℂ)(AG:Matrix J G ℂ)
    (e:Matrix (F⊕G) J ℂ)(Js:Matrix (F⊕G) (F⊕G) ℂ)(Jp:Matrix J J ℂ)
    (hJ:Jp.det≠0)
    (hRow:transitionRow AF B AG*Js=Jp*((transitionRow AF B AG).map star))
    (hPair:e*Jp=Js*(e.map star)):
    star (compressionLambda AF B AG e)=compressionLambda AF B AG e:=by
  exact actualOldPairedQuaternionicDetReal432 _ Jp hJ
    (actualOldCompressionPairedIntertwine432 AF B AG e Js Jp hRow hPair)

theorem actualOldCompressionLambdaPairedPositiveGerm432
    (AF:Matrix J F ℂ)(B:Matrix F F ℂ)(AG:Matrix J G ℂ)
    (e:Matrix (F⊕G) J ℂ)(Js:Matrix (F⊕G) (F⊕G) ℂ)(Jp:Matrix J J ℂ)
    (hJ:Jp.det≠0)
    (hRow:transitionRow AF B AG*Js=Jp*((transitionRow AF B AG).map star))
    (hPair:e*Jp=Js*(e.map star))
    (λ0:ℝ)(h0:0<λ0)(hnear:‖compressionLambda AF B AG e-(λ0:ℂ)‖<λ0):
    0<(compressionLambda AF B AG e).re∧compressionLambda AF B AG e=
      ((compressionLambda AF B AG e).re:ℂ):=by
  exact actualOldPairedQuaternionicDetPositiveGerm432 _ Jp hJ
    (actualOldCompressionPairedIntertwine432 AF B AG e Js Jp hRow hPair) λ0 h0 hnear

end
end Step17Source.Occupied.Marked

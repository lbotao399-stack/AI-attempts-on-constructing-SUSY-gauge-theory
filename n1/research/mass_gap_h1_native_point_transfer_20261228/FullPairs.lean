import D4Bridge.ParityCorners
import D4Bridge.PhysicalPair

/-! Split an actual compact measurement on the smooth domain into its four ordered parity components and sum the buffer identities before taking any norm. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {a w : V} {x y : Spatial}

theorem site_tags (C : MultipletChart Z F) (x : Spatial) (f : SpaceTest)
    (hf : HasCompactSupport ⇑f) (a : V) :
    siteInsertion C x f a =
      ((Z.fields.smear (C.label false a) f).placed physicalUnit x).act +
      ((Z.fields.smear (C.label true a) f).placed physicalUnit x).act := by
  have hs (p : Bool) : C.readTest p f a = (Z.fields.smear (C.label p a) f).act := C.sample f hf p a
  unfold siteInsertion
  rw [LinearMap.comp_apply,LinearMap.add_apply,hs,hs,map_add]
  rfl

theorem pair_tags (C : MultipletChart Z F) (x y : Spatial) (a w : V)
    (u v : J.resolution.smooth) (j : ℕ) :
    linearSpacetimePair C x y u v j a w =
      fourParts (fun p q => coreObservation C x y p q a w u v j) := by
  unfold linearSpacetimePair fourParts coreObservation
  split_ifs
  · simp only [insertedProduct,LinearMap.mk₂_apply,site_tags C _ _ (spacetimeBump_compact _),
      LinearMap.add_apply,map_add,Submodule.coe_add,inner_add_right]
    exact add_add_add_comm _ _ _ _
  simp

theorem chart_buffer (C : MultipletChart Z F) (h : x ≠ y) (a w : V) :
    bufferReading J (chartPair C x y a w)
      (fun u v j => linearSpacetimePair C x y (J.buffered u) (J.buffered v) j a w) := by
  have e : (fun u v j => linearSpacetimePair C x y (J.buffered u) (J.buffered v) j a w) =
      fourParts (parityEntry C x y a w) := by
    funext u v j
    exact pair_tags C x y a w _ _ _
  rw [e,parity_corners C h]
  have k := label_buffer C h a w
  exact ((k false false).plus (k false true)).plus ((k true false).plus (k true true))

#print axioms XuGap.NativeSchwartz.site_tags
#print axioms XuGap.NativeSchwartz.pair_tags
#print axioms XuGap.NativeSchwartz.chart_buffer
end XuGap.NativeSchwartz

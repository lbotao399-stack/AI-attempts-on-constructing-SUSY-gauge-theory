import XuGap.ActualU03SeedComponentOwner948

/-! Original K conflict uses X before enlarging; suppressed q retains
its actual fine site and projected read. Each declared flag has actual
nondefault fine face incidence. The final output flag roster is
physical, not inferred from fine/noise seed nonemptiness. -/
namespace XuGap.ActualU03KIncidenceQSuppression948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948 XuGap.ActualNativeRepairBadFacePrice948
open XuGap.ActualU03TypedSeedRoster948 XuGap.ActualU03SeedComponentOwner948
variable {L n:ℕ} [NeZero n] [NeZero (L*n)]
noncomputable section

structure IncomingKGeometry (L n:ℕ) where
  original : Finset (Site (L*n))
  assigned : Finset (Site (L*n))
  assigned_subset : assigned⊆original
  assigned_nonempty : assigned.Nonempty
  integration : Finset (Site n)
  original_read : original.image (physicalCell (L:=L) (n:=n))⊆integration

def qEligible {ι:Type*}(K:ι→IncomingKGeometry L n)(Ks:Finset ι)(x:Site (L*n)):Prop:=
  ∀ i∈Ks,x∉(K i).original

omit [NeZero n] [NeZero (L*n)] in theorem actual_q_suppressor_meets_read {ι:Type*}(K:ι→IncomingKGeometry L n)
    (Ks:Finset ι)(x:Site (L*n))(h:¬qEligible K Ks x)
    (Qread:Finset (Site n))(hread:physicalCell (L:=L) (n:=n) x∈Qread):
    ∃ i∈Ks,¬Disjoint Qread (K i).integration:=by
  classical
  unfold qEligible at h
  push_neg at h
  obtain ⟨i,hi,hx⟩:=h
  refine ⟨i,hi,?_⟩
  intro hd
  exact Finset.disjoint_left.mp hd hread ((K i).original_read (Finset.mem_image_of_mem _ hx))

theorem actual_K_incident_seed_owner (b:ℕ)(Sf:Finset (FlagFace (L*n)))
    (Sn:Finset (NoiseBond n))(Dout:Finset (Site n))(K:IncomingKGeometry L n)
    (hi:∀ x∈K.assigned,∃ p∈Sf,x∈flagVertices p):
    ∃ p:FlagFace (L*n),p∈Sf ∧ ¬Disjoint K.integration
      (ownerSupport b (seedComponent b (typedSeeds Sf Sn Dout) (Sum.inl p))) :=by
  classical
  obtain ⟨x,hx⟩:=K.assigned_nonempty
  obtain ⟨p,hp,hxp⟩:=hi x hx
  refine ⟨p,hp,?_⟩
  intro hd
  have hxk:physicalCell (L:=L) (n:=n) x∈K.integration:=
    K.original_read (Finset.mem_image_of_mem _ (K.assigned_subset hx))
  have hso:=actual_seed_site_in_halo b (Sum.inl p:TypedSeed L n)
    (physicalCell (L:=L) (n:=n) x) (fine_incidence_parent p x hxp)
  have hseed:=fine_seed_mem Sf Sn Dout p hp
  exact Finset.disjoint_left.mp hd hxk (actual_owner_contains_seed_halo b _ _ hseed hso)

theorem actual_output_flag_meets_owner (b:ℕ)(Sf:Finset (FlagFace (L*n)))
    (Sn:Finset (NoiseBond n))(Dout X:Finset (Site n))(x:Site n)
    (hd:x∈Dout)(hx:x∈X):
    ¬Disjoint X (ownerSupport b (seedComponent b (typedSeeds Sf Sn Dout)
      (Sum.inr (Sum.inr x)))):=by
  intro h
  have hh:=actual_output_site_in_halo (L:=L) b x
  exact Finset.disjoint_left.mp h hx
    (actual_owner_contains_seed_halo b _ _ (output_seed_mem Sf Sn Dout x hd) hh)

end
end XuGap.ActualU03KIncidenceQSuppression948
#print axioms XuGap.ActualU03KIncidenceQSuppression948.actual_q_suppressor_meets_read
#print axioms XuGap.ActualU03KIncidenceQSuppression948.actual_K_incident_seed_owner
#print axioms XuGap.ActualU03KIncidenceQSuppression948.actual_output_flag_meets_owner

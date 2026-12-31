# Erratum: packet128/129 original column transport is averaged, not per child

Original immutable source overlap_schedule_columns_dec26.md, blob 0af3494e8e99bbc22130965f8848da43fbe0af50, §3(4) and §4(6). The exact scope is stated in §3: “No claim is needed that a fixed individual child and another offset give the same matrix.” §4 immediately before equation (6) states: “With the average on the left of (4) acting on $\mathcal D_{s+1}$, its image is $\mathcal D_s\mathcal M_s$”. Equation (6) gives the matrix of that averaged map; the same source's inverse (7) contains M_{i,s}^{−4}. Original ScheduleProducts blob 6e9b4… §2(4) uses v_{s+1}^u=L^{-4}\mathcal M_s^{-1}(v_s^o−z_s^o) at each actual child. Its Exactness paragraph explicitly invokes the SUM of their images, not equality of individual child images.

The true premise on transported field coordinate w and actual periodic physical child fiber U_{s,o} is
  (1/|U_{s,o}|) Σ_{u∈U_{s,o}} T_u(D_{s+1}^u w)=D_s^o(M_s w).
The exact source cardinal |U|=L^4 is indeed proved strictly in v320 (centered parent+residue bijection, actual seam). Therefore
 Σ_u T_u(D_{s+1}^u[L^{-4} M_s^{-1}(v−z)])
   =L^{-4} Σ_u T_u(D_{s+1}^u M_s^{-1}(v−z))=D_s(v−z),
by linearity and the true averaged premise, then Q_s+D_s v=A_s−D_s z+D_s v yields original recurrence (5). No per-child equality needed.

Scope correction to packet128/129 (exact source bytes preserved):
- OriginalActualColumnCountertermReentry851.lean v314, SHA cc02bcb55e319e1d9db0e98236492a4f420055eaa9e261acc34eb7fd5e9e4469: actualColumnTransportSum / actualOriginalCountertermReentry explicitly assume hColumn: ∀u w,Tchild u(Dchild u w)=D(M w).
- OriginalActualPhysicalChildReentry851.lean v320, SHA9cb99323f1766a9129b1e8a025828af14b69e15c9c9ea42da3b11f82a3f8e7c3: actualCenteredDigitBijective, actualChildFiberOffsetBijective, actualChildFiberCard unaffected and strict. actualPhysicalChildColumnReentry has the same stronger per-child hColumn.
- OriginalActualPhysicalColumnHistory851.lean v321, SHA a3867bdf55f26884474b0b1b11dceaed44728e86885b9f77c9f4a81efc2dfb0b: actualPhysicalHistoryOneStep, actualPhysicalHistoryReentry also assume per-child hColumn inherited.
- Frozen strict bundle portable-actual-physical-child-reentry432 manifest 74b991ff17af34b856716d3e41a8f6715bf9d83bcbe6c0fea54ff1e579faa467; portable-actual-physical-column-history432 manifest 056f1b4fb9e00896dfd4348bfa3e1e962c87b184d134de2969d9d4377db6a549. All mathematical proofs remain valid under their stated stronger premise, and geometry exact. However the original source DOES NOT provide that stronger premise. Do not label those declarations native source applicability for actual original Columns without new per-child proof. An averaged-client replacement is being developed; original paper mathematical exactness is not in doubt from this correction. No score claim.

This erratum also covers the currently uncompiled native counterterm producer draft's per-child variant, but not the strict actual first selected physical activity integral v307/v311/v312, rare owner reserve v302/v303, or exact marked support/seed flag sources.

Independent Cold2 exact source review agrees: original mean identity and physical cardinal suffice; actual per-child premise is stronger. The averaged native variant is in progress. No prior strict proof invalidated under its own hypothesis.

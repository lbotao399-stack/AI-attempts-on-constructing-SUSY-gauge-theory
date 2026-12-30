# Exact varying-midpoint extension of actual #2089 operator kernel

Original pin 21aa7de783c808e53c3dddec4750dd5d67189279: Emission, Expansion, Drift, Scattering, PairedBlock, Flow, Kernel, ComplexKernel. Source-level mathematical extension; no original 4.19 replay claimed.

The hard-two fine-midpoint construction supplies at fixed shared fine boundary G separate half vectors v_x(l), v_y(l), actual coarse crossing color transport via common midpoint. The existing native packed uses a single constant v because original gauge-fixed crossing links are identity. For the paper's literal two-hop coarse links the precise extension is

  gramXY(i,j)=Σ_l s_l v_x(l,i) conj(v_y(l,j)),
  packedXY(H_x,H_y)=[[H_x,-gramXY],[-gramYX,-H_y]].

This is Hermitian because real s_l and gramYX=gramXY†. For paper all AP s_l=1, no magnetic inequality for doubled law assumed. Actual common midpoint color basis (one shared c per channel), normal spin projector and two half paths give exactly these two crossed blocks.

Using Emission.emit p v = Σ_i component(p,v_i) act p i, component(true,z)=z and component(false,z)=conj z, native emit_square literally extends to distinct vectors:
  both (emit p v_x) (emit p v_y) M
    =Σ_ij component(p,v_x i) component(!p,v_y j) (act p i M act (!p) j).
For p=true this equals Σ_ij v_x i conj(v_y j) (act true i M act false j). For p=false exchange i,j to obtain Σ_ij v_y i conj(v_x j) (act false j M act true i). The crucial reversal is that removal uses gramYX, not gramXY. With actual opposite-half CAR signs in Products.first_second and Products.second_first,
  Σ_ij (-gramXY_ij) (first true i * secondSide false j)(M)
    =Σ_l s_l both(emit true v_x(l),emit true v_y(l)) M,
  Σ_ij (-gramYX_ij) (secondSide true i * first false j)(M)
    =Σ_l s_l both(emit false v_x(l),emit false v_y(l)) M.
The first equality has sign -1 from i·i, second gets -1 from opposite ordering, as in original Expansion. Both blocks correct for distinct transported half fields including complex spin entries.

The two native diagonal resolved_left and resolved_right are unchanged. The latter discards only exact trace of H_y, which vanishes because actual Wilson half restriction has traceless on-site diagonal, even after unitary spin adaptation. Hence packedXY quantize action is
  many(H_x)M + M many(H_y) + Σ_{p,l} s_l both(emit p v_x(l), emit p v_y(l)) M.
At u≥0 set D_(p,l)(x)=sqrt(u) emit p(v_x(l)), A(x)=u many(H_x). Real sqrt²=u and H_y Hermitian imply exactly signed A D s x y, no scalar or determinant normalization. Native compare_exp in Scattering transfers whole physical packedXY exponential, not just first coefficient. Actual unchanged start_action/mass_action in Pairing produce U(x),L(x), optional ordered endwords multiply L(x) as in prior twoSides sign extension. Apply actual Flow.positive_flow for unsigned channels. This is source-level exact (all finite sums explicit) and supplies the varying-D generator bridge in proposed Step18 direct hard-two native reuse.

A literal prospective Lean patch defines gramXY and packedXY above, replaces Emission.emit_square arguments by (v w : Q→ℂ) and occurrences v j in right coefficient by w j. Proof identical to existing rw [both_apply,emit_star]; unfold emit; rw [Finset.sum_mul,Finset.sum_mul]; simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]; exact Finset.sum_congr ... [mul_comm ...] with w consistently retained. resolve_gramXY likewise uses (v w) and preserves three-index interchange. resolved_creationXY uses gramXY; resolved_removalXY uses gramYX. packedXY two Bool blocks then gives exact decompose and scatter equality with arbitrary x→J→Q→ℂ. Only original constant-vector assumptions relaxed to separated dependence, no new claim on physical Wilson geometry. Not yet compiled in 4.19.

Paper Step18: shared G conditional actual Haar factors W0(G) W+(x,G) W+(y,G), reflected gauge-invariant words, multiply L by W+ and integrate G once with nonnegative W0. This leaves each half operator and reflected conjugate on its own actual slab; no coarse shared midpoint gauge fixing or effective V weight substitution. Prior actual same-target heat/mass two-fit and fixed t then N→∞ then t→∞ still required. No exact finite overlap RP or new score.

B7 independent narrow ACCEPT at 17:02 UTC confirms the two distinct cross-Gram blocks and reversed removal sum, exact native CAR signs, trace cancellation, and actual fine shared-boundary conditioning. This is a mathematical source review, not 4.19 proof replay.

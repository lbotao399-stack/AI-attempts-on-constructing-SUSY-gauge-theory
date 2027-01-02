# Actual measured Gin: preserve curvature factors on the same numbered labels

The current master's `wGinEnvelope` is based on
`explicitIncomingGraphEntryEnvelopeJan02`, whose degree envelope
`actualExplicitDegreeEntryEnvelopeJan02` replaces every marked curvature
coordinate by 1. This is safe for finiteness but loses the factor required by
the small graph perturbation. The replacement in
`external_root_native/ActualMeasuredMarkedEntrySharpJan02.lean` preserves the
same actual label, reads, lift, and exponential weight exactly. It replaces
only the numerical coefficient price. Native elaboration is pending.

## Actual mark source, including winding

In `ActualExplicitCanonicalStationaryBankJan02`,
`actualAxialOccurrences` is the ordered concatenation of bubble swaps and
winding occurrences. For a bubble at prefix w and oriented unequal axes a,b,
the transport is exactly

    U(w) U(a,b,a^{-1},b^{-1}) U(w)^{-1}.

This holds by ordered route concatenation and inverse reversal, even across
periodic seams. The gauge loop itself is periodic, not a matter AP path.
The signed elementary square is a translate, orientation reversal, or
unitary conjugate of a positive plaquette. For the SU(2) operator chord
bound delta, its distance from the identity is thus at most delta. For
the actual Pauli curvature coordinate

    f_c(Q) = -1/2 Re tr(i sigma_c Q)

the trace of i sigma_c is zero and its operator norm is one. Hence
|f_c(Q)| <= (1/2) |tr(i sigma_c(Q-I))| <= ||Q-I||_op <= delta.
No smallness of the prefix length is needed. The all-z compatible physical
source must supply this genuine plaquette chord bound on every pulled
selected field; translations, sign reversals, and orientation transformations
preserve the same bound.

For a winding mark the exact `actualWindingOccurrences` uses an axis route
of signed length N. Its curvature may be order one even when every plaquette
is exactly the identity. Do not set it to zero or charge delta without
an exponential reserve. The old compact curvature theorem applies.

Thus for each actual mark occurrence q set b_q=delta if its actual
index is in the first (bubble) segment of the marked roster, else b_q=1.
This is the index test in the new source, not a path-length heuristic.
The numerical price on each actual degree k path p is

    (prod_q b_q) sum_colors sum_e |B(i,j,args(p),colors,c,e)|.

The finite color product and sum estimate is representation-independent;
the original AP factors have absolute value one and the actual endpoint
adjoint transport has entries bounded by one. The source's
`actualExplicitMeasuredSharpDegreeDomJan02` consumes precisely the above
bubble bound. The case delta=1 needs no special geometry; the global
compact theorem applies to every mark. For delta<1, the conditional
equation price=delta is exactly bubble membership.

## Fixed actual lower/stronger weight comparison

At common stride s, let d_p be the endpoint shortest route length plus
the summed marked-loop lengths, exactly the current path's weight argument.
Let n_b and n_w count its bubble and winding marks, so n_b+n_w=k. Then
d_p >= N n_w. For actual stronger measured rate a'>a,

    exp(a s d_p) delta^n_b
      <= exp(a' s d_p) delta^n_b exp(-(a'-a)s N n_w).

If exp(-(a'-a)s N)<=delta, this is at most delta^k times the *same
numbered label's* stronger-rate raw weight. If this finite-volume
inequality is not available, use the honest price
max(delta, exp(-(a'-a)sN))^k, not delta^k. The zero-chord limit at
fixed period permits nontrivial winding holonomy, so a uniform delta
factor as delta tends to zero is false without additional restrictions.
For the original RG sequence with delta of the actual weak-field scale,
the winding factor is paid by the stronger-rate finite-period delay.
This must be verified for the literal stage schedule rather than silently
assuming N grows.

The actual normalized graph average over t,h is a sum of distinct labels,
with factors 1/(card lattice * card H). The old
`actualExplicitGraphChannelEnvelopeDomJan02` transports any exact
degree-lift isomorphism through spin/reality/spatial push, adjoint and
entrywise modulus, preserving path-specific marks via its shape equivalence.
Use the new degree dominance in this existing chain, at the same
pulled field and cut. All factors retain their original weights. At
the old centered reindex in `explicitIncomingBank`, the same shape is
transported; no second AP sign and no extra lattice/384 factor.
The degree-1 and degree-2 result is bounded by
delta times the actual stronger raw degree-1 row/column price plus
delta^2 times the actual stronger raw degree-2 price (or the above
honest maximum if period delay not established). This comparison is
before summing over the actual marked labels. It does not change reads,
Used, graph, or matching.

Outstanding: derive the actual stronger-rate raw degree-1/2 bound from
the previous measured stationary emitter, before L, with the exact
lifted source. This step cannot be replaced by an arbitrary marked cap
or by a weighted bound on the absolute value of a periodic signed sum.
Then the same-label price supplies the current `wGinEnvelope` consumer.
No full all-role root, all-depth reset, mass gap, or score increase is
claimed here.

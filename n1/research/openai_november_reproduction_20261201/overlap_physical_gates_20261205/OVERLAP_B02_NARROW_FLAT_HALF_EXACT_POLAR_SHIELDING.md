# Narrow AP B02: exact flat-half shielding of all mixed overlap channels

A tempting negative B02 search is to pick a half field with an exact diagonal null and vary only the other half until the offdiagonal cut Haar entry becomes nonzero. In the genuine narrow \((1^3)\times T\) AP overlap, at \(r=\rho=1\), a broad version of this idea is **exactly ruled out** before the cut integrals. Flat-half forbidden primitive rows cannot be activated by arbitrary spatial Wilson interactions on the remaining half. This is a rigorous obstruction to the search strategy, not positivity of the nonlocalized complement.

## Pure operator support algebra

Let \(P,Q=1-P\) be the positive/nonflat and flat half projections, respectively, and \(X_0\) any unitary. Suppose \(X=X_0+Y\) with \(Y=PYP\). Define
\[
 J=QX_0^\dagger P,\qquad K=QX_0P,\qquad
 S=\operatorname{Ran}P+X_0^\dagger\operatorname{Ran}P
   =\operatorname{Ran}P\oplus\operatorname{Ran}J .
\]
The factor \(F=X_0^\dagger X=I+X_0^\dagger Y\) is block diagonal \(F|_S\oplus I|_{S^\perp}\): its perturbation has columns in \(P\subset S\) and rows in \(X_0^\dagger P\subset S\). Thus every bounded functional calculus of \(F^\dagger F\), and the partial polar \(\operatorname{pol}(F)\) in particular, have the same S/S-perp block separation. The partial polar is defined using zero on the kernel, independently of any gap assumption. Let \(U=\operatorname{pol}(X)=X_0\operatorname{pol}(F)\). Since \(X_0 S\subset X_0 P+P\), and
\(QX_0\operatorname{Ran}J\subset\operatorname{Ran}K\) by
\(QX_0QX_0^\dagger P=-QX_0P X_0^\dagger P\), one obtains
\[
 \operatorname{Ran}(QUP)\subset \operatorname{Ran}K,\qquad
 Q(U-X_0)Q
   =\Pi_{\operatorname{Ran}K}\,Q(U-X_0)Q\,\Pi_{\operatorname{Ran}J}.
\]
Similarly, since \(P U Q\) agrees with \(P X_0 Q\) on \(S^\perp\), its flat-side column dependence is supported on \(\operatorname{Ran}J\) (because \(P X_0 Q=J^\dagger\)). These statements use exact subspaces, not an expansion in \(Y\) or eigenvalue bounds. The operator \(U\) is a contraction and so is \(QUP\).

## Literal two-cut consequence on the narrow gauge lattice

At physical spatial width one and unit overlap height, put all spatial loops of the \(Q\) half to identity and keep every \(P\)-half spatial loop and **all** temporal links arbitrary. The massless kernel of the all-spatial-identity background is the unitary \(X_0=-P_{\gamma,-}T_U-P_{\gamma,+}T_U^\dagger\), with the original AP seam and independent noncommuting SU(2) temporal transports. The true spatial clover-free Wilson stencil then differs from this \(X_0\) by \(Y=PYP\): at width one all spatial covariant hops act on the same temporal site. The result therefore applies to the true massless \(D_{\rm ov}=\kappa(1+U)\); mixed blocks have no contact contribution from the identity. At each interface, \(\operatorname{Ran}K\) is exactly the single native outgoing rank-two spin boundary family (all colors) selected by the corresponding oriented temporal shift. \(\operatorname{Ran}J\) is the incoming family. At width one these projectors are literal temporal and chirality coordinate projectors, independent of the two temporal link values; color transport within an active family does not change the family. In the flat half bulk the same-half overlap block remains exactly free, with any correction restricted to the interface row/column strips above.

When one half has identity spatial loops, the fundamental Wilson time-space plaquettes across its boundary have half-traces independent of cut link values, since a cut link conjugates an identity or the opposite spatial loop. Consequently the crossing law conditioned on these two half fields is the **true simultaneous Haar product over both cut links**, up to the Wilson factor independent of those links. Exact vanishing outside the active chiral families therefore persists in the actual cut integral, not merely for a selected gauge representative. In a two-hole (or higher-hole) Pfaffian, shielding only eliminates contractions using an inactive flat-side mixed row; same-half pairings must still be checked. For the previously used same-chirality polarized local hole probes, such pairings vanish in the flat interior, but no generic vanishing of arbitrary full physical Gram entries is inferred.

The checker tests the corresponding exact mixed-row and same-half support for \(X(X^\dagger X)^k\) on integer AP temporal shifts with arbitrary real spin-mixing on-site terms in the nonflat half. It replays 36,288 structural exact checks (including a nonperturbative range of integer modifications). The operator proof gives the full polar limit and already includes singular kernels. This is a rigorous restriction on narrow negative-Gram searches, not a negative example, positivity guarantee for active channels, isotropic theorem, or score claim.
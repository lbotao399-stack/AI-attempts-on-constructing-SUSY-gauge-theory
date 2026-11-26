# Typed remote inverse reads: exact prefix and a quantitative tail

This is a sufficient graph-local matrix criterion and exact toy replay, not deployment on the interacting W5 law. It refines the [remote-read counterexample](hit_source_null_separator.md).

## Graph and support assumptions

Let \(M\) act on a finite orthogonal sum over verified vertex spaces, with an underlying graph including **every** possible nonzero block of \(M\) (including Gram-cell blocks). On a stated real or complex domain, suppose there is one scalar \(s>0\) for which \(R=I-M/s\) obeys a verified unweighted \(\ell^2\) norm \(\|R\|\le q<1\). A conservative way to get it on a common domain is \(\operatorname{Re}\langle v,Mv\rangle\ge g\|v\|^2,\ \|M\|\le K\), then \(s=K^2/g\) gives \(q\le\sqrt{1-g^2/K^2}\) by squaring \(\|Rv\|\). Bandedness alone does not imply this. A weighted result only transfers after proving appropriate operator and endpoint equivalences; a chart-specific bare q must not be treated as this global hypothesis automatically.

The support incidence is typed: each block \(M_{uv}\) must come with its full physical read set (link variables, orientation and inverse, cell transports, masks, etc.). For endpoint sets \(A,B\), \(P_A R^jP_B\) vanishes if \(j<d(A,B)\); otherwise it reads only supports of blocks on length-\(j\) walks between those sets. For a finite prefix \(s^{-1}\sum_{j=0}^{N}R^j\), the union of those block-read footprints, plus external endpoint transports, is a sound support. This is not merely the spatial support of the two endpoints. Fixed-label compatibility and restorations still need the original complete labels or an exact approved replacement gas identity.

## Resolvent and sensitivity inequalities

With \(G=M^{-1}\), the norm-convergent sum gives
\[
 \|P_A G P_B\|\le c q^{d(A,B)},\qquad c=\frac{1}{s(1-q)}.
\]
The remainder of the prefix is at most \(c q^{\max(N+1,d(A,B))}\) on that block. For a typed link mutation with no direct endpoint derivative and \(M'_e=P_E M'_eP_F\), use the exact \(\partial_eG=-GM'_eG\) to get
\[
 \|P_A(\partial_e G)P_B\|
 \le c^2\,\|M'_e\|q^{d(A,E)+d(F,B)} .
\]
For an undirected nearest-neighbor link separate its two ordered support blocks and add the two estimates; e.g. for \(A=B=\{0\}\) and \(e:3\leftrightarrow4\) on a chain one gets exponent \(3+4\) for each, not the weaker \(3+3\). If the link also feeds a Q/Gram cell, include all those typed blocks. If it feeds endpoint transports or an explicit contact, apply the product rule and price those extra terms separately. The resolved load cannot treat \(S_b\)'s tag prediction or Pfaffian weights as another sparse derivative of this same matrix unless shown by source.

An analogous finite-difference result follows from \(G_1-G_0=-G_1(M_1-M_0)G_0\) with each inverse certified on its own input (common graph and uniform bounds sufficient), without differentiability assumptions. This can be used to compare a truncated/read-frozen local surrogate to a full input, but masks/branching do not thereby become regular derivatives. For ordered marked responses one needs a valid complex collar for the same typed dependency/denominator and proper coefficient extraction, or the exact repeated product rule and prices. Infinite support tails may then be summed by an explicitly measured shell multiplicity and cover exponent as in `hit_separator_bridge.md`, **only** if priced for original complete labels. Operator decay by itself does not yield normalized law mixing, detector support, a signed restoration invoice, or a W5 Hit bound.

## Exact chain regression

Reuse the five-site chain and far bond perturbation \(1\mapsto2\) from `hit_source_null_separator.py`. The symmetric normalized adjacency gives \(\ell^2\) contractions \(q\le1/2\) (unit bonds) and \(q\le3/4\) (last bond 2) directly from maximum absolute row sums. Exact rational inverse entries satisfy the distance bound, and both remote derivatives of \(F=3-3G_{00}\) obey the sharper two-endpoint bound \(6c^2q^7\): measured \(|F'|\) values are \(1/25350,1/7803\) against bounds \(3/256,6561/8192\). This is rigorous but loose.

The endpoint prefix in both fields agrees through \(j=7\), for it takes at least eight steps to use the remote bond and return to site 0. At \(j=8\) the exact difference in \(R^j_{00}\) is \(3/65536\), then multiplied by \(1/s\) in the inverse. A support manifest declaring that remote read for the complete inverse, but not the genuine degree-7 finite prefix, separates exact locality from decaying influence correctly.

Replay `python3 hit_inverse_decay.py` (exact rational linear algebra and walk rows). No unstated applicability to actual cutoff-uniform interacting W5 matrices is asserted.

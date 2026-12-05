# B08.5: compact native index modes can have vanishing coarse capture

Take any pair of actual admitted AP histories agreeing outside a fixed finite patch \(S\). Use the original normal overlaps \(D_{\rm in},D_{\rm out}\) and the original coarse map \(Q_{\rm out}\) on the outgoing field. Suppose the first field is invertible and its actual inverse has the cubic kernel bound
\[
 \|D_{\rm in}^{-1}(x,y)\|\le C(1+d(x,y))^{-3}.
\]
This is a verified hypothesis on the flat AP chart and on the genuine sparse rough Coulomb charts, not on generic original thermal histories. It is the four-dimensional lattice torus distance with AP conventions. Both original donor gaps are fixed by admission.

The exact endpoint difference of the original overlaps factors as \(D_{\rm out}-D_{\rm in}=J K J\) with \(J(x)=e^{-c d(x,S)}\) and uniformly bounded \(K\), from the supported Wilson-donor difference and the original gapped endpoint sign resolvents. No interpolation through inadmissible fields is needed. For any \(u\in\ker D_{\rm out}\),
\[
 u=-D_{\rm in}^{-1} J K J u,\qquad
 \|u(x)\|\le C_S (1+d(x,S))^{-3}\|u\|.
\]
Indeed the source \(J K J u\) has uniformly bounded \(\ell^2\) norm after multiplying by \(e^{c' d(\cdot,S)}\), \(c'<c\). Convolution against the cubic kernel preserves its cubic spatial envelope by a near/far split (or \(1+d(x,S)\le(1+d(x,y))(1+d(y,S))\)). Hence \(\sum_x\|u(x)\|\le C_S N\|u\|\), summing the four-dimensional shells. The constant is independent of the number of outgoing zero slots; it is an operator estimate for the whole kernel.

A literal coarse row at physical depth \(b\asymp N\) is \(b^{-2}\) times the sitewise adjoint transports from the cell, with only fixed spin/color dimensions. Supports of the cells are disjoint. Their inner-product weights have operator norm bounded by this exact \(b^{-2}\), however rough the paths are. Summing their norms gives
\[
 \|Q_{\rm out}|_{\ker D_{\rm out}}\|
 \le C_S b^{-2}N = O_S(N^{-1}).
\]
In particular a realized compact nonzero index gives an actual original pivot \(g=b\sigma_{\min}(D_{\rm out}+\alpha Q_{\rm out}^\dagger Q_{\rm out})\le C_S/N\), by testing any unit outgoing zero vector. No hypothesis on the leakage of the actual high complement was needed.

Furthermore, for the true outgoing Schur \(L=D_E+\alpha U^\dagger M^{-1}U\) at fixed \(h>0\), \(K_0=\ker D_{\rm out}\subset E\) and
\(\|L|_{K_0}\|\le\alpha C_S/N\) since \(\|M^{-1}\|\le1\). Thus \(L\) has at least \(d_0=\dim_\mathbb C K_0\) singular values at most \(C_S/(bN)\), with all others bounded by \(m_h=(h+a)/b\). Canonical adjoint nonzero index implies \(d_0\ge4\). The cluster-only comparison of original bodies therefore has the actual pointwise obstruction
\[
 {p_{A_{\rm out}}\over p_{B_{h,{\rm out}}}}
 \le C_h\min(1,C_S/N)^{d_0/2}=O_{h,S}(N^{-2}) .
\]
Here \(p_{B_{h,{\rm out}}}>0\); if the original pivot has exact zeros its numerator is simply zero. The same paired-singular product after deflating one pair is bounded by \(C_h\min(1,C_S/N)^{(d_0-2)_+/2}\), with the hard/coarse prefactors unchanged. These are statements on the specified actual compact-implant/outside chart pairs, not a property of all charged sectors. On a rare chart they cannot determine original normalized pivot or filtered partition pressure.

This distinguishes two mechanisms: compact localized bare zeros need not be well captured by a spatially averaging coarse map, even though captured bare zeros are algebraically harmless. A proof of actual capture should not use a uniform all-admitted-field lower or assume that every charged-mode normalization follows from the hard donor gap.

## Sharper joint bare/capture comparison

The positive joint comparison \(T=|D_E|+\alpha U^\dagger U\) from the [companion joint-pressure note](B085_JOINT_NATIVE_BARE_CAPTURE_EXTERIOR_PRESSURE.md) strengthens the power, because the capture enters quadratically. Its Rayleigh quotient on the actual original \(K_0\) is at most \(C_S/(bN^2)\), so at least \(d_0\) of its singular eigenvalues are that small. The exterior-product estimate for \(L\) by \(T\) gives instead
\[
 {p_{A_{\rm out}}\over p_{B_{h,{\rm out}}}}\le C_{h,S}N^{-d_0},
 \qquad
 {p_{A_{\rm out}}/g\over p_{B_{h,{\rm out}}}}
 \le C_{h,S}N^{-(d_0-2)} .
\]
As above, the second statement uses the continuous nonnegative one-pair deflation when the original pivot is singular. These are density comparisons on the same compact-implant history, not estimates of its normalized frequency.

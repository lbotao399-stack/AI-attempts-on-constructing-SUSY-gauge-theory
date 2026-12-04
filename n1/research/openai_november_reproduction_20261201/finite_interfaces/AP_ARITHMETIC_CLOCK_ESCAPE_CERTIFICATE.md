# X4: arithmetic-clock reconstruction and an even-difference boundary certificate

Use the original normalized AP reflected amplitudes \(B_N(F)\), padded to a common finite support slab, at reference placement \(u\). For a finite family, denote by \(d\mu_N(\lambda)\) its positive matrix-valued spectral measure for the physical-time operator \(D=H_{\rm left}-H_{\rm right}\), and by \(K_N(t)=\int e^{-t\lambda}d\mu_N(\lambda)\) the corresponding exact physical real-time-shifted Euclidean Gram. Pair every test with its complete reversed coherent adjoint; physical detailed balance for arbitrary linear combinations gives \(d\mu_N(-v)=e^{-2h_Nv}d\mu_N^\sharp(v)\) for \(v>0\). Conjugation/transpose may be needed to write the mirrored matrices with complex linear conventions, and is immaterial if interpreted as quadratic forms \(F\mapsto\mu^\sharp_{F^\dagger}\). Assume \(h_N\to\infty\) in physical units, uniformly bounded mirror Gram, and finite limits of \(K_N(j\Delta_N)\) for all fixed nonnegative integers \(j\), on the **same** native cutoff/volume and renormalization sequence. Here \(\Delta_N\to\Delta>0\) is an integer multiple of the cutoff lattice time (same step for all \(j\)). Exact original positive transfer powers define interpolants; \(j\Delta_N\) is an actual physical clock for sufficiently large cutoff.

## A single physical clock grid determines all positive-time Gram data

Replace \(D\) by \(D_+=\max(D,0)\) only as an auxiliary estimate. The finite-cutoff difference in any quadratic Gram at \(t<h_N\) is bounded by \(t/[e(2h_N-t)]\) times the corresponding mirror Gram, since \((e^{tv}-1)e^{-2h_N v}\le tv e^{-(2h_N-t)v}\). Push forward the resulting PSD measure by \(x=e^{-\Delta_N D_+}\), to \([0,1]\). Its \(j\)th moment differs from \(K_N(j\Delta_N)\) by \(o(1)\) for every fixed \(j\), including exact agreement at \(j=0\). Compactness by the zeroth mass bound plus polynomial density identifies a unique weak PSD matrix measure \(M\) with the limiting grid moments. Equivalently apply the scalar argument on every test and polarize; the result is simultaneous on any prescribed finite test family.

For every \(t>0\), the positive-time limit is \(\int x^{t/\Delta}\,dM(x)\), including along nearest actual integer-time sites. Uniformity on compact \(0<t_*\le t\le t^*<\infty\) follows from uniform equicontinuity of the powers (uniform derivative in \(t\) since \(x^{t_*/(2\Delta)}|\log x|\) bounded), convergence of \(\Delta_N\) and uniform mirror control. The same proof works for complex \(t\) locally uniformly on \(\Re t>0\), if desired. Linear combinations pose no problem once all overlapping tests are padded to a common interval. No dense physical-time input or separate collar estimates are needed for these Gram translates. For a complete reconstructed hierarchy, one still needs coherent common grid limits for the whole chosen test algebra, the original support/composition rules and spatial covariance; this is not an existence theorem for actual critical SYM.

## Direct even-binomial certificate

For an integer \(k\ge1\) put
\[
 B_{k,N}=\sum_{j=0}^k(-1)^j\binom{k}{j}K_N(j\Delta_N)
        =\int (1-e^{-\Delta_N\lambda})^k\,d\mu_N(\lambda).
\]
When \(k\) is **even**, both signs of the gap contribute a nonnegative form. Therefore, without any sign subtraction or change of normalization,
\[
 \mu_N([L,\infty))\preceq
 \frac{B_{k,N}}{(1-e^{-\Delta_NL})^k}\qquad (L>0).
\]
For either parity the absolute contribution of the negative half-axis is bounded in quadratic form by \([k\Delta_N/(e(2h_N-k\Delta_N))]^k\) times the same original mirror norm, provided \(k\Delta_N<2h_N\). Indeed \((e^{\Delta_Nv}-1)^k e^{-2h_Nv}\le(\Delta_N v)^k e^{-(2h_N-k\Delta_N)v}\), whose supremum gives the stated quantity. Thus for fixed \(k\) the true finite-clock differences converge to \(\int(1-x)^k\,dM(x)\), a decreasing PSD family in \(k\), with limit \(M(\{0\})\). This matrix is exactly the discrepancy between the native boundary/zero-clock limit \(K(0)=M([0,1])\) and the right positive-time limit \(M((0,1])\). Equivalently it is mass escaping to \(+\infty\) in physical gap along the cutoffs. Vanishing of all its quadratic forms is equivalent to tightness of the physical positive gap on the sequence: the upper direction follows from the even certificate choosing \(k\) large and then \(L\) large, and the other follows by weak convergence/portmanteau on the compactified gap. With zero atom the clipped limiting multiplication semigroup on the kernel-generated sector is strongly continuous at the cut; negative-gap control transfers the result back to the native trace. If the atom is nonzero one can remove it from this kernel model (only, with the zero-clock norm then reduced by that atom), not claim the original boundary prescription is continuous. On a scaling where the strict-strip screening estimate applies at each positive grid point, the canonical unit blade has native clock limits \(K(j\Delta)=0\) for \(j\ge1\) and \(K(0)=1\), hence all limiting binomial certificates equal 1.

## Optional finite-grid interpolation

For \(0<s=t/\Delta<1\) the \(k\)th Bernstein polynomial of \(x^s\) has exact coefficients given by the binomial law. If \(Y\sim{\rm Bin}(k,x)\), then \(p_k(x)=\mathbf E[(Y/k)^s]\le x^s\) by concavity, and
\[
 0\le x^s-p_k(x)\le \mathbf E|Y/k-x|^s\le(4k)^{-s/2}.
\]
Hence \(\int p_k\,dM\) and \(\int p_k\,dM+(4k)^{-s/2} K(0)\) give certified Loewner brackets computable from clocks \(j=0,\ldots,k\). The same holds at finite cutoff for the clipped data with the explicit mirror errors above; in final interval arithmetic propagate uncertainty of each measured clock. This interpolation estimates the actual time-shifted reflected Gram, not current, mass tuning or normalized low-band signal at the critical point.

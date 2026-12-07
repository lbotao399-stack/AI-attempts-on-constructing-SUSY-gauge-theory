# X3: polylogarithmic gauge-law drift on dense native separated slabs

Keep the original two admitted dense variable slabs and macroscopic identity spacers in AP time. All actual and isolated Wilson sign gaps and the literal positive mass \(m_0=c/N\) are as in the dense same-history work. The following bounds compare the genuine positive normalized joint Wilson–Pfaffian law to the exact isolated product on these charts, with *no* sparse row-norm condition. The statement is conditional on this geometry, not on its prevalence under the unrestricted law.

## A cutoff-independent amount of spectral analyticity gives polylog rank

First one can treat any pair of macroscopically separated thick vertex sets. Let \(H_0=\gamma_5D_0\) and \(z=\pm im/\sqrt{1-m^2}\) for \(|m-m_0|\le m_0/2\). For an integer k choose the one-dimensional cutoff \(\chi_k=\mathbf 1_{[-3/2,3/2]}*\nu_k^{*k}\), with \(\nu_k\) the normalized uniform density on \([-1/(2k),1/(2k)]\). It is between 0 and 1, one on \([-1,1]\), zero outside \([-2,2]\); its j-th weak derivative is bounded by \((2k)^j\) for \(j\le k\), by placing a measure derivative on each of j distinct boxes. Take the product cutoff in four coordinates scaled by d, extended periodically. Free \(R_0(p,z)=(H_0(p)-z)^{-1}\) is analytic in a complex coordinate disk of radius \(c|p|\) off its unique small pole if \(|p|\gtrsim 1/d\gg N^{-1}\), with norm at most \(C/|p|\) there. This follows by the gapped free Wilson sign symbol and free Dirac small-p inverse; away from a small ball use compactness. Cauchy therefore bounds its s-th coordinate derivative by \(C^{s+1}s!|p|^{-s-1}\). For \(k\ge5\),
\[
 \|\partial_\nu^k[(1-\chi_k(dp))R_0(p,z)]\|_{L^1}
 \le C^{k+1} k!d^{k-3}.
\]
For zero cutoff derivatives integrate \(|p|^{-k-1}\) outside radius \(c/d\). A j-th cutoff derivative is supported where \(|p|\asymp d^{-1}\) and costs \((2kd)^j\); summing uses \(\binom{k}{j}(k-j)!k^j=k!k^j/j!\), and \(\sum_j k^j/j!\le e^k\). Weak differentiation suffices for kth Fourier integration by parts. Off-diagonal AP image sum then bounds the removed hard operator by \(C N^4d^{-3}(Ckd/N)^k\) on the macroscopic cut, using the largest displacement coordinate for every image and integrability of the image tail. Set \(d=N/(A\log N)\), \(k=\lfloor cN/d\rfloor\) with c small fixed and choose A large for any requested inverse-power error. The hard error is then arbitrarily inverse power; the exact scalar soft multiplier has rank \(O(\log^4 N)\). Since it is real and between zero and one, the 00:42 two-copy Hermitian rank lift applies unchanged. This gives \(O_k(\log^4N)\) same-history fixed log-mass derivatives and \(O(\log^5 N)\) log-likelihood/relative-entropy bounds for the actual dense joint vs isolated product laws. The cutoff depends on N and k; no compact analytic cutoff is assumed.

## Sharper gauge likelihood for true time slabs: only three transverse soft dimensions

After the exponentially accurate bilateral localization of each actual isolated Wilson-sign change, the thickened slabs remain disjoint with two identity time buffers of length at least \(aN\). Their supports are contained in two ordered AP time intervals; all pairs across them have \(aN\le t-u\le(1-a)N\) after labeling. The free Hermitian resolvent can be Fourier transformed in the three periodic spatial directions q independently. In the normalized free convention,
\[
 H_0(q,p)^2=\tfrac12(1+W/\rho)I,\quad
 W=a(q)-\cos p,\quad
 a(q)=1+\sum_{i=1}^3(1-\cos q_i)-M,
\]
\[
 \rho^2=a(q)^2+1+\sum_i\sin^2q_i-2a(q)\cos p,\qquad
 R_0(q,p;z)=\frac{H_0(q,p)+z}{(1+W/\rho)/2-z^2}.
\]
Here \(M\in(0,2)\) fixed, including the canonical M=1. At small q and z the physical poles are \(p=\pm iE(q,z)\): squaring \((1-2z^2)\rho=-W\) gives a quadratic in \(u=\cos p\). At \(q=z=0\) the roots are \(+1,-1\), and the correct unsquared branch selects \(+1\) since W is negative there and positive at the other root. The root near +1 is simple as a root in u and satisfies
\[
 u_+(q,z)=1+\tfrac12\sum_i\sin^2 q_i-2M^2z^2+O((|q|+|z|)^4).
\]
For \(z=\pm i\mu\) on the above mass disk, \(\Re(\mu^2)\gtrsim N^{-2}\) and the principal solution \(E=\operatorname{arcosh}u_+\) has \(\Re E\ge c(|q|+N^{-1})\), \(|E|\le C(|q|+N^{-1})\). These choices are holomorphic in m on the disk. The pole residues are bounded uniformly: the numerator vanishes to order \(O(|q|+|z|)\) at small p and the p derivative of the denominator at the pole has magnitude comparable to \(|E|\). Choose a fixed small q-ball and then a fixed time strip above both corresponding pole heights and below the branch singularities; moving the contours upward/downward gives exponential-in-time remainder uniformly there. For q outside the small ball there is a fixed thinner analytic strip by compactness and the absence of additional real poles. Shrinking the initial small ball if necessary makes both uses of compactness uniform.

On multiplying the two infinite-time pole terms by the signed AP time images, the cross kernel on the ordered interval is exactly
\[
 \frac{A_+(q,z)e^{-E(t-u)}
              - A_-(q,z)e^{-E(N-t+u)}}{1+e^{-EN}}
\]
plus an exponentially small analytic remainder. The numerator signs simply encode the negative-wrap AP factor; \(A_\pm\) are the corresponding infinite-time residue matrices. The denominator is bounded away from zero by \(\Re E\gtrsim N^{-1}\). Both terms separate as one t function times one u function times a finite spin-color matrix; the reverse cross block has the same rank bound. For \(|q|>A\log N/N\), all cross entries in this spatial Fourier fiber are at most \(C e^{-cN|q|}\) (and all analytic remainders at most \(Ce^{-cN}\)). The temporal row-sum cost is at most \(CN\); the transverse Fourier transform is unitary and any further restriction inside the slabs is a contraction. Remove all these high-q cross terms and all exponential remainders, retaining only the forward/backward terms at \(|q|\le A\log N/N\). Thus the retained cross rank is \(r_\perp=O(\log^3 N)\), and discarded cross operator norm is arbitrarily inverse power for A large, uniformly on the mass disk. In particular no assumption of a small unmarked dense soft operator is made.

## Physical comparison and what transfers

Use the exact reduced determinant lemma with the localized slab perturbations, preserve the whole diagonal compressed resolvents, and insert the retained cross above. Original versus retained errors in determinant logs are arbitrarily inverse power since the exact reduced inverse is \(I-VK\), with K the compressed massive Hermitian resolvent, hence norm \(O(N)\); ambient rank costs at most \(O(N^4)\). The isolated reduced endpoint likewise has norm \(O(N)\) for its inverse. The determinant ratio and reciprocal for adding the remaining cross rank \(r_\perp\) are bounded by \((1+CN^2)^{r_\perp}\) (use the rank perturbation determinant in both directions). For true positive mass multiply the \(z=\pm i\mu\) determinants and take the physical Pfaffian normalization as in 00:42, including free add-back. The bare Wilson–Haar/collar chart normalization factorizes on the disjoint slabs. Therefore the exact normalized joint positive gauge law has log Radon–Nikodym difference from the isolated product at most \(C\log^4 N\) pointwise, and both relative entropies obey this same bound. This is sharper by a logarithm than the generic-set cutoff and beats every fixed power precision loss \(N^\epsilon\). Sufficiently strong isolated-law probability bounds of size \(\exp[-\omega(\log^4 N)]\) now transfer on the real physical joint law. For any bounded real observable with isolated sub-Gaussian moment parameter v, the entropy variational inequality also bounds its mean gauge-law drift by \(C\sqrt{v\log^4N}\) whenever the corresponding centered-mgf bound applies at the optimizing tilt. This consequence is conditional on such a product bound, not a proof of it for arbitrary mass marks.

The two-copy Hermitian comparison in the first part provides the same-history mass-insertion discrepancy \(O(\log^4 N)\). The time-pole retained rank depends on the spectral parameter and is not asserted to admit that stronger parameter-independent Hermitian lift. Alternatively its uniform complex relative determinant estimate and harmonic derivative control give the same \(O_k(\log^4 N)\) pointwise log-mass bound on this slab geometry. Neither proves unconditional gauge mixing, small signed odd marks, or an ambient gate. Keep the exact physical sources and the distinction between same-history error and law drift.


Recheck: at canonical M=1 and q=0, \(E=2\operatorname{arctanh} m\) exactly with positive real part on the stated mass disk. Uniform reduced inverses, actual signed AP images, and fixed-history (not gauge-integrated) holomorphic derivative bounds were checked separately. The normalized comparison assumes the actual two macroscopic spacers and exact factorization of the original local bare chart factors.
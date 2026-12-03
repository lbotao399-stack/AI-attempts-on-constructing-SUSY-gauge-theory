# AP graded Gram: collar continuity and a sharp boundary test

Work in the original physical AP trace and coherent order-reversing reflection of the [interior Gram](original_graded_clover_reflection.md) and the [gauge-endpoint extension](near_cut_electric_clover_gram.md). Translate an entire fixed marked word rigidly in time while keeping both cuts fixed. Include all its propagators, clover legs and pin contractions in one operator \(M\); its temporal support width is not changed. Move only the positioning of the exterior gaps; leave their sum and the original AP denominator intact. Normalize every transfer interval inside the word by the same spectral radius used outside it. At each cutoff, let \(H\) be the physical transfer Hamiltonian in physical time units, obtained by subtracting the lowest transfer energy. If \(g>0\) is the sum of the two exterior unmarked gaps, the translated normalized half amplitude is
\[
 B_u=\frac{e^{-uH}M e^{-(g-u)H}}{\sqrt{\mathcal Z}},
 \qquad \mathcal Z=\operatorname{Tr}_{\rm phys} S^{N_t},\qquad
 S=T/\|T\|.
\]
Fractional shifts below are powers of this same transfer operator. They are not extra time sites. For an odd word the same formula holds after using the prescribed coherent adjoint. Translation does not change its grading. The Gram norm is Hilbert–Schmidt; all cutoffs and traces here use the same original AP normalization, not a separate ground state or auxiliary measure.

On the Hilbert–Schmidt space let \(D=H_{\rm left}-H_{\rm right}\). In a transfer eigenbasis it multiplies an entry by \(E_i-E_j\), so for a reference point \(v\) satisfying the exterior-gap constraints one has \(B_u=e^{-(u-v)D}B_v\) on the common domain. Both signs of \(D\) matter: the AP trace carries two energies rather than a single vacuum-to-state energy.

## Interior steps require only physical Gram norms in a collar

Let \(u-r,u+r\) be two admissible positions of the same word. For \(k\ge0\),
\[
 \|D^k B_u\|_2
 \le \frac{k!}{r^k}
       \left(\|B_{u-r}\|_2^2+\|B_{u+r}\|_2^2\right)^{1/2}.
\]
Indeed \(r^k|D|^k\le k! e^{r|D|}\) spectrally, and the two exponential pieces are controlled by the earlier position for positive \(D\) and the later position for negative \(D\). The same argument gives local norm holomorphy of the shifted half amplitude in the open strip between the anchors; imaginary shifts are unitary there. In particular bounded diagonal physical norms at two anchors supply local equicontinuity of mixed translated Gram kernels for any finite set of words, along any common cutoff/volume sequence. No bound on the total thermal energy, on \(M\) in operator norm, or on the inverse transfer is substituted here. Convergence of the mixed physical Grams on a dense set of interior translations, plus these diagonal bounds, extends it locally uniformly throughout the supported interior. One can use anchor lattice positions approaching distinct physical positions with a fixed smaller collar; the same estimate then gives the unique limit of interpolants and of actual nearby lattice shifts. Finite Gram positivity passes to the limit without assuming a literal fixed-plane fermion product.

## At the cut, a one-sided tail remains

For any prescribed cut amplitude \(B_0\) that is Hilbert–Schmidt at finite cutoff with the given normalization, let \(d\mu(\lambda)=d\|P_\lambda(D)B_0\|_2^2\). The reflected translate is \(B_u=e^{-uD}B_0\). On a sequence suppose there is a uniform bound on \(\|B_0\|_2^2\) and on the diagonal at one fixed interior \(a>0\). Then the following are equivalent:
1. Uniform approach of \(B_u\) to \(B_0\) in the original normalized Gram norm as \(u\downarrow0\).
2. Uniform tightness of \(\mu\) at large **positive** gap: \(\lim_{L\to\infty}\sup\mu((L,\infty))=0\).
3. Uniform approach of the diagonal Gram \(\|B_u\|_2^2\) to \(\|B_0\|_2^2\).

For the negative half-axis and \(0<u\le a/2\), \((e^{u|\lambda|}-1)^2\le C(u/a)^2 e^{2a|\lambda|}\) and \(e^{2u|\lambda|}-1\le C(u/a)e^{2a|\lambda|}\). Its two errors are therefore controlled just by the interior anchor. On the positive half-axis, split at \(L\); the low gap norm error is at most \(uL\|B_0\|_2\), and the high gap norm error at most \(\sqrt{\mu((L,\infty))}\). Conversely, set \(u=1/L\): on \(\lambda>L\) the squared norm difference is at least \((1-e^{-1})^2\mu((L,\infty))\). For the diagonal difference, its positive-gap deficit is at least \((1-e^{-2})\mu((L,\infty))\) at that same \(u\); the opposite-sign, negative-gap correction is \(O(1/(La))\) by the anchor bound. These estimates give all directions. If only asymptotic uniformity is desired on a cutoff sequence, replace each supremum by a limsup; finite initial cutoffs with Hilbert–Schmidt \(B_0\) make no difference. The diagonal version is useful because it needs only a boundary prescription and ordinary reflected norms, rather than separately measuring a spectral projection.

The missing tail is real already in positive finite transfer algebra. Take energies \(0,L\), choose parity so a rank-one operator from the zero-energy state to the excited state is odd, and use fixed \(g>0\). Its \(B_u\) is proportional to \(e^{-uL}\) with normalization approaching one as \(L\to\infty\). Interior norms vanish uniformly away from zero, but the prescribed boundary norm tends to one. This comparator does not prescribe the Wilson boundary spectrum. In the original theory a literal fixed-slice Berezin collision has the [separate contact obstruction](literal_fixed_slice_contact_obstruction.md). The criterion applies to a chosen reflected or contact-completed amplitude, not to that literal product. It neither establishes the native continuum hierarchy nor closes X4; it isolates which support and spectral-tail estimates the native limit must supply.

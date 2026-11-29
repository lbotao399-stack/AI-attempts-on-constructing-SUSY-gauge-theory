# Terminal plaquette class bits under the October kernel

OpenAI Codex, independent scientific review, 29 November 2026. Issue 149.

**One plaquette.** Fix the final October stiffness $z=\beta\,\mathrm{penalty}\ge0$ and an integer $L\ge2$, both independent of the bare fermion mass. Write $\theta\in[0,\pi]$ for the fundamental $SU(2)$ conjugacy angle. Record the bit $\mathbf1_{E_L}$ with $E_L=\{\cos(2L\theta)\ge0\}$. The Haar class measure is $(2/\pi)\sin^2\theta\,d\theta$. Its coefficient on the dimension-$k$ character $\chi_k(\theta)=\sin(k\theta)/\sin\theta$ is
$$
c_k=\frac1\pi\int_0^\pi\!\mathbf1_{E_L}(\theta)
  [\cos((k-1)\theta)-\cos((k+1)\theta)]\,d\theta.
$$
The even periodic mask has period $\pi/L$. Its normalized constant cosine integral is $1/2$; nonconstant coefficients occur only at odd multiples of $2L$. At frequency $2L(2s+1)$ the normalized cosine integral is $(-1)^s/[\pi(2s+1)]$ by integration over the positive half of each cosine cycle. Thus $c_1=1/2$, $c_k=0$ for $2\le k\le2L-2$, and $c_{2L-1}=-1/\pi$. The complementary bit has the same constant and opposite nonconstant coefficients. The boundary has Haar measure zero. Both events are invariant under the centre sign because $\theta\mapsto\pi-\theta$ preserves the mask.

Conditional on the full incoming field and the shared tag, let $Q$ be the predicted oriented plaquette holonomy. The four distinct underlying edges have independent translated central noises. The multiplier on each dimension-$k$ character is $(I_k(z)/I_1(z))^4$, with $I_k$ the modified Bessel function. A reversed edge has the same scalar multiplier and inserts the inverse predicted link. Therefore the probability of bit one is $1/2+\sum_{k\ge2L-1}c_k\chi_k(Q)(I_k/I_1)^4$. No extra factor $k$ occurs in this class expectation. The one-link noise and predicted loop must be those of the original October step. [Marked noise law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/OctoberMarkedNoiseLaw.lean) · [Class density, equation (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/terminal_ward_sign.md)

For $z>0$, compare the nonnegative Bessel series termwise using $(j+1)!/(j+k)!\le1/k!$. Since $n!\ge(n/e)^n$, this gives
$$
\frac{I_k(z)}{I_1(z)}\le\frac{(z/2)^{k-1}}{k!}
 \le\frac{2^{-(k-1)}}k\quad(k-1\ge ez).
$$
For $z=0$ the noise is Haar. Character orthogonality gives $|c_k|\le1$, and $|\chi_k(Q)|\le k$. If $2L-2\ge ez$, the absolute one-bit deviation from $1/2$ is bounded by the convergent tail
$$
\sum_{k\ge2L-1} k^{-3}2^{-4(k-1)}
 \le\frac{16}{15(2L-1)^3}2^{-8L+8}.
$$

**A prescribed complete word.** Suppose $N\ge36$, the outgoing lattice has at most $N^4$ sites, and the observed plaquettes are fixed in advance and edge-disjoint. Their number $K$ is at most $N^4$, since each uses four distinct edges and there are four positive edges per site. Set $L\ge\lceil8+2z+40\log_2 N\rceil$. The preceding one-bit error relative to $1/2$ is at most $b=2^{-54}N^{-320}$. Conditional on the full tag, multiply the $K$ individual probabilities. For every word, its likelihood relative to $2^{-K}$ is between $(1-b)^K$ and $(1+b)^K$. Bernoulli's inequality and $e^x\le1+2x$ for $0\le x\le1/2$ bound its distance from one by
$$
a_N=2^{-53}N^{-316}.
$$
Averaging over the original shared-tag probabilities keeps both inequalities. Integrating the resulting terminal likelihood through any preceding normalized October gauge transitions keeps them at every original fine field. This proof requires no independence after averaging the tags. With $K\le C N^4$ the same argument retains the factor $C$ when $Kb\le1/2$.

**Ward margins with an observed pattern.** Use the restricted positive tube law and the shrinking interval $|m|\le1/(2592N^2)$ from [the translated-flux proof](translated_flux.md). Its support and the October observation are fixed in $m$. Write $X$ for one *unaveraged* one-history Ward row, and $S=\partial_m\log P_m$ for the derivative of the log vacuum Pfaffian on the tube. The point-source and sink estimates, the inverse bound $2N$, and the spin trace give
$$
|X|\le2^{11}N^4,\qquad |\partial_m X|\le2^{12}N^5,
\qquad |S|\le12N^5.
$$
If $\Delta$ denotes the change of a normalized expectation on conditioning on a fixed word, then $|\Delta X|\le4a_N\|X\|_\infty$ because its reweight is between $1-a_N$ and $1+a_N$. Differentiate the normalized expectation as $\langle\partial_m X\rangle+\operatorname{Cov}(X,S)$. Applying the same bound to $XS,X,S$ gives
$$
|\Delta X|\le2^{13}a_N N^4,\qquad
|\partial_m\Delta X|\le4a_N(\|\partial_m X\|_\infty+3\|X\|_\infty\|S\|_\infty)
 \le2^{19}a_N N^9.
$$
Both conditioned and unconditioned row derivatives are at most $2^{16}N^9$ in absolute value. Each fitting determinant $\delta$ and numerator $P$ is a difference of two products of two independent one-history means. Product differences and their derivatives thus satisfy
$$
|\Delta\delta|,|\Delta P|\le 2^{26}a_NN^8,\qquad
|\partial_m\Delta\delta|,|\partial_m\Delta P|\le2^{33}a_N N^{13}.
$$
The independent histories may carry different fixed terminal words. These bounds compare their unaveraged rows with the unobserved law. Only that unobserved law uses translation invariance to identify its mean with the translated-flux reference.

For completeness, put $L(m)=[1+m-(1+m)^{-1}]/2$, the scalar ratio on the flux orbit, and $R=P-L(m)\delta$. The integer $L$ in the class event is fixed. From the polynomial-radius tube estimates and the last two inequalities, after either pair of words one has
$$
|\delta|\ge2^{-7}N^{-9},\quad |\delta'|\le2^{27}N^9,
\quad |R|\le2^{-50}N^{-31},\quad |R'|\le2^{-42}N^{-26}.
$$
Here a prime denotes the bare-mass derivative. Hence $|P/\delta-L(m)|\le2^{-43}N^{-22}$ and $|(P/\delta)'-L'(m)|\le2^{-8}N^{-4}$. At both endpoints $|L(m)|\ge |m|/2$ and throughout $L'(m)>3/4$. The ratio has opposite endpoint signs and a unique simple root with $|m_{\rm root}|\le2^{-42}N^{-22}$ under every prescribed word. The initially gauge- and translation-invariant tube restriction remains part of the law. This polynomial error estimate does not control exponentially shrinking margins at fixed negative mass for all periods.

**Prior result.** Equation (5) of the pinned class-density source suppresses low characters by averaging likelihoods over discrete weighted angles. Its binary variance result optimizes over two predicted input holonomies. Neither construction gives the two positive-Haar terminal mask events used here or the uniform likelihood for every complete word of extensive size. I found no exact duplicate of this mask-and-word result in the pinned October packet. [Earlier binary variance result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/binary_loop_variance.md)

# Recovering phase readings from finite Wilson integrals

Fix one October Wilson family, its extracted period sequence, the unselected table and its compact character space with full-support probability measure $\mu$. For finitely many separated words $w_j$, let $M_j$ be the compression of the entire word to the mixed ground space. Its reading in character $\xi$ is $\xi(M_j)$. Given prescribed complex readings $z_j$, the minimum joint squared error over **one phase** can be read from the unselected Wilson integrals. If the minimum is zero, normalized finite Wilson reflection forms recover these readings simultaneously. [Original character representation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Spectrum.lean) · [Whole-word identification](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Unique.lean) · [Finite Wilson position limits](OctoberWilsonRawSites.lean)

Choose a real $l>\sum_{j\;\mathrm{measured\ words}}(\|M_j\|+|z_j|)^2$ with $l>0$. In the unital commutative ground algebra let
$$
 b=1-l^{-1}\sum_{j\;\mathrm{measured\ words}}
    (M_j-z_j1)^*(M_j-z_j1).
$$
Each character satisfies $0<\xi(b)\le1$. Write $Z_n=\int\xi(b)^n\,d\mu(\xi)$ for its scalar moments, including $Z_0=1$. The exact formula is
$$
 \min_{\xi}\sum_{j\;\mathrm{measured\ words}}|\xi(M_j)-z_j|^2
 = l\lim_{n\to\infty}\left(1-\frac{Z_{n+1}}{Z_n}\right).
 \tag{1}
$$

To prove it let $m=\max_\xi\xi(b)>0$, attained by compactness. Cauchy–Schwarz gives $Z_{n+1}^2\le Z_nZ_{n+2}$, so the positive ratios increase and are bounded above by $m$. For $0<t<m$, continuity and full support give $\mu\{\xi(b)>t\}>0$ and
$$
 t\,\mu\{\xi(b)>t\}^{1/n}\le Z_n^{1/n}\le m .
$$
Thus $Z_n^{1/n}\to m$. Its logarithm is the arithmetic mean of the first $n$ logarithmic ratios, so their limit is $\log m$. Since $l(1-\xi(b))$ is the squared error, (1) follows. Equivalently the target is attained exactly if for every $0\le t<1$ some finite even moment satisfies $Z_{2n}>t^{2n}$. The expectation and moment equivalence use the original three-axiom Lean environment. [Character polynomial and train proof](OctoberPhaseTrains.lean) · [Even-moment criterion](OctoberPhaseMoments.lean) · [Formal minimum theorem](OctoberJointPhaseError.lean) · [Seven checked declarations](phase_preparation_replay.json)

For every $q\ge0$ the probability $\xi(b)^{2q}\,d\mu/Z_{2q}$ has total expected squared error
$$
 \frac{1}{Z_{2q}}\int \xi(b)^{2q}
   \sum_{j\;\mathrm{measured\ words}}|\xi(M_j)-z_j|^2\,d\mu
 =l\left(1-\frac{Z_{2q+1}}{Z_{2q}}\right).
 \tag{2}
$$
This quantity decreases to the minimum. Summing the variance identity over the measured words bounds the sum of the squared errors of their means by the same quantity. A proposed list of readings can therefore be tested without choosing a character in advance. Choosing $z_j=\xi_0(M_j)$ recovers the listed readings of any prescribed character $\xi_0$, including the designated phase.

**Finite Wilson preparation.** Expand $b^q$ as a finite polynomial in the whole-word compressions and their adjoints. For each monomial place its successive words at positive time displacements $t,2t,\ldots$ from the central observations. Use the reflected conjugate word, translated into its assigned slab, for each adjoint. An empty product is one. Denote the resulting polynomial in Wilson insertions by $B_t$. Put its reflected conjugate $\theta B_t$ in the negative time half. Products within a single word retain their original relative positions. Repeated copies of a word occupy different slabs. [Adjoint of a compressed insertion](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Permute.lean) · [Train of separated whole words](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Moments.lean)

At mesh $N$ and extracted period index $p(k)$ round the positive insertions to their lattice addresses. Reflect their already rounded sites and use the submitted reflected tokens for $\theta$. Write $\langle\cdot\rangle$ for the original normalized Wilson integral at these cutoffs. For a central word $w$ on separated sites the ordered limit is
$$
 \lim_{t\to\infty}\lim_{k\to\infty}\lim_{N\to\infty}
 \frac{\langle (\theta B_t)\,w\, B_t\rangle}
      {\langle (\theta B_t) B_t\rangle}
 =\frac{\int \xi(b)^{2q}\xi(M_w)\,d\mu}{Z_{2q}} .
 \tag{3}
$$
Indeed at fixed sufficiently large integer $t$ the distinct slabs and the central word have separated sites. The position theorem gives the unselected evaluation of each expanded term in the ordered mesh and volume limits. The source's multi-cluster limit gives the integral of the product of the character readings as $t\to\infty$. The reflected preparation gives the complex conjugate of the positive one. Applying this argument to the empty central word gives $Z_{2q}>0$. Hence for every sufficiently large $t$, every sufficiently large extracted period for that $t$, and every sufficiently fine mesh at that period, the denominator is strictly positive. [Numerator and product in the character measure](OctoberPhaseTrains.lean) · [Raw-site reflection](OctoberWilsonReflectedSiteGram.lean)

At these cutoffs the normalized reading of one is one. For positive-time words $v_i$ the finite matrix with entries
$$
 \frac{\langle\theta(B_t v_i)\,B_t v_j\rangle}{\langle(\theta B_t)B_t\rangle}
$$
is positive semidefinite by Wilson reflection positivity. All stencils lie strictly in the proper half once the period and mesh thresholds have been met. To recover prescribed Gram entries take $w_j$ in the selection polynomial to include the corresponding *whole* central words $\theta v_i\,v_j$. Equation (2) then proves convergence as $q\to\infty$. This establishes approximation on every finite family of separated readings by reflection-positive finite Wilson functionals. The cutoffs and boundary polynomials depend on that family and tolerance. The boundary factor $(\theta B_t)B_t$ can be complex pointwise. The original periodic law supplies the unselected table. [Finite seam positivity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Slice/Reflection.lean) · [Original scope of the phase construction](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8)

**Heavy adjoint gluino.** Use the single diverging bare-mass sequence $m_N$ of the heavy-gluino comparison. At fixed preparation degree, slab translations, central word and extracted period, expand each of the two Wilson integrals in (3) into finitely many real-coordinate basis words, including the original label coefficients. If $N$ exceeds the period index, maximal arity and all token degrees, the absolute change of each integral is at most $C2^{-4N}$ times the sum of its absolute expansion coefficients, with $C$ from the uniform density bound. The comparison is uniform in all rounded sites. The pure denominator has a positive ordered limit, so division, followed by the remaining limits in (3), gives exactly the same bosonic readings on this one heavy dynamical trajectory. The finite reflection-positivity argument above uses the pure Wilson law. [Uniform bare-word estimate](heavy_gluino_recovery.md) · [Independent AI review](phase_preparation_review.md)

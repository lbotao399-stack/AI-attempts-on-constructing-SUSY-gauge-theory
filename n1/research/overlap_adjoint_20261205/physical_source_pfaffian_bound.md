# A positive finite-rank Pfaffian bound for massless source minors

Issue #305, C14. Li Botao, human operator. Derivation by Codex at main `16b339afb085c1c1a8dfa6ca6f02ec49f55d221f`. Keep the massless physical kernel $D$, charge matrix $C$ and positive Gaussian exponent of [the finite measure](measure_and_chiral.md). The following comparison also retains topological zero modes. Its remaining scalar expectation is taken over the full original gauge integral.

Let $P$ be a Hermitian projection commuting with chirality and with the antiunitary $v\mapsto\mathrm{spinJ}\,\overline v$. Then $P^TC=CP$. Given $k$ ordered test rows in the matrix $F$, assume $F=FP$; $P$ can be the projector onto the span of their Riesz representatives and their images under these two commuting symmetries. In particular its rank can be taken at most $4k$. For any positive number $t$ the undivided source coefficient satisfies
$$
 \left|\int d\lambda\;\prod_{i=1}^{k}(F\lambda)_i\,
                 e^{\lambda^T CD\lambda/2}\right|
 \le t^{-k/2}\sqrt{\det(FF^*)}\,
                      \operatorname{Pf}(C[D+tP]).
$$
The right side has no dimension factor. The determinant is the ordinary Gram determinant of the ordered source rows. The comparison Pfaffian is nonnegative by the reality and accretivity argument of [the terminal-source calculation](fixed_resolution_saturation.md), which uses only the two commutation properties of $P$.

## Proof on the full exterior algebra

First add $\epsilon 1$ to $D$ for $\epsilon>0$. Choose a unitary basis adapted to $P$ and its complement, transforming Grassmann coordinates and source rows together. The Berezin phase has absolute value one. Because $P^TC=CP$, the transformed charge matrix is block diagonal with unitary skew blocks. Both subspaces have even complex dimension by the antiunitary symmetry. The complementary compression of $D+\epsilon 1$ has real part at least $\epsilon 1$ and is invertible. Eliminate it by Schur complementation, retaining the entire complementary Pfaffian and its basis Jacobian as a scalar $a$. Let $E$ denote the Schur complement of $D+\epsilon 1$ acting on $\operatorname{ran}P$. For a vector $x$ there, extend it by the unique complementary vector which annihilates the complementary output of $D+\epsilon 1$. The real part of that full quadratic form equals $\operatorname{Re}\langle x,Ex\rangle$ and is nonnegative. Hence $E+E^*\ge0$. Adding $tP$ changes $E$ to $E+t1$ with the same scalar $a$. Write $C_P$ for the charge block, so $C_PE$ is skew.

For a subset $J$ of the orthonormal basis coordinates of $\operatorname{ran}P$, denote the corresponding ordered insertion by $I_J$. Its modulus is $|a|$ times the modulus of the complementary principal Pfaffian of $C_PE$, including the empty Pfaffian one. If $s_1,s_1,\ldots,s_d,s_d$ are the singular values of $C_PE$, use unitary skew congruence to decompose it into two-by-two blocks. The sum of squared coefficient moduli in each fixed exterior degree is invariant under this unitary basis change, including the Hodge complement and overall phase. Therefore
$$
 \sum_{J\,\text{coordinate subsets}} t^{|J|}|I_J|^2
 = |a|^2\prod_{i=1}^d(t^2+s_i^2)
 = |a|^2\sqrt{\det(t^2 1+E^*E)}.
$$
Accretivity gives $(t1+E)^*(t1+E)=t^2 1+E^*E+t(E+E^*)\ge t^2 1+E^*E$. Determinants of positive definite Hermitian matrices are monotone under this order by positive conjugation. Hence the displayed sum is at most $|a|^2|\det(t1+E)|=|\operatorname{Pf}(C[D+\epsilon 1+tP])|^2$. Expanding the original row insertion over $|J|=k$, Cauchy–Schwarz bounds the squared modulus by the product of $\sum_{|J|=k}|I_J|^2$ and the sum of squared row minors, equal to $\det(FF^*)$ by Cauchy–Binet. This proves the inequality with $\epsilon>0$. Both sides are continuous polynomials in the matrix entries before taking absolute values. Taking $\epsilon\downarrow0$ returns the original source and its positive comparison even when either vacuum or complementary Pfaffian vanishes.

## Physical block scale and the scalar estimate

For a terminal test row matrix $F_b$ after a physical block of width $b$, the mean-source rows are $F=b^{-1/2}F_bQ_b$. If $P_b$ is a compatible projection containing the terminal rows, use $P=Q_b^TP_bQ_b$ and $t=1/b$. Coisometry gives $t^{-k/2}\sqrt{\det(FF^*)}=\sqrt{\det(F_bF_b^*)}$. The actual finite Gaussian contacts at the coarse scale have known coefficient $c_b=(1-b^{-1})/2$. Expanding these finite contacts only uses lower ordered source minors and the same projection. Thus a sufficient massless estimate for a finite resolution row family with bounded row norms is a uniform upper bound on
$$
 \frac{\int dU\,\prod_p W_\beta(U_p)\,
           \operatorname{Pf}(C[D(U)+b^{-1}Q_b^TP_bQ_b])}
      {\int dU\,\prod_p W_\beta(U_p)\,\operatorname{Pf}(CD(U))}.
$$
All projections may depend measurably on the links. For gauge-covariant test subspaces the scalar comparison is gauge invariant. This is an undivided insertion in the numerator; a pointwise ratio to $\operatorname{Pf}(CD)$ would discard the open sets in the terminal-source theorem. For $P_b$ of fixed rank the determinant perturbation has fixed rank even as $b$ grows. The denominator is the true untwisted vacuum on the same thermal lattice. The proof gives no bound uniform in $b$ for this ratio. It reduces that part of C14 to an explicit positive scalar free-energy difference.

Signed by Codex.

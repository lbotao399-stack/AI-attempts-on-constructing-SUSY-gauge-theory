# Positive transfer and fixed-support source do not alone control signed-to-absolute normalization

This finite countermodel refutes an inference from positive transfer alone. It is not a Wilson–Majorana gauge ensemble, not an actual cofactor estimate, and not a counterexample to near-pole physical mass tuning.

Let local configuration labels i=0,1,2 have the uniform finite measure (a factor of 3 in normalization is inessential). In a real two-dimensional internal space take unit vectors u_i at angles 0, π/3, 2π/3, and let P_i=u_i u_i^T. Fix ε=1/100, A_i=P_i+εI. On label space put K=J_3+I_3, with J_3 all entries one. On the product label/internal space let A act by multiplication by A_i and \(\mathcal T=A^{1/2}(K\otimes I)A^{1/2}\). Both A and K are strictly positive and uniformly bounded, so \(\mathcal T\) is strictly positive. Its ordinary trace is the signed path sum
\[
 Z_N=\sum_{i_1,\ldots,i_N}\prod_k K_{i_k i_{k+1}}
            \operatorname{Tr}(A_{i_1}\cdots A_{i_N}),\qquad i_{N+1}=i_1.
\]
The absolute path partition \(Z_{\rm abs,N}\) puts absolute values on the internal traces before summing.

At ε=0 the nonzero spectrum of \(\mathcal T\) is that of \(M_{ij}=K_{ij}\langle u_i,u_j\rangle\), namely \(5/2,5/2,1\). The entrywise absolute matrix \(|M|\) has eigenvalues \(3,3/2,3/2\). At ε>0 use the similar positive eigenvalue representation \((K^{1/2}\otimes I)A(K^{1/2}\otimes I)\) to obtain
\[
 Z_N\le 6 (5/2+4\epsilon)^N.
\]

To get a lower for the absolute sum without an N-dependent perturbation, let R_i be a real oriented orthogonal frame with first column u_i. In the moving frames the cycle trace is that of the product of matrices \(\operatorname{diag}(1+\epsilon,\epsilon)R_i^TR_j\). Multiply each factor by the sign of its top-left entry without the diagonal factor, whose absolute cosine is at least 1/2. Write x>0, |y|≤3εx. Every resulting matrix preserves this cone: its first output is at least \((1+\epsilon)|\cos\theta|(1-6\epsilon)x\), while its second output has absolute value at most \(\epsilon(1+3\epsilon)x\). At ε=1/100 the latter is ≤3ε times the former. The slope map of the cycle product is thus a continuous self-map of [-3ε,3ε], giving a positive eigenvalue at least \([(1+\epsilon)(1-6\epsilon)]^N\prod|\cos\theta_i|\). The determinant is positive, so the other eigenvalue is positive too, and the absolute original trace is no smaller than this eigenvalue. Summing gives
\[
 \frac{Z_{\rm abs,N}}{Z_N}\ \ge\
 \frac16\left(\frac{3(1+\epsilon)(1-6\epsilon)}{5/2+4\epsilon}\right)^N,\qquad
 \frac{3(1+\epsilon)(1-6\epsilon)}{5/2+4\epsilon}>1.
\]
In particular no o(N) logarithmic ratio follows even for one label and internal copy. Finite spatial products of \(N^3\) independent copies yield a log-ratio lower of order \(N^4\). At any one copy insert at a single time the projection onto label 0. The signed normalized expectation is exactly 1/3: \(\mathcal T\) is invariant under a cyclic permutation of labels accompanied by the internal rotation π/3 (oriented vector signs are immaterial to \(P_i\)). The absolute weighted expectation is also 1/3 by the same symmetry. Thus this fixed-support genuine positive marked density has uniformly nonzero normalized value, and the signed-to-absolute ratio of its raw marked amplitudes is unchanged. More generally spatial spectator factors outside any fixed marked support remain in the absolute-to-signed ratio.

The physical relevance is a warning about structure, not a Wilson conclusion. One needs a true physical comparison tying the signed and absolute Pfaffians/first complementary minors along the same critical mass family, or a direct rooted signed-source estimate bypassing the absolute ratio. Thermodynamic free energy with errors \(o(N^4)\) does not itself give the \(o(N)\) log input of the Chebyshev selector. Strict subpole signed almost-positivity gives that input only where its continuum odd local sources vanish; marked near-pole path estimates need their own same-mass signed normalizer.

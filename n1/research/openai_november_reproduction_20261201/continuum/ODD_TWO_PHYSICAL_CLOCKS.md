# A two-physical-clock test of the original odd spectrum

This is a necessary test for X3 on the **same** tuned Wilson–Majorana history, not an X3 proof. Keep the positive transfer, AP thermal trace, Gauss projection, and both time arcs of [the native odd band bound](STRICT_SUBPOLE_BOUNDED_ODD_GAP_EXCLUSION.md). The marks must be the same bounded canonical odd marks at both times. For a Euclidean mark requiring an additional transfer conversion, apply this test to the matched canonical Gram, not to a different source at each clock.

Let \(O_1,\ldots,O_m\) be Hermitian odd probes, with possible \(N\)-dependent normalization absorbed into them. Write \(H_d\) for their real polarized Gram, \(Z=\operatorname{Tr}T^N\), and \(p_-=\operatorname{Tr}_{-}T^N/Z\). Each even–odd pair \(e,o\) contributes a positive semidefinite matrix of matrix elements times
\[
w_d(e,o)=Z^{-1}\big(\lambda_e^{N-d}\lambda_o^d+\lambda_o^{N-d}\lambda_e^d\big).
\]
Zero transfer eigenvalues contribute nothing at interior clocks. Set \(E=\log(\lambda_e/\lambda_o)\) for nonzero pairs, and let \(H_d^{\le\gamma}\) retain \(|E|\le\gamma\).

For \(0<d_1<d_2\le N/2\), \(h=d_2-d_1\), the kernel decreases with \(d\). Indeed if \(q=e^{|E|}\), it is proportional to \(q^{N-d}+q^d\), and
\[
\frac{w_{d_2}}{w_{d_1}}
=q^{-h}\frac{1+q^{-(N-2d_2)}}{1+q^{-(N-2d_1)}}\le 2q^{-h}.
\]
Summing positive matrix contributions and using the full native odd band bound gives
\[
H_{d_2}-2e^{-h\gamma}H_{d_1}
\ \preceq\ H_{d_1}^{\le\gamma}
\ \preceq\ p_-\big(e^{(N-d_1)\gamma}+e^{d_1\gamma}\big)S ,
\]
where \(v^\top S v\ge\|\sum_i v_iO_i\|^2\); one may take \(S=I\sum_i\|O_i\|^2\). In particular the lower matrix inequality uses the lower estimate at the later clock and the upper estimate at the earlier one when the native data have interval errors. At fixed spatial momentum, translations preserve parity and commute with \(T\), so the same comparison holds on the appropriate Hermitian \(k,-k\) blocks.

Suppose \(d_i/N\to s_i\), \(0<s_1<s_2\le1/2\), and along one actual trajectory the normalized probe Gram is bounded at the first time and uniformly positive definite at the second time on an \(m\)-dimensional subspace. Choose \(K\) large enough that \(\gamma=K/N\) makes the first error smaller than half the later lower margin. The **actual** near-equal-transfer-eigenvalue band \(|E|\le K/N\) then has rank at least \(m\), in the sense that its transition matrix-element vectors span that real probe subspace. If the operator norm of the normalized probes is polynomial in \(N\), it also forces a polynomial lower bound on \(p_-\). Thus the exponentially small odd fraction in every fixed compatible strict-subpole strip cannot support such a nonzero continuum Gram. This does not identify where the unknown tuned mass lies, or show the required Gram convergence.

Cross-check: the pairwise monotonicity and ratio were replayed independently over 259,350 exact positive-integer eigenvalue/clock cases. The argument is pairwise algebra and does not use that fixture as physical input.

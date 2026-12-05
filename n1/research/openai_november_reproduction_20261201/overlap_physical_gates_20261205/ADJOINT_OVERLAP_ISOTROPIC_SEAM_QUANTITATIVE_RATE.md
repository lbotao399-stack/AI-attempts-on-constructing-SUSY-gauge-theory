# Quantitative isotropic seam obstruction at the actual running coupling

This sharpens the conditional counterexample in ADJOINT_OVERLAP_ISOTROPIC_CHARACTER_FINITE_RANK_NO_GO.md on the same fields and with the same original AP, Pfaffian and terminal Gaussian source. It is not an ambient B02 or C14 estimate.

Put \(\epsilon=(\log N)^{-1/4}\), \(u=\epsilon/N\), and \(\kappa=\beta N^3\sin^2u\), where \(\beta=4\log N\). In the rotated relative coordinate \(\alpha\in[0,\pi]\), let \(d=\min(\alpha,\pi-\alpha)\); these two center lifts represent the same adjoint field. The exact relative Wilson action loss is \(4\kappa\sin^2 d\). In particular \(\kappa\epsilon^2/N\to4\), and for \(0\le d\le\pi/2\),
\[
 (16/\pi^2)\kappa d^2\ \le\ 4\kappa\sin^2 d\ \le\ 4\kappa d^2 .
\]
By the actual capped-pressure comparison and the finite-rank augmented inverse already proved on this family, there is a phase-independent reference \(F_N>0\) with \(T_b\le C F_N e^{C_1N}\) everywhere and \(T_b\ge c F_N e^{-C_1N}\) for \(d\) in a fixed small interval. Write \(\nu_T\) for the exact Wilson-times-\(T_b\) probability law. With \(\delta=K\epsilon\), compare its exterior \(d\ge\delta\) to the inner \(d\le\delta/4\). The latter has Haar volume at least \(c'\delta^3\), and the two Wilson bounds give
\[
 \nu_T(d\ge\delta)\ \le\
 C'\delta^{-3}\exp\{2C_1N-(16/\pi^2-1/4)\kappa\delta^2\}.
\]
Choose a fixed \(K\) large enough to make the exponent at most \(-2c_2 N\) for all sufficiently large \(N\). Since the logarithm of the volume prefactor is \(O(\log\log N)\), the exterior is \(O(e^{-c_2N})\).

Inside the interval the eight retained near-zero singular values are \(O(\epsilon+\delta)\) by the same-label shifted inverse comparison on this literal retained source. Thus the absolute canonical vacuum/top ratio is \(O((\epsilon+\delta)^4)\) there and uniformly bounded outside. Its integrated value therefore obeys
\[
 \mathbb E_{\nu_T}|\operatorname{Pf}(CD_b)|\ \le\
 C_K(\log N)^{-1}+C'e^{-c_2N}.
\]
No exchange of an infinite-volume limit with a physical small-denominator quotient is used; the contact shift is retained in the same original operator before both estimates. This is not a lower bound, and the argument says nothing about how frequently the ambient measure sees such resonant exteriors.

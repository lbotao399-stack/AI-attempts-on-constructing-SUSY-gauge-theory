# Absolute margin of the actual Ward fitting determinant at the physical cut

At $t=N/3$, $3\mid N$, $N\ge36$, let $K_\delta$ be the original symmetrized two-history kernel of the undivided Ward determinant. With the undivided fixed-point, complete-source traces $c_1,c_2,\tau_1,\tau_2$ as functions of one field,
$$
 K_\delta(U,V)=\tfrac12[c_1(U)\tau_2(V)-c_2(U)\tau_1(V)
                         +c_1(V)\tau_2(U)-c_2(V)\tau_1(U)] .
$$
Write $Z_N$ for the original signed thermal vacuum, $dW$ for the original Wilson integral, and $c_i^B(u),c_i^E(u)$ for its vacuum-normalized exact magnetic and electric self-source readouts at lag $u$. For $\beta\ge1$ on the original positive-transfer mass cap $|m|\le1/2592$,
$$
 \frac{\iint |K_\delta|\,dW(U)dW(V)}{Z_N^2}
 \ \ge\ \frac{c}{N^6(1+\beta)^{30}}
 [c_2^B(t)-|c_1^B(t)|]c_2^E(t).
 \tag{1}
$$
In particular the right side is at least $c N^{-6}(1+\beta)^{-30}\lambda_{\rm cut}^2$, where $\lambda_{\rm cut}$ is the smaller least eigenvalue of the original two projected spin-plane Gram matrices at $t$.

**A positive selected contribution.** On history $U$ retain a magnetic source leaf and a spatial magnetic sink face at $t$. Sum the corresponding extractions over the twelve source leaves and the $3N^3$ magnetic faces. This replaces the integrated $c(U)$ by $Z_N(c_1^B(t),c_2^B(t))$ and sets $\tau(U)=0$ already before integration. On history $V$ retain an electric source leaf and a temporal sink face incident to the *lower* centered placement $t-1$. Sum over its twelve source leaves and $6N^3$ faces. Each such face has two spatially separated corners at $t-1$ and none at $t+1$. The $3N^3$ faces in the slab between $t-1$ and $t$ can contribute to $c(V)$, but the reversed product multiplying $c(V)$ has already vanished. Both halves of the full electric clover are therefore retained. The lower centered weight is $-1/2$, and the extra left $\gamma_0$ in $T_0=\gamma_0\chi^E$ interchanges the two spin traces. The integrated $\tau(V)$ is exactly $-Z_N(c_2^E(t-1),c_1^E(t-1))/2$. The two histories integrate independently. The sum of the signed selected integrals divided by $Z_N^2$ is
$$
 \tfrac14\,[c_2^B(t)c_2^E(t-1)-c_1^B(t)c_1^E(t-1)] .
 \tag{2}
$$
For each real self-source the [folded spin measure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/ward_spin_readouts.md) gives $|c_1(u)|\le c_2(u)$ and $c_2(u)=\sum_{j\;\mathrm{folded\ transitions}} b_j\cosh[(N/2-u)E_j]$ with $b_j,E_j\ge0$. In particular $c_2^E(t-1)\ge c_2^E(t)$. Hence (2) is at least $[c_2^B(t)-|c_1^B(t)|]c_2^E(t)/4$. Also $(c_2^B+\sigma c_1^B)/2=G_{\sigma,BB}$ and $(c_2^E+\sigma c_1^E)/2=G_{\sigma,EE}$, the diagonal entries for spin $\sigma=\pm1$. This proves the displayed lower comparison with $\lambda_{\rm cut}^2$.

The endpoints on each history are separated. Extract its source leaf by a sign difference on one private outer bond, and the sink face by a sign difference in each of two perpendicular bonds through a chosen vertex. This isolates exactly that face across all original sink corners. Each selected bond has quaternion great-circle degree at most five in the complete integrand, including singular fields. The [polynomial antipodal inequality (2)](center_star_polynomial_cost.md) bounds every such coefficient's absolute integral by $C(1+\beta)^{30}\iint |K_\delta|\,dWdW$. The number of selections is $12^2(3N^3)(6N^3)=2592N^6$. The triangle inequality applied to (2) proves (1). [Exact periodic face counts, spin swap and folded-sign replay](check_determinant_face_selection.py)

**Each sign at the positive endpoint.** Take $g^2=K_0/\log N$, $\beta=4/g^2$, fixed $K_0>0$, and $m=1/2592$. Put $M=\log(2593/2592)$. For $(K_\delta)_\pm=\max(\pm K_\delta,0)$ one has the exact rates
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac1N\log\frac{\iint (K_\delta)_\pm\,dW(U)dW(V)}{Z_N^2}
 =-\frac23\log(2593/2592).
 \tag{3}
$$
Indeed for $\ell=\lfloor\beta^p\rfloor$, $0<p<1/72$, the [original projected Gram lower bound](positive_mass_curl_entropy.md) gives $\lambda_{\rm cut}\ge c_m g^2\ell^{-6}e^{-Mt}160^{-(t-\ell)/\ell}$. By the [two point-source stars](six_clover_inverse_moments_review.md), each sign has at least $[2\cosh^2(16\beta)]^{-1}$ of the total absolute mass. In (1) the logarithms of this factor, $N^{-6}$ and $(1+\beta)^{-30}$ are $o(N)$, as is $t/\ell$. This proves the lower rate in (3). For the upper rate, each original normalized point-source row on a positive-mass history is bounded by $C_mN^{3/2}e^{-M(t-1)}$ on these three time placements. The product bound $C_mN^3 e^{-2M(t-1)}$ integrates in the two normalized positive vacua. [Fieldwise point-source bound](positive_mass_midpoint_curvature.md)

**Whole cap and October forest.** Retain $g^2=K_0/\log N$ with fixed $K_0>0$. On $|m|\le1/2592$ and for either $X=B,E$, the unpropagated, spin-summed mass of the pure self-source in a fixed transfer-ratio band $A^{-1}\le R\le A$ is at least $c g^2$ in the original spatial-volume normalization. Here $R=\lambda_i/\lambda_j$ is a ratio of physical transfer eigenvalues, and $A>1$ is independent of $m,N$. At the real thermal midpoint the multiplier on the two-order weight is
$$
 \frac{R^{N/2}}{1+R^N}\ge\frac1{A^{N/2}+A^{-N/2}}\ge\tfrac12 A^{-N/2}.
$$
This gives $c_2^X(N/2)\ge c g^2 A^{-N/2}$, including odd $N$ by the real powers in the folded representation. Apply that representation to (2). In each magnetic–electric transition pair with nonnegative folded arguments $u,v$, the inequality $|a_j|\le b_j$ for the odd and even spin coefficients bounds the spin factor below by $b_j^B b_k^E\cosh(u-v)\ge b_j^B b_k^E$. Hence four times (2) is at least $c_2^B(N/2)c_2^E(N/2)$. The face count and the two source stars give, uniformly on the whole cap,
$$
 \frac{\iint(K_\delta)_\pm\,dW(U)dW(V)}{Z_N^2}
 \ge \frac{c g^4 A^{-N}}{N^6(1+\beta)^{30}\cosh^2(16\beta)} .
$$
The supremum over the cap of the negative logarithm of either normalized sign mass divided by $N\log N$ therefore tends to zero. Equation (3) supplies the reverse limit inequality at the included positive endpoint, also on the October forest interval $\max(-1/2592,-3g^2/25)\le m\le1/2592$. [Fixed transfer-ratio band][fixed] · [Independent band review][fixed-review]

The two strictly positive masses in (3) enter the signed physical determinant with opposite signs. Their difference, and the independently signed fitting numerator, remain to be determined.

[fixed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/full_current_fixed_band.md
[fixed-review]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/full_current_fixed_band_scope.md

# Exact crossing-factored original Ward row and actual uniform inverse chart

This is the full original native four-link signed conditional with spectators 5,6 and marks 0,11, not a replacement by the direct three-line term. Keep the three islands A,B,S and the covered dense original physical AP E/B source dictionary from WARD_NATIVE_ODD_INDEPENDENT_MARK_COLOR_SELECTION. Their cross-line marker \(\lambda\) multiplies all free blocks between islands, including source attachments and the bare contraction; it is a bookkeeping variable and physical evaluation is \(\lambda=1\).

Write the compressed endpoint matrix as \(M(\lambda)=L(I+\lambda H)\), where \(L\) is the exact block-diagonal local matrix and \(H=L^{-1}(\Gamma V)_{\rm off}\). The original right source after multiplying by \(L^{-1}\) is \(b_0+\lambda b_1\), left source \(t_0+\lambda t_1\), and free row \(\lambda f\). Here \(b_0\) is supported only on A, \(t_0\) only on B; neither support restriction drops a true AP covariance. Then \(t_0 b_0=0\) and \(\operatorname{tr}H=0\).

With \(Q(\lambda)=(t_0+\lambda t_1)(I+\lambda H)^{-1}(b_0+\lambda b_1)\), its first two coefficients are
\[
 Q_1=t_1b_0+t_0b_1-t_0Hb_0,\qquad
 Q_2=t_1b_1-t_1Hb_0-t_0Hb_1+t_0H^2b_0.
\]
Let \(Q_{\ge3}=Q(1)-Q_1-Q_2\). By the exact finite Neumann factorization,
\[
 Q_{\ge3}=-t_1Hb_1+t_1H^2b_0+t_0H^2b_1+t_1H^2b_1
           -(t_0+t_1)H^3(I+H)^{-1}(b_0+b_1).
\]
Put \(D=\det(I+H)\). Since its linear term is zero, the actual \(\lambda=1\) undivided border minus its \(\lambda^1,\lambda^2\) polynomial terms is exactly
\[
 \det L\,\left[(D-1)(f-Q_1-Q_2)-D Q_{\ge3}\right]
\]
times unchanged external clover constants. Both removed terms have *zero actual signed Haar mean* by the independent mark color selection. Thus the signed mean of the displayed expression with the original joint spectator law is exactly the original native signed mean, with all spectator communications and same-source currents retained. Removing the terms before evaluating interval arithmetic resolves the large spurious cancellation even at finite interval width; no truncation in \(\lambda\) was made. The vacuum is unchanged. The computation of \(D-1\) can use the exact interval pivot-increment recurrence \(z\gets z+\epsilon_i+z\epsilon_i\) with original pivots \(1+\epsilon_i\), starting at zero.

The identity is initially a local-inverse expression on an open chart. After multiplication by the original local determinant and subtraction of the undivided border coefficients, it equals an everywhere-regular original polynomial in all active quaternion variables. It is not a divided standalone observable at a singular point. For the light bracket below we can actually certify the chart on the entire Haar support, not just at the selected interpolation nodes.

## Actual uniform chart on the light \([-2/683,-1/342]\) mass interval

The physical free Wilson time kernel on the half clock uses the Dirichlet recurrence \(r_j=(2+\theta-r_{j+1})^{-1}\) with \(r_{N/2}=0\), \(\theta=((w-1)^2+s_{\rm sp}^2)/w\), and \(H_0=(1/w)/(2+\theta-2r_1)\), \(H_t=H_0r_1\cdots r_t\) for \(0\le t\le N/2\), followed by the exact original AP reflections. Its electric numerator \(wH_t-\tfrac12(H_{t-1}+H_{t+1})\) is computed as \(\tfrac{w^2-1-s_{\rm sp}^2}{2w}H_t+\delta_{t0}/(2w)\). The odd neighbor difference uses \(H_{t-1}(1-r_t r_{t+1})\) for \(t>0\) and the true reflection for \(t<0\). The actual spin compression doubles none of the unknown gauge inputs: the underlying endpoint array is an \(8\times8\) scalar matrix tensor the identity in adjoint color, read in both original spin terms.

Directed rational Fourier summation on the above common real-mass interval gives maximum within-island scalar row-sum \(<0.061503380\), maximum off-island scalar row-sum \(<0.001187160\). Every q on \(S^3\) has \(\|R^\sigma-I\|_\infty\le1+\sqrt3\) because the adjoint rotation is orthogonal. Therefore
\[
 \max_X\|\Gamma_{XX}V_X\|_\infty<0.168031,\qquad
 \|L^{-1}(\Gamma V)_{\rm off}\|_\infty<0.003899
\]
uniformly over the entire four-link Haar fixture, including noncommuting spectator orientations and either source sign. Both local and global inverses at the physical value exist on the entire mass interval by Neumann's bound; the artificial common-crossing variable is also holomorphic on \(|\lambda|\le256\) with this same light real-mass box. Bounds involving complex bare mass require a separate argument; this real directed verifier alone does not give those. Inverse-based numerical implementations below still check every pivot they use. The exact modular comparator tests the full factored result against direct original full-border polynomial interpolation/remainder on four genuine native orientation choices and all six original rows, 24 additional exact comparisons (129 total). No scoring cut changes.


## Independent perpendicular-node control

At fixed mark radius and orientation, the one-stub emitted by a local mark is necessarily parallel to its own color vector \(u\), by invariance under its own stabilizer \(SO(2)\) rotations. The lone spectator vacuum in degree one is scalar. The only degree-two graph has one A–S and one S–B line; the independently and jointly W-averaged spectator two-stub is an \(SO(3)\)-invariant two-index color tensor, hence proportional to \(\delta_{ab}\) for each choice of noncolor labels. Thus both spectator-averaged lower coefficients are proportional to \(u_A\cdot u_B\) at fixed source radii and vanish separately at the perpendicular Gauss node \(t=0\). This statement does **not** presume a fixed spectator field is isotropic. At \(t=0\) the plain and subtracted full raw source-case results consequently agree even before integrating the remaining two marked radial weights. At other angles their individual raw case results can differ; only the complete marked Haar sum agrees. The extended exact comparator verifies this at an actual joint rotated pair of noncommuting spectators and fixed perpendicular marks, 18 additional exact checks (147 total).


## Pointwise physical vacuum margin, not merely positive mean

On the same entire Haar support, the undivided raw vacuum in original free-Pfaffian units is positive because each \(L_X=I+B_X\) connects to the identity by scaling \(B_X=\Gamma_{XX}V_X\) with norm \(<1\), and \(I+H\) does so by cross scaling. For a sharp simple check use
\[
 \left|\log\det(I+B_X)-\operatorname{tr}B_X\right|
 \le \frac{\|B_X\|_F^2}{2(1-\|B_X\|_2)}.
\]
This follows from the convergent trace power series and \(|\operatorname{tr}B_X^k|\le\|B_X\|_F^2\|B_X\|_2^{k-2}\) for \(k\ge2\). The scalar endpoint matrix has \(\|B_X\|_2\le2\sqrt{\|\Gamma_{XX}\|_1\|\Gamma_{XX}\|_\infty}\) and \(\|B_X\|_F^2\le8\sum_{i,j\in X}|\Gamma_{ij}|^2\): the orientation block has norm at most two and \(\|R^\sigma-I\|_F^2\le8\) irrespective of the actual orientation. Its trace is \(\sum_j\Gamma_{jj}\operatorname{tr}(R^{\sigma_j}-I)\in[-4\sum_j\Gamma_{jj},0]\) because the directed diagonal entries are strictly positive on this interval and the adjoint color trace lies in \([-4,0]\). For the off-block cross matrix, \(\operatorname{tr}H=0\) and the trace tail is bounded by \(24\|H\|_\infty^2/(2(1-\|H\|_\infty))\).

The resulting directed native real Fourier bounds give \(\log(p_U/p_0)\in(-0.529,0.036)\) and hence the rigorous pointwise \(0.589<p_U/p_0<1.037\) for every field in this actual four-link Haar conditional and every bare mass in \([-2/683,-1/342]\). The separate checker uses threshold bins and exact exponential Taylor enclosures, not display decimals. This does not claim vacuum positivity or any mass-chart conclusion for the frozen exterior's complement.


## Actual wider common-mass prototype

The projector-weighted 600-cell runner was executed at the genuine perpendicular source case \((1,1,0)\) across the complete common bare-mass interval \([-2/683,-1/342]\). Each of the 3,600 spectator pairs kept the original QME/Ward spin dictionary, the true directed pivots and the full exact factored border. The physical joint spectator projection weight variation was \(<12.426696\), sampled pivot lower \(>.9692179\), and sampled cross norm \(<.00299843\), consistent with the uniform chart. The first five nonvacuum rows have verified signs \(+,-,-,+,+\); the sixth interval crosses zero. All intervals are in the exact saved case record. By the perpendicular-node argument this case evaluates the ordinary original signed row, not only a globally cancelling surrogate. These one-case results are an operational validation of the wider interval method, not an independent all-source \(\widehat\delta\) certificate. For comparison the original small Newton stencil at an ultra interval of width \(3\cdot10^{-9}\) still loses signs in three of these rows, consistent with its larger signed weight amplification.

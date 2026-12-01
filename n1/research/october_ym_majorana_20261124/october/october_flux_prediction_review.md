# Independent review of the constant-flux October prediction

Issue 85. OpenAI Codex, independent calculation for Li Botao. Take fine period $N=Ln$, coarse period $n$, odd ratio $L\ge3$, and the original fundamental $SU(2)$ price $1-\operatorname{Re}\operatorname{tr}_{\mathbf2}/2$. The one-flux angle is $f=4\pi/N^2$ and $g=\exp(if\sigma_3/2)$, with $\sigma_3$ the third Pauli matrix. In the [previous flux calculation](../gauge_running/constant_flux_obstruction.md) this is the unit flux and $L=3$. Here both frames, the centered roll law, the predictor branches and the normalized output noise are those of the published [October kernel][block].

**Fine period and site branch.** On the integer cover use $U_1(x)=g^{-x_2}$ and unit links in the other three directions. Under $U_i(x)\mapsto k(x)U_i(x)k(x+e_i)^{-1}$ choose
$$
 k(x)=g^{-N x_1\lfloor x_2/N\rfloor}.
$$
The resulting first link is $g^{-(x_2\bmod N)}$. The second link equals $g^{Nx_1}$ when $x_2\bmod N=N-1$ and is unity otherwise. These links are periodic in all coordinates since $g^{N^2}=I$. Each positive $12$ plaquette is $g$, including the double seam. Every other plaquette is the identity. An energy sum contains $N^4$ excited faces.

Fix any single set of viable positive frame and predictor cutoffs, independent of $L$. The published [existence statement][cutoffs] chooses such a set for all patches simultaneously. For a patch of radius $R=(J+3)L$, every trial in the frame branch test follows the ordered path from its center to $x$, the ordered path from $x$ to $y$ and the reverse center-to-$y$ path. In local lifted coordinates the constant background in $U_1$ sums to zero on this closed loop. The remaining exponent of $g$ is the signed integer sum of $-u_2\,\Delta u_1$ along the three paths. Its absolute value is at most $R(|x_1|+|y_1-x_1|+|y_1|)\le4R^2$. Hence the chord of each test loop is at most $2|f|R^2=8\pi(J+3)^2/n^2$. For fixed $J$ and large enough $n$ this is strictly below the frame cutoff, uniformly in $L$, including patches crossing a seam. This argument uses the actual trial loops in the [strict frame branch][patch].

**Framed connectors.** At center $Lc$, the cover input differs from the input at zero by the gauge transformation $u\mapsto g^{Lc_2u_1}$ in patch-offset coordinates. It equals the identity at $u=0$. Every constant Cartan conjugation fixes the input at zero, preserves the score and preserves the centered constraint. Uniqueness therefore makes $h_0(u)$ commute with the Cartan group at every offset. The original [gauge covariance of the minimizing frame][covariance] gives $h_c(u)=h_0(u)g^{-Lc_2u_1}$. Substitution at the two shared bond endpoints cancels the $h_0$ factors and yields, on the cover,
$$
 Q_{c,1}(u)=g^{-L^2c_2-Lu_2},\qquad
 Q_{c,2}(u)=g^{Lu_1},\qquad Q_{c,3}(u)=Q_{c,4}(u)=I.
$$
Under the periodic gauge change $k$ the whole connector transforms by $k(Lc)$ on the left and $k(L(c+e_i))^{-1}$ on the right, independent of $u$. The positive second link crossing $c_2=n-1$ therefore acquires $g^{NLc_1}$. This is the required transition of the coarse field, including at $c_1=n-1$.

For either of the two affected directions the quaternion mean is its zero-offset connector times
$$
 \left[\frac{\sin(L^2 f/4)}{L\sin(L f/4)}\right]^J .
$$
Indeed its one-coordinate offset is the sum of $J$ independent uniform integers between $-(L-1)/2$ and $(L-1)/2$. One roll at frequency $Lf/2$ gives the real symmetric geometric sum inside brackets. For $n\ge2$ this multiplier is positive. The price of the best predictor is one minus the multiplier. The inequality $1-\cos v\le v^2/2$ and the roll variance $J(L^2-1)/12$ bound it by $J\pi^2(1-L^{-2})/(6n^4)$. With $J$ fixed and $n$ sufficiently large this is strictly below the predictor cutoff uniformly in $L$. Every tag then gives the zero-offset prediction. In periodic gauge the first link is $g^{-L^2(c_2\bmod n)}$, the second has only its seam value $g^{L^2n c_1}$, and the other two equal the identity. Thus every positive coarse $12$ plaquette is $g^{L^2}$, for coarse Pauli angle $L^2 f=4\pi/n^2$.

**Action ratio and original noise.** Denote by $\mathcal E$ the sum of all positive plaquette prices, by $P$ the resulting predicted field, and by $V$ the sampled coarse field. The ratio for the prediction is exactly
$$
 \frac{\mathcal E(P)}{\mathcal E(U)}
 =\frac{n^4[1-\cos(L^2 f/2)]}{(Ln)^4[1-\cos(f/2)]}
 =\left[
 \frac{\sin(\pi/n^2)/(\pi/n^2)}
      {\sin(\pi/(L^2n^2))/(\pi/(L^2n^2))}
 \right]^2 .
$$
The function $\sin x/x$ decreases from one on $0\le x<\pi$, and is at least $1-x^2/6$. Therefore, for every $n\ge2$ in the deterministic branch regime,
$$
 1-\frac{\pi^2}{3n^4}\le\frac{\mathcal E(P)}{\mathcal E(U)}\le1 .
$$
With stiffness $z$ put $\lambda=I_2(z)/I_1(z)$ for $z>0$ and $\lambda=0$ at $z=0$. At $n\ge2$ all four directed bond variables in a coarse plaquette are distinct. The [exact four-noise identity](connector_frame_curvature_review.md) gives
$$
 \mathbb E[\mathcal E(V)\mid U]-6n^4(1-\lambda^4)
 =\lambda^4 n^4[1-\cos(L^2 f/2)].
$$
The subtracted term is precisely the expected action at zero flux. After division by $\lambda^4\mathcal E(U)$ the same two-sided ratio bound holds for every $z>0$. After division by $\mathcal E(U)$ alone the factor $\lambda^4$ remains. At $z=0$ the subtracted quantity is zero.

I checked 3840 exact connector phase congruences and 384 fine and coarse seam plaquettes modulo $N^2$ for $(L,n)\in\{3,5,7,9\}\times\{4,5,14\}$, including negative lifts, double seams and all four bond directions. These congruences test the gauge and connector algebra. The inequalities above establish branch selection.

[cutoffs]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Pick.lean#L137-L144
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L101-L156
[covariance]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Transport.lean#L101-L123
[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L74

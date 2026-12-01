# Both covariance eigenvalues of the original two-history Ward estimators

At $m=1/2592$, draw $U,V$ independently from the original positive physical vacuum with density $\operatorname{Pf}(CD_m)\,dW/Z_N$. Use the symmetrized, fully contracted fixed-point numerators $K_P,K_\delta$ at $t=N/3$. The two-dimensional real random vector from this one pair of physical histories is
$$
 Y=\frac{(K_P(U,V),K_\delta(U,V))}
          {\operatorname{Pf}(CD_m(U))\operatorname{Pf}(CD_m(V))}.
$$
Both Pfaffians are positive. Thus $\mathbb EY$ equals the two physical signed fitting products in units of $Z_N^2$. For fixed $K_0>0$, $\beta=4\log N/K_0$, and $M=\log(2593/2592)$,
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \sup_{a^2+b^2=1}
 \left|\frac1N\log\mathbb E[(aY_1+bY_2)_\pm]+\frac{2M}3\right|=0,
 \qquad
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac1N\log\lambda_j(\operatorname{Cov}Y)=-\frac{4M}3\quad (j=1,2).
 \tag{1}
$$
Here $w_+=\max(w,0)$, $w_-=\max(-w,0)$, and the covariance subtracts the actual vector mean.

**Support of the two extractions.** Apply all original face projections directly to $aK_P+bK_\delta$. In the [fixed-time numerator proof](fixed_time_chiral_numerator.md) the first history selects a magnetic source leaf and a spatial magnetic face at $t-1$. This face is absent from the mass row at $t$ and the mixing row on both neighbors. All determinant terms therefore vanish under this projection, including the reversed order. The surviving coefficient is exactly $a$ times the one used to observe the chiral-even block. The one-link comparison in that proof applies to the mixed polynomial itself at its unchanged link degrees. Repeating its coefficient inequality and all subsequent lower estimates gives $\mathbb E|aY_1+bY_2|\ge |a|L_P$, where $L_P$ is the right side of (3) there.

In the [determinant proof](physical_determinant_face_margin.md) the first history instead selects a spatial magnetic face at $t$. It is absent from both centered current rows, so both orders of $K_P$ vanish. The surviving coefficient is $b$ times the determinant coefficient. This gives $\mathbb E|aY_1+bY_2|\ge |b|L_\delta$ with $L_\delta$ the right side of (1) there. The two lower bounds have $\log L_P,\log L_\delta\ge-2Mt-o(N)$. Since $\max(|a|,|b|)\ge1/\sqrt2$, the resulting absolute first-moment bound is uniform on the real unit circle.

The [source-star orbit](six_clover_inverse_moments_review.md) has zero uniform marginal in either history for each kernel, and therefore also for their real linear combination. Its sign-part lower fraction $[2\cosh^2(16\beta)]^{-1}$ applies to the original mixed polynomial. Dividing by positive Pfaffians passes this bound to the stated sampling law. The logarithm of the fraction is $o(N)$. Conversely the actual positive-mass point-source row bound gives $|aY_1+bY_2|\le C_m N^3e^{-2M(t-1)}$ fieldwise and uniformly. This proves the first assertion of (1).

For $W=aY_1+bY_2$, the scalar variance satisfies
$$
 \operatorname{Var}(W)\ge(\mathbb E|W|)^2-(\mathbb E W)^2
                    =4(\mathbb E W_+)(\mathbb E W_-).
$$
Together with the fieldwise squared upper bound, this puts every real unit-direction centered variance between $e^{-4Mt-o(N)}$ and $e^{-4Mt+o(N)}$. Taking the minimum and maximum Rayleigh quotients proves the eigenvalue limits. [Exact filtering and centered-variance replay](check_fixed_time_ward_covariance.py)

For the arithmetic mean from $k$ independent pairs, the covariance is $\operatorname{Cov}(Y)/k$. Estimates that reuse a history in several pairs or draw successive fields from a Markov chain also involve the cross-covariances of their samples. Equation (1) describes the single-pair physical law.

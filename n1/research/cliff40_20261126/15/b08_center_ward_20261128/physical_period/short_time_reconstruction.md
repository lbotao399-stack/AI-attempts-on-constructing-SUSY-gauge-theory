# Recovering the physical Ward products from shorter original time separations

Issue 149, B08.3, Wilson–Majorana, input `4a67484`. Li Botao, human operator. OpenAI Codex, calculation. Keep the original six signed-vacuum-normalized rows $c_1,c_2,\tau_1,\tau_2,s_1,s_2$ and the prescribed separation $t=N/3$. At $m=1/2592$ or on a compatible strict subpole strip, the rows at $o(N)$ shorter gaps determine approximations to both original products at $t$ with error $o((Z_N\lambda)^2)$ in raw units. Here $Z_N$ is the signed vacuum and $\lambda$ is the smaller of the two spin-resolved minimum eigenvalues of the original electric–magnetic Gram matrix at $t$. The following bounds also give a finite input-precision test for the sign.

## Weighted polynomial on both transfer orientations

For integers $0\le J\le n<H$ use the degree-$J$ truncation of the shifted Chebyshev expansion of $y^n$:
$$
 C_{n,J}(y)=4^{-n}\binom{2n}{n}
    +2\,4^{-n}\sum_{\substack{1\le k\le J\\\mathrm{Chebyshev\ orders}}}
                  \binom{2n}{n-k}T_k(2y-1).
$$
The defining identity $T_k(\cos\theta)=\cos(k\theta)$ and the binomial expansion of $\cos^{2n}(\theta/2)$ give exact equality at $J=n$. Uniformly on $y\ge0$,
$$
 \frac{|y^n-C_{n,J}(y)|}{1+y^H}\le
 \sum_{\substack{J<k\le n\\\mathrm{omitted\ orders}}}
 \frac{2\binom{2n}{n-k}}{4^n}
 \frac{(H+k)^{H+k}(H-k)^{H-k}}{H^{2H}}
 \le 2n\exp[-(1/n-1/H)(J+1)^2].                                    \tag{1}
$$
The rightmost estimate is used for $n>0$. For $0\le y\le1$ every Chebyshev term has modulus at most one. For $y>1$, write $y=\cosh^2(\theta/2)$ with $\theta>0$. The term modulus divided by the weight is at most $e^{k\theta}/\cosh^{2H}(\theta/2)$, maximized at $\tanh(\theta/2)=k/H$. Its maximum is precisely the rational factor in (1), which is at least one. To check the last inequality, put $I(x)=[(1+x)\log(1+x)+(1-x)\log(1-x)]/2$ with the continuous endpoint value. Optimizing the binomial coefficient bound from $(1+z)^{2n}$ gives $4^{-n}\binom{2n}{n-k}\le e^{-2nI(k/n)}$; the rational factor equals $e^{2HI(k/H)}$. Integration of the positive-coefficient series of $I'(x)=\operatorname{atanh}x$ starting with $x$ proves $2nI(k/n)-2HI(k/H)\ge (1/n-1/H)k^2$, including $k=n$ by continuity. The sum in (1) is empty for exact reconstruction.

## Certificate for the original six rows

Choose a disjoint starting gap $\ell$ whose two centered-difference neighbors are also disjoint. For any positive integer stride $s$, replace $\ell$ by $\ell+((t-\ell)\bmod s)$ and write $t=\ell+sn$. Take $H>n$ with all gaps $\ell+j+sH$ disjoint on both arcs for $j=0,\pm1$. An advancing step multiplies each energy term by $R=\lambda_j/\lambda_i>0$, the ratio of the two physical transfer eigenvalues for that transition. In the following formulas the index on an eigenvalue labels its state. For each positive scalar curve $X$ among the complete projected norm $p_\sigma$ and the electric and magnetic diagonals, the transfer measure at $\ell+j$ is nonnegative and
$$
 \int R^{sh}\,d\mu_{X,\ell+j}(R)=X(\ell+j+sh),
 \qquad 0\le h\le H .
$$
This uses the original positive transfer representation of the signed integral with both thermal orientations. Choose a positive per-step tilt $\alpha$, and let $U$ bound every $X(\ell+j)+\alpha^{sH}X(\ell+j+sH)$. Apply (1) at $y=(\alpha R)^s$ and divide by $\alpha^{sn}$. If $a_k$ is the coefficient of $y^k$ in $C_{n,J}$, reconstruct each original row $v$ by
$$
 v(t)\ \longleftarrow\
 \sum_{\substack{0\le k\le J\\\mathrm{measured\ gaps}}}
        a_k\alpha^{s(k-n)}v(\ell+sk).                                \tag{2}
$$
The absolute row errors for $(c_1,c_2,\tau_1,\tau_2,s_1,s_2)$ are bounded by $(2,2,3,3,4,4)$ times $U\alpha^{-sn}$ times the rational sum in (1). Indeed write $d_\sigma=G_{\sigma,EE}-G_{\sigma,BB}$, $p_\sigma=(c_2+\sigma c_1)/2$. The [exact source identities](positive_mass_spin_order.md#original-two-spin-algebra) give $\tau_1+\sigma\tau_2=\partial(p_\sigma+d_\sigma)$, $s_1=-\partial(d_++d_-)$ and $s_2=-\partial(d_+-d_-)$. The centered time difference $\partial$ has sum of absolute coefficients one. The same polynomial advances all three neighboring gaps in each of these identities. Thus (2) requires the original row values themselves at its listed gaps, with their original centered differences.

Expand each reconstructed interval by its stated remainder. The original two independent products then use the interval enclosures of $s_2\tau_1-s_1\tau_2$ and $c_1\tau_2-c_2\tau_1$. Excluding zero from either resulting interval certifies its sign. A common absolute measurement error $\varepsilon$ at each input gap adds at most $\varepsilon\alpha^{-sn}\sum_{k=0}^J |a_k|\alpha^{sk}$ per row. For the tilts $\alpha\ge1$ below the sum is at most $\alpha^{sJ}(3+\sqrt8)^J$. Indeed each shifted Chebyshev polynomial has alternating monomial coefficients by its roots in $(0,1)$, whose absolute sum is $|T_k(-3)|\le(3+\sqrt8)^k$. The nonnegative binomial weights sum to at most one. The [exact rational replay](replay_short_time_ward.py) encloses both products in four finite thermal spectra with two strides and both numerator signs.

## Accuracy on the physical positive-endpoint family

Set $m=1/2592$, $\alpha=1+m$ and $M=\log\alpha$. Fix $0<p<1/528$, and use $L=\lfloor\beta^p\rfloor$ at $\beta=4\log N/K$, fixed $K>0$. First take $s=1$, fixed $\ell$, $H=\lfloor N/2\rfloor-\ell-1$ and $J=\lceil2N/\sqrt L\rceil$ for all sufficiently large cutoffs. Then the upper logarithmic rate of the error in **both raw Ward products**, divided by $(Z_N\lambda)^2$, is at most $-4$ at speed $N/L$.

For every needed lag $u\le N/2$ the massive physical site inverse has a deterministic bound $C_m N e^{-(M-1/N)u}$ by a periodic temporal conjugation of slope $M-1/N$. Its accretivity cost is $[1+m-e^{M-1/N}]^{-1}\le C_mN$. Summing bounded clovers and all spatial offsets gives $X(u)\le C_m N^4 e^{-Mu}$. The same proof holds through $t\pm1$ and both anchor neighbors. At this positive mass the original Pfaffian has positive orientation. Thus $e^{M\ell}U/g^2$ and $e^{Mt}X(t)/g^2$ are at most polynomial in $N$. Also $N(1/n-1/H)\to1$. Equations (1)–(2) make the absolute row error, divided by $g^2e^{-Mt}$, exponentially small with upper rate $-4$ at the stated speed. All six target rows in these units are bounded by a polynomial by their exact Gram identities.

For the denominator choose $p<p'<1/528$, $L'=\lfloor\beta^{p'}\rfloor$. The [actual matrix secant bound](../reviews/positive_endpoint_window_scope.md) gives $\lambda\ge c_m g^2 (L')^{-6}e^{-Mt}160^{-(t-L')/L'}$. Therefore $\log(g^2e^{-Mt}/\lambda)=o(N/L)$ as an upper bound. Telescoping the independent products preserves the rate $-4$, including their common factor $Z_N^2$.

Alternatively take $s=\max(1,\lfloor L/\log^2(2+L)\rfloor)$ and $H=\lfloor(\lfloor N/2\rfloor-\ell-1)/s\rfloor$ after the alignment of $\ell$. Use $J=\lceil 2N/\sqrt{sL}\rceil$. The starting lag is $O(s)$ and the three terminal lags are at most $N/2$. Consequently exactly the same polynomial envelopes apply after multiplying by $e^{M\ell}$. Now $(N/s)(1/n-1/H)\to1$ and the same normalized rate $-4$ follows. This version uses $O(N\log(2+L)/L)$ measured gaps, all at times $O(N/\log(2+L))$. These are asymptotic degree bounds. Formula (1) gives the usable rational error at any specified finite degree.

## Accuracy on the signed strict subpole family

Take $\alpha=1$, $s=1$, a fixed disjoint $\ell$ as above and $H=N-2\ell-2$. Both anchor neighborhoods have uniformly bounded norm in divided-clover units by the fixed-gap limits on the strict subpole interval, including the reflected spin at the far endpoint. The same bound at $t$ and its neighbors follows by positive log convexity. Let $d_N$ be the supremum over the mass strip of $\max(0,\log(g^2/\lambda))$. The [physical low-energy band](../reviews/subpole_projected_spectrum.md) gives $d_N=o(N)$ and $N(1/n-1/H)\to2$. With $b_N=\sqrt{N(1+d_N+\log N)}$, take $J=\lceil\sqrt{N b_N}\rceil$. This degree is $o(N)$ and the upper logarithmic rate of the normalized two-product error is at most $-2$ at speed $b_N$. This degree uses the physical Gram floor and need not be explicit in $N$.

## Reconstruction directly from the two-history products

There is also a scalar version using the shorter-gap numerator or determinant itself. In each term of the product use the two independent positive transfer measures expanded from the original rows at their respective starting offsets. Their tensor product advances one stride by $(R_1 R_2)^s$. Apply (1) to $y=(\alpha^2 R_1R_2)^s$. The weighted mass of each such pair is at most $U^2$, because $1+u v\le(1+u)(1+v)$ for the two nonnegative weighted endpoint factors. Each shifted product is consequently reconstructed with the same $a_k$ as in (2), with $\alpha$ replaced by $\alpha^2$. The coefficients come outside the two integrations only after the two rows have been multiplied at the same short gap. Taking absolute coefficients in the row identities above gives
$$
 \left|\frac{P(t)}{Z_N^2}-
 \sum_{\substack{0\le k\le J\\\mathrm{measured\ gaps}}}
 a_k\alpha^{2s(k-n)}\frac{P(\ell+sk)}{Z_N^2}\right|
 \le 24\,U^2\alpha^{-2sn}\,
   \sup_{y\ge0}\frac{|y^n-C_{n,J}(y)|}{1+y^H}.
$$
The fitting determinant obeys the same bound with constant $12$. Here $24=4\cdot3+4\cdot3$ and $12=2\cdot3+2\cdot3$. This version exploits any cancellation already certified in the short-gap products. The positive-endpoint rate $-4$ and strict-subpole rate $-2$ above still hold in the same physical normalization.

For the sign scale $Z_N^2p_+(t)p_-(t)$ the positive-endpoint rate also holds for every $0<p<1/352$. Choose $p<p'<1/352$ and $l=\lfloor\beta^{p'}\rfloor$. For each spin the [positive-endpoint comparison](../reviews/positive_endpoint_window_scope.md) gives $p_\sigma(l)\ge c_m g^2l^{-4}e^{-Ml}$ and $e^{Ml}p_\sigma(2l)/p_\sigma(l)\to1/16$. The full projected norm has the leading dominant-plane weight in both spins. Positivity of its transfer measure makes $\log p_\sigma$ convex. For $t\ge2l$ it follows that
$$
 p_\sigma(t)\ge c_m g^2 l^{-4}e^{-Mt}17^{-(t-l)/l}.
$$
The logarithmic loss from both factors is $o(N/L)$. Equations (1) and (2) and the direct product estimate therefore give upper rate $-4$ for either sampling stride in this normalization as well.

The sign test applies to intervals for the unrestricted integrated input rows. The two [Lean declarations](../OctoberShortTimeWard.lean) check integration of a pointwise remainder and transfer of a certified positive margin under the normalized October kernel on two independent histories. The polynomial estimate and its physical envelopes are the analytic inputs above. [Identical clean and release objects and axiom reports](../short_time_ward_receipt.json) · [Independent analytic review](../reviews/short_time_reconstruction_scope.md)

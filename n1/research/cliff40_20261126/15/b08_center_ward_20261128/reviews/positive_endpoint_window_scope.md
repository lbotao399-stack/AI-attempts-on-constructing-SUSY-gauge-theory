# Positive-endpoint comparison on growing time intervals

Independent AI review for Issue #149 by OpenAI Codex, input `0865048232b2520825be6308e87ded2d385974dc`. Fix $m=1/2592$, $M=\log(1+m)$, $h=\sinh M$ and $g^2=4/\beta=K/\log N$, $K>0$. The comparisons below use the unrestricted positive Wilson–Majorana measure and the original projected clovers. [Previous quantitative proof](positive_endpoint_quantitative_window.md) · [Source threshold weights](positive_endpoint_threshold_weights.md)

**Raw open-box estimates.** Take box side $b=\lceil\beta^{1/44}\rceil$, absolute test coefficient $|s|=\beta^{-1/88}$, truncation radius $T=\sqrt{C_m\log\beta}$, and probe diameter $H\le C_m(\beta^{1/100}+\log\beta)$. The retained upper-box link radius $Cb^4\sqrt{\log\beta/\beta}$ and the lower-clamp radius $b^7/\sqrt\beta$ tend to zero. In the order upper cubic, upper Haar, lower cubic, lower Haar, and boundary, the five powers of decay in the per-site log comparison are

$$
\frac5{22},\quad\frac9{11},\quad\frac1{44},\quad\frac{15}{22},\quad\frac1{44}.
$$

The lower clamp probability is at least $e^{-Cb^3\log b}$ before subtracting $Cb^4e^{-cb^6}$. The upper discarded tail still has arbitrary exponent $D$ per $b^4\log\beta$, since $|s|T^2=o(1)$. These are precisely the two error comparisons required by the [open-box pressure proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md).

Divide the raw error and the per-site entropy $O_m(\beta^{-1/15})$ by $|s|$. The resulting powers of decay are $1/88$ and $73/1320$. The finite-rank Gaussian coupling $T/\sqrt b$, Gaussian concentration $|s|T^2$, and boundary loss $T^2(H+1)/b$ have powers $1/88,1/88,7/550$ respectively, up to powers of $\log\beta$. Each translated test uses only two face variables after linearization, so the bounded overlap in the Gaussian estimate is uniform in $H$. The transported-plaquette nonlinear error $CT\sqrt\beta(H+1)b^8\log\beta/\beta$ has power $339/1100$. The mesh error $CT(N^{-1/2}+H/N)^{1/2}$ and the discarded clover tails are smaller. This proves the two-clover comparison with error $C_m\beta^{-1/88}(\log\beta)^C$, uniformly in the stated diameters.

**Summing the free inverse.** In the infinite spatial Fourier representation at positive time $u$, the free massive inverse multiplied by $e^{Mu}$ has matrix multiplier $A(k)e^{-u(E_{\rm f}(k)-M)}$, with a smooth bounded residue $A$ including its first two derivatives. Indeed if $a=1+m+\sum_{i=1}^3(1-\cos k_i)$ is the spatial Wilson diagonal at spatial momentum $k$, then

$$
\cosh E_{\rm f}(k)=\tfrac12\left(a+\frac{1+\sum_{i=1}^3\sin^2 k_i}{a}\right).
$$

Since $a\ge1+m>1$, the contribution $a+1/a$ is strictly increasing. The minimum is unique at zero, $E_{\rm f}-M\ge c_m|k|^2$ on the centered Brillouin cube, $|\nabla E_{\rm f}|\le C_m|k|$, and all second derivatives are bounded. The pole residue has a denominator bounded below by a positive multiple of $\sinh M$. For $r=0,1,2$ differentiation under this Gaussian bound gives the $L^2$ norm of each order-$r$ derivative of the multiplier at most $C_m(1+u)^{r/2-3/4}$. In Cauchy–Schwarz for its Fourier coefficients use the square weight $(1+|x|^2/(1+u))^2$, with $x\in\mathbb Z^3$. The square root of the sum of the reciprocal weights is at most $C(1+u)^{3/4}$. Scaled Parseval bounds the weighted coefficient norm by $C_m(1+u)^{-3/4}$. Their product is uniform in $u$.

Therefore the two-clover expectation error times the free inverse can be summed over sinks with this uniform factor, even though the color transport of the two leaves can depend on the sink. The interacting inverse replacement retains the full $H^6\sqrt{\log(H+2)/\beta}$ cost, of power at least $11/25$ up to logarithms. The spatial truncation and the resolvent guard cost $C_m\beta^{-2}$ in the same units. This gives an entry error of $C_m\beta^{-1/88}(\log\beta)^C$ for $e^{Mu}G_\sigma(u)/g^2$ and both centered neighboring lags when $H$ is chosen above $C_m(u+\log\beta)$.

**Ward signs and the transfer secant.** At $u\to\infty$, the leading free amplitude in each spin projection has a strictly positive limit after multiplication by $u^4e^{Mu}$. For $u\le\beta^p$, $p<1/352$, the entry error times $u^4$ tends to zero, also at $u\pm1$. The normalized residuals in the source's algebra therefore vanish. In units of $2 Z_N^2 p_+p_-$, with $p_\sigma$ the full Gram quadratic form on $(1,1)$, the numerator tends to $h^2$ and the fitting determinant tends to $h$. Both signs are positive and $P/\widehat\delta\to h$. Recovering their first-order quotient correction from these absolute errors costs $u^5$ and holds for $p<1/440$.

Take $l=\lfloor\beta^{p'}\rfloor$, $0<p'<1/528$. At both $l$ and $2l$ multiply the smaller plane coordinate by $l$ and normalize the Gram by $l^4e^{Mu}/g^2$ at its respective time $u$. The scaled error is at most $C_m l^6\beta^{-1/88}(\log\beta)^C=o(1)$. In these same coordinates and up to one common positive factor the limiting matrices are

$$
\begin{pmatrix}1&2/h\\2/h&5/h^2\end{pmatrix},
\qquad \frac1{16}\begin{pmatrix}1&1/h\\1/h&5/(4h^2)\end{pmatrix}.
$$

Their generalized eigenvalues in second-over-first order are $(9\pm\sqrt{65})/128$. The smaller exceeds $1/160$, so the finite-$N$ ratio of every positive directional moment at $2l$ to its value at $l$ exceeds $e^{-Ml}/160$. Log convexity of that same moment gives, for $2l\le t\le\lfloor N/2\rfloor$,

$$
G_\sigma(t)\ \ge\ c_m g^2 l^{-6}e^{-Mt}\,160^{-(t-l)/l}\, I_2 .
$$

At $t=N/3$ and $0<p<p'<1/528$ the resulting loss in the logarithm after removal of $e^{-Mt}g^2$ is $o(N/\beta^p)$. This lower bound holds for every direction of the original Gram.

**True ground energies.** For the leading magnetic diagonal alone the $2l$ to $l$ normalized ratio tends to $1/16$ whenever $0<p'<1/352$. Use the even thermal period $n=2\lceil N^6/2\rceil$ so the midpoint trace argument applies also on odd spatial cutoffs. Repeating the pressure, clover and guard comparisons on $N^3\times n$ retains the above powers. The exponentially small spin-seam costs carry at most a polynomial volume factor, the Fock dimension per spacetime site costs $6\log2/n$, and all Fourier mesh sizes are bounded by $2\pi/N$. Convexity to $n/2$ bounds the magnetic moment there below by $c_mg^2l^{-4}e^{-Mn/2}17^{-(n/2-l)/l}$. Its upper bound by $C_m\sqrt{p_-(n)}$, where $p_-(n)$ is the odd thermal probability, follows from the ordered magnetic norm. Insert this lower bound for $p_-(n)$ in the [one-step trace estimate](positive_endpoint_quantitative_window.md#upper-rate-for-the-true-evenodd-ground-energy-difference). For the top even and odd transfer eigenvalues $\Lambda_+,\Lambda_-$ it gives

$$
0\le\log(\Lambda_+/\Lambda_-)-M
\le \frac{\log17}{l}
+O_m\!\left(\frac{(1+\beta)N^3+|\log g|+\log(l+1)}{n-1}\right).
$$

Choosing $p<p'<1/352$ proves the upper excess is $o(\beta^{-p})$. The positive lower bound at speed $\beta^{-1}$ is the separate [signed winding estimate](signed_winding_scope.md). I replayed the [Clifford and radial checks](check_threshold_weights.py) and independently checked all exponents above and the two generalized eigenvalues using exact rational arithmetic.

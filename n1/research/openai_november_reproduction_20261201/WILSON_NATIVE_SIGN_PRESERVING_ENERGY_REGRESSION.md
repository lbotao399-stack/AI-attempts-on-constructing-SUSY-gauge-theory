# Native two-level energy regression with a certified sign margin

## Law and target

Use exactly the heavy $N=36$, $m=-1/2$, clocks 5/6 actual mixed Wilson fiber of the preceding packet, with exterior held fixed and $\beta=4\log 36$. The physical gauge contact between integrating $x$ and finally integrating $y$ is $C_j=E_W[D_j e_\beta(t)]$, $t=y_0$, $D_j=F_j-(I_j/I_v)F_v$. Here $dW\propto e^{\beta(5x_0+5y_0+x\cdot y)} dxdy$, $I_j=E_W F_j$ and $e_\beta(t)=5t+r(t)\ell(\beta r(t))$, $r(t)=\sqrt{26+10t}$, $\ell=I_2/I_1$. The already certified $C_j$ are nonzero. This signed quantity, including its current/vacuum denominator, is not erased.

## Shape-preserving center-even regression

With $v=t^2-1$, choose
\[
  p_1(t)=a v,\quad p_2(t)=a v+b v^2,\quad
  a=\tfrac12 e_\beta'(1),\quad
  b=\tfrac18(e_\beta''(1)-e_\beta'(1)).
\]
These are center-even features of exactly the retained adjoint link, not a new action. Their additive constant can be omitted because $E_W D_j=0$. In particular $a>0$. For the native stiffness the replay encloses $a,b$; when $b<0$ the derivative $d p_2/dv=a+2bv>0$ throughout $[-1,0]$, and the two features are monotonic in $|t|$. This is coefficient matching at the dominant cap, not a claim of global least-squares optimality.

For the tilt, take $z=\widehat v_x\cdot x$ and $\rho=1-z$. As for the preceding packet, its $s=\beta r$ law has density proportional to $e^{-s\rho}\sqrt{\rho(2-\rho)}$ on $[0,2]$. For each fixed $k$, $E\rho^k\lesssim s^{-k}$. The first, second, and third derivatives of $\ell(s)=E_s z$ are the centered second moment, centered third moment, and fourth cumulant, and therefore $O(s^{-2}), O(s^{-3}), O(s^{-4})$, respectively. Since $4\le r\le 6$, differentiating in $t$ shows that the first three derivatives of $e_\beta$ are uniformly bounded for $\beta\ge1$. On $t\ge1/2$, change variable from $t$ to $v$ and use Taylor at $t=1$. On the complement all terms are bounded while $1-t\ge1/2$. Thus the uniform pointwise remainders are
\[
|r_{\beta,1}|=|e_\beta(t)-e_\beta(1)-p_1(t)|\le C(1-t)^2,\qquad
|r_{\beta,2}|\le C(1-t)^3 .
\]
Under the actual $A$-weighted retained law, $\beta(1-t)$ has uniformly bounded fixed moments, as established in the preceding packet. For frozen degree-bounded native rows, therefore
\[
 \|\beta r_{\beta,k}\|_{L^2(\nu_{\cal H})}\le C_k\beta^{-k},\qquad k=1,2.
\]
With the exact signed contrast $D_{j,\cal H}=P_{\cal H}D_j$, the normalized *physical residual* obeys
\[
 \frac{\beta|E_W[D_{j,\cal H}r_{\beta,k}]|}{a_A}
 \ \le C_k\beta^{-k}\|D_{j,\cal H}/A_{\cal H}\|_{L^2(\nu_{\cal H})},
 \qquad a_A=E_W A .
\]
The analogous final vacuum-normalized estimate includes $a_A/|I_v|$; no estimate on it for unrestricted fields is assumed.

## Exact estimator bookkeeping

Split $C_j=E_W[D_{j,\cal H}p_k]+E_W[D_{j,\cal H}r_{\beta,k}]$. Both terms are integrated using the true Wilson marginal and transported by the exact marked pair transfer. Neither summand is declared centered or dropped. If a certified proxy margin exceeds the certified remainder, the sign of the proxy is already the sign of $C_j$; the complete estimate still carries the residual. One can treat the low-dimensional proxy as a deterministically evaluated exact interval and sample only the small residual. Coarse Stein subtraction and the source-square lift apply to that residual exactly as in the previous packet. They do not subtract a nonzero physical contact. At an unreplayed exterior, use the displayed margin condition and retain both terms when it is inconclusive.

## Finite replay

Restart the original native 35×35 cofactor interpolation and three reserve checks. Use complete tilted sphere moments with $t^2-1$ or $(t^2-1)^2$ insertion, changing only scalar indices. The coefficients $a,b$ use separately outward axial Bessel expectations of the first three powers of $z$ at $s=6\beta$. All factorial tails remain in the native signed intervals. The target comparator is the independent outward interval for each $C_j$ from the earlier radial 4-ball replay. The derivatives of both physical products are evaluated from their original six rows and signed vacuum in the same native order. Results are appended after the executable completes. All numeric claims are local to the fixed heavy native exterior; there is no ambient sign or score claim.
### Certified shape and a growing-degree extension

The independent outward axial check `check_n36_energy_regression_coefficients.mjs` encloses $a\in(2.916645039,2.916645041)$ and $b\in(-0.743626583,-0.743626581)$ at $\beta=4\log36$. Thus the one- and two-feature polynomials are strictly increasing functions of $|y_0|$ for $|y_0|>0$. This does not itself determine the signed current margin.

For faster residual reduction on this fixed-degree native family, let $p_m$ be the Taylor polynomial in $v=t^2-1$ through degree $m$, excluding the constant. It need not preserve shape globally. With $t=\sqrt{1+v}$, the same radial-ball resolvent used for the actual gauge-score interval checks analyticity and $|e_\beta(t)|\le C\beta$ on $|v|=3/4$: the principal square root has positive real part, hence $\operatorname{Re}[\beta^2(26+10t)]>0$. In the positive cap $t\ge\sqrt{5/8}$ the Taylor error is $C\beta 2^{-m}$. On the remaining sphere, the pointwise polynomial bound is $C\beta(4/3)^m$, while the original retained Wilson measure has probability at most $C\beta^{3/2}e^{-\gamma\beta}$ with $\gamma=5(1-\sqrt{5/8})>1$. Under the true $A$-law its probability bound is the square root of the Wilson bound, times a uniform fixed-degree moment factor. The $L^2$ norm of the off-cap error is therefore at most $C\beta^{11/8}(4/3)^m e^{-\gamma\beta/4}$. Setting $m=\lfloor\beta/4\rfloor$ gives exponentially small $A$-relative residual (up to polynomial factors), without changing the marked energy or its signed denominator. This bound holds only on the frozen two-fiber family with fixed degree in the existing rows; it does not assert high-dimensional closure after a macroscopic block.

### Native sign certificate (interval replay complete)

`check_n36_sign_preserving_energy_regression.mjs` replayed 1,225 original native cofactor solves plus three independent off-grid checks and exact complete-sphere fixed-point intervals. Both center-even feature sets preserve the sign of all six actual between-block physical contacts, and both original normalized products. The actual signs in native row order are `−,−,+,+,−,−`. The linear model’s rigorously bounded residual is less than 3.1% of the true magnitude, and the quadratic model’s less than 0.20%, for every row and both Ward products.

| between-block derivative | linear proxy | quadratic proxy | certified quadratic residual |
|---|---:|---:|---:|
| $\partial_\beta(P/I_v^2)$ | $+1.4949743244\times10^{-32}$ | $+1.5386047983\times10^{-32}$ | $[2.6749,3.0083]\times10^{-35}$ |
| $\partial_\beta(\widehat\delta/I_v^2)$ | $-1.1884556118\times10^{-32}$ | $-1.2231246006\times10^{-32}$ | $[-2.3203,-2.1923]\times10^{-35}$ |

Proxy columns show rounded values of the strict directed interval calculation; the residual column is an outward decimal bracket from those intervals and the earlier independent exact-score bounds. The physical residual remains strictly nonzero in both products. Only its small relative magnitude is used to certify agreement of signs; it is not set to zero. The frozen AP vectors are aligned, as in the archived source, and all results are finite-fiber at $N=36,m=-1/2,\beta=4\log36$. No ambient sign or scoring conclusion follows.

Fixture metadata: the two frozen color vectors are both (40/401)e1. The complete executable interval proof and certified nonzero residuals refer to this aligned original fixed exterior, not an ambient sign.
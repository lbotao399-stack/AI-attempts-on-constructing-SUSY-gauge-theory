# A varied resolvent acting on the four-leaf clover

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and D01.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the patch](overlap_current_flow_moments_dec24.md) and
[the twice varied field (1)–(5)](overlap_current_flow_drift_dec24.md)
through **21d7424f761b61bafae27ee4e8aeae8f9fcc42cf**.
Let $2\le h\le\sqrt\beta$ be dyadic, and $h\le R\le h^{4/3}$.
Take the actual folded auxiliary links on the support of
$\chi$, evolved for time $t\le R^2$, with $r=\sqrt{1+t}$.
In this note take $r\le h$. Use the logarithmic frame of
[heat (2)](overlap_folded_heat_dec24.md). Thus
$$
 \|X\|_\infty\le Cq/\sqrt r,\qquad
 \|\partial X\|_\infty\le Cq r^{-3/2},\qquad
 \left|\sum_{e\in I\ {\rm bonds}} X_e\right|\le Cq\sqrt{|I|}
                   \quad(1\le |I|\le h)
$$
with $q=C_0\ell^{32}/\sqrt\beta$. We use $q h\le C\ell^{32}$
and $q\sqrt h\,\ell^P=o(1)$ for each fixed $P$.

Take a deterministic spin array $f$ of maximum norm at
most one and first differences bounded by $C/h$, using
the signed spin shifts. In a fixed increasing plane $p$
put $F(x)=f(x)\otimes F_p(x)$, with no $1/g$ here. We
estimate at a single output site the covariant vector
$$
  Y=(1+h^2 A^2)^{-3} F,\qquad A=\Gamma D .                          \tag{1}
$$
All vector derivatives are in the translated chart at
the evolved field. The spin test is held fixed.

## 1. Free and interacting estimates

Let $G=(A\pm\mathrm i/h)^{-1}$, allowing either sign
independently in a product, and write
$L_j=h^{1-j}G_1\cdots G_j$ for $1\le j\le 8$.
In subscripts $\mathrm f$ denotes identity links.
Take the six factors in (1) with three of each sign.
Use counting norms with the original site metrics.
The following inequalities have a common allowed factor
$C\ell^C$ on their right sides,
$$
 \begin{aligned}
 \|L_j\|_{\infty\to\infty}+\|L_j\|_{2\to2}&\le C\ell^C h,\\
 \|L_1\|_{2\to\infty}&\le C\ell^C,\qquad
 \|L_j\|_{2\to\infty}\le C\ell^C/h\quad(j\ge2),\\
 \|G-G_{\rm f}\|_{2\to\infty}&\le C\ell^C q .
 \end{aligned}                                                       \tag{2}
$$
Use [band (1)–(4)](overlap_thermal_flow_bands_dec24.md),
blob **a3c02be89b03158744d5cc2630cf98a48339f5ed**,
for the first line and for two adjacent factors in the
second line. For one factor, put $E=A-A_{\rm f}$.
The fixed Wilson contours give $\|E\|_{p'\to p'}\le Cq$
for $p'=2,4,\infty$ by the exponentially decreasing
resolvent blocks and the changed hops. The free length-$d$
pieces of $G_{\rm f}$ have row one-norm at most $Cd$,
row two-norm at most $C/d$, and row $4/3$-norm at most
$C$ by interpolation. The same bounds hold for columns.
Their sum gives
$$
       \|G_{\rm f}\|_{2\to4}+\|G_{\rm f}\|_{4\to\infty}
                 \le C\ell
$$
by convolution, using the absolute periodization on the
spin lift. In $G=G_{\rm f}(1-EG)$ use
$\|EG\|_{2\to2}\le C qh$ to get
$\|G\|_{2\to4}\le C\ell^C$. Now
$G-G_{\rm f}=-G_{\rm f} E G$ gives the last line of
(2), hence the remaining one-factor estimate.

Let $B_f$ be the differential of $F$ at identity.
It is the linear curl with the four leaf shifts, followed
by multiplication by $f$. Each difference in the curl
can be placed **after** this multiplication by adding
an error of maximum row and column sum at most $C/h$.
The resulting differences use the signed shifts, since
the link perturbation itself is periodic. From the same
free dyadic pieces with one difference, and the bounded
free Fourier multiplier of a difference times the inverse,
$$
 \begin{aligned}
 \|L_{j,\mathrm f}B_f\|_{\infty\to\infty}
             +\|L_{j,\mathrm f}B_f\|_{2\to2}&\le C\ell^C,\\
 \|L_j B_f\|_{\infty\to\infty}
             +\|L_j B_f\|_{2\to2}&\le C\ell^C,\\
 \|(L_j-L_{j,\mathrm f})B_f\|_{2\to\infty}
                                    &\le C\ell^C q .
 \end{aligned}                                                       \tag{3}
$$
Indeed each difference of products is a sum of
$-L_i E L_{j+1-i,\mathrm f}$. Apply (2) on the left and
the free bounds on the right, also using $qh\le C\ell^{32}$.
For $j\ge3$, splitting off the last factor gives
$\|L_jB_f\|_{2\to\infty}\le C\ell^C h^{-2}$.

The four exponentials of each leaf give the finite-range
Taylor bounds
$$
 \begin{aligned}
 \|F-B_f X\|_\infty&\le Cq^2,\qquad
 \|F'-B_f\|_{p'\to p'}\le Cq\qquad (p'=2,\infty),\\
 \|L_j F\|_\infty&\le C\ell^C q,\qquad
                       \|Y\|_\infty\le C\ell^C q/h .
 \end{aligned}                                                       \tag{4}
$$
The derivatives $F''$ are bounded and change by at most
$Cq$ in each local coefficient. For $A'$ the coefficients
joining output, perturbation bond and input have summable
absolute values at any one fixed position, with an exponential
weight in their maximal separation. The same assertion with
two bonds holds for $A''$. Their changes from the free
coefficients cost a further $Cq$ with a decreased fixed
exponent. To see this, differentiate the two Wilson sign
contours, inserting a differentiated hop between inverses,
and also the twice varied hop for two derivatives. Each
inverse has exponential kernel, and a difference of two
such inverses inserts the changed stencil. Sum intermediate
positions on these fixed chains. In particular for fixed
$w$, $Z\mapsto A'[Z]w$ has two-norm operator bound
$C\|w\|_\infty$.

## 2. First variation in the actual Gaussian direction

Put $P=K_t Z$ in the notation of local moments (1).
Use $\|\cdot\|_{\infty,2}$ for the maximum over coordinates
of their second norms in the real standard normals $Z$.
By heat (6) the linear map $K_t$ has bounded two-norm
and norm $2\to\infty$ at most $Cr^{-2}$. The same two
estimates for $K_t-K_{t,\mathrm f}$ gain $C q\sqrt r$.
For the first variation at (1) we claim
$$
 \boxed{\displaystyle
       \|Y'[P]\|_{\infty,2}
           \le C\ell^C\left(h^{-3}+\frac{q}{hr}\right).}           \tag{5}
$$
For the term $h^{-1} L_6 F'[P]$ use the last estimate
following (3), the change in $F'$ from (4), and (2).
The cost is $C\ell^C(h^{-3}+q h^{-2})$.
A varied inverse gives $-h^{-1}L_i A'[P]L_j F$
with $i+j=7$. For $i\ge2$ use the $2\to\infty$ bound
on $L_i$, the two-norm operator bound on
$Z\mapsto A'[K_t Z] L_jF$ and (4). For $i=1$ denote
that last map by $T$. It satisfies
$$
              \|T\|_{2\to2}\le C\ell^C q,\qquad
              \|T\|_{2\to\infty}\le C\ell^C q r^{-2}.
$$
In $G_{\rm f}T$ use the free pieces of lengths $d\le r$
in row one-norm, gaining the sum $Cr$. For $d>r$ use
row two-norm, with sum $C/r$. The difference in (2)
costs $C\ell^C q^2\le C'\ell^{C'}q/r$. This proves (5),
since the row two-norm is the root of the contracted first
square, with a fixed component factor for vector outputs.

## 3. Mean of the second variation

The contraction of the second vector derivative obeys
$$
 \boxed{\displaystyle
       \|\mathbb E_Z Y''[P,P]\|_\infty
                                  \le C\ell^C q r^{-2}.}           \tag{6}
$$
We give the different placements of the variations.
An outside product $h^{-1}L_i$ always acts by a bounded
row sum up to $C\ell^C$. At any fixed positions a pair
of factors of $P$ costs $Cr^{-4}$ in first absolute
mean. Replacing one $P$ by $P-P_{\rm f}$, with
$P_{\rm f}=K_{t,\mathrm f} Z$, gains $C q\sqrt r$.

* For $F''[P,P]$ the expectation at flat links with
  $P_{\rm f}$ is zero by constant color rotation. Replacing
  its coefficients and the two factors gives at most
  $Cq r^{-7/2}$. A term $A''[P,P] L_jF$ costs
  $C\ell^C q r^{-4}$ by (4) and the absolute coefficient
  sums.
* For $A'[P] L_j A'[P] L_k F$, the inner factor
  $L_j A'[P] L_k F$ costs $C\ell^C q$ in
  $\|\cdot\|_{\infty,2}$ by (2) and the two-norm estimate
  on the map from $Z$. The outer $P$ costs $Cr^{-2}$.
  Use Cauchy–Schwarz on their joint expectation.
* In $A'[P] L_j F'[P]$ the contraction at identity also
  vanishes as an adjoint color vector. The free inner
  factor costs $C\ell^C r^{-2}$ in $\|\cdot\|_{\infty,2}$
  by (3) and the heat bound. The change in this inner factor
  has norm at most $C\ell^C q$. In fact the linear map
  giving the change is
  $$
     L_j(F'-B_f)K_t+(L_j-L_{j,\mathrm f})B_f K_t
                   +L_{j,\mathrm f}B_f(K_t-K_{t,\mathrm f}).
  $$
  Use (2)–(4) and the row estimate on the last difference.
  Pair the change with the actual outer perturbation.
  Pair changes in the outer $A'$ or $P$ with the free
  inner factor. The resulting bound is
  $C\ell^C(q r^{-2}+q r^{-7/2})$.

The listed terms follow by the product rule since each
inverse variation inserts one additional inverse.
The powers in the $L_i$ products then leave exactly one
overall $h^{-1}$ in each case. This proves (6) without
assuming independence of different appearances of $Z$.

For a deterministic translated increment $W$, the same
first-derivative calculation in the maximum norm gives
$$
              \|Y'[W]\|_\infty
                       \le C\ell^C h^{-1}\|W\|_\infty .             \tag{7}
$$
Indeed use (3) on $B_f$, the change $Cq$ on $F'-B_f$
and (4) on the input side of each varied inverse.
The last two costs are bounded by $C\ell^C/h$.
These estimates concern the full clover and the original
$D$. No assumption about the spectrum below $1/h$ enters.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

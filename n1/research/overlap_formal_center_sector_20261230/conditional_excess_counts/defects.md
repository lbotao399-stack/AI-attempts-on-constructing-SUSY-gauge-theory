# A single pair of conditioned laws suffices

Use [README](README.md), with $\mathcal I$ the full minimal index
event and $\mathcal A$ the fixed signed protected event after any
stated removals. They are held fixed through the entire calculation.
Let $T=\mathcal I,\mathcal A$ and $k=h,r$ respectively. Write
$$
 Q_T(y)=\int_T C(y)y^{-k}\,d\mu_B,\qquad
 P^T_y=\mathbf1_T C(y)y^{-k}\,d\mu_B/Q_T(y).
$$
At zero use the continuous divided integrand $H_k$. Take
$t=(a\rho^2)^{r/2}$ and parameterize the downward sweep by
$x=1-(y/t)^2$. The quantities of interest are
$$
 D=\int_0^t(m_{\mathcal I}-m_{\mathcal A})\,dy/y,\qquad
 D_+=\int_0^t(m_{\mathcal I}-m_{\mathcal A})_+\,dy/y,\qquad
 m_T(y)=\mathbb E_{P^T_y}(n(y)-k).
$$
The positive part is taken **after** subtracting the means.

## 1. Kramers pairs and a polynomial at one common endpoint

Use the chirality opposite the sign of the index on each field
and choose either fixed chirality at zero index. The $3V$ quaternion
eigenvalues $a_i$ of the compression of $D^\dagger D$ to this
chirality are in $[0,1]$. Count one per complex doublet. Then
$$
 y^{-k}C(y)=\prod_i\max(a_i,y^2),\qquad
 n(y)-k=2\#\{i:a_i\le y^2\}\quad(0<y<1).                          \tag{C1}
$$
Indeed nonreal conjugate eigenvalues of $D$ come with identical
even multiplicity exchanged by $\Gamma$. Each chirality sees half
of the combined complex multiplicity at that squared height.
If $s$ skew slots vanish, $(s-k)/2$ quaternion zero modes occur
on the chosen chirality. Unit factors have no effect. See
A/spectral_mass §§1–3, F/anchors 25–52 and PI/determinant (D5).
In particular **no accidental kernel is projected out**.

Under $P^T_t$ define the cut defects
$$
 d_i(x)=\min(x,(1-a_i/t^2)_+),\qquad
 F_T(z,x)=\mathbb E_{P^T_t}\prod_i(1-zd_i(x))
         =\sum_{j=0}^{3V}(-z)^j b_{T,j}(x).
                                                                    \tag{C2}
$$
Thus $b_{T,j}$ is the mean $j$-th elementary symmetric function.
Only a single law per event is used. The density includes the exact
hard product and the original gauge weight. For interpretation,
given the spectrum activate one independent uniform mark per
quaternion line if it falls below $d_i(x)$. $F_T(1,x)$ is the
annealed probability of no activation. This construction asserts
no independence among the spectral lines under the gauge law.

Pointwise the factor for a zero line is $1-x$ at $z=1$.
For all lines the product at $z=1$ is precisely the divided floor
at $y$ over that at $t$. Consequently $F_T(1,x)=Q_T(y)/Q_T(t)$,
which is positive even at $x=1$ after integration. Put
$G(x)=\log F_{\mathcal A}(1,x)-\log F_{\mathcal I}(1,x)$.
The integral form of PI/odds (O1) now gives
$$
       D=G(1),\qquad
       D_+=\int_0^1(G'(x))_+\,dx,\qquad
       G'=\frac{m_{\mathcal I}(y)-m_{\mathcal A}(y)}{2(1-x)}
                      \quad\text{almost everywhere}.                 \tag{C3}
$$
Each $b_{T,j}$ is absolutely continuous and increasing in $x$,
by the piecewise linear formula and finite products. The log
derivative presents no convergence issue at fixed cutoff since
the endpoint value of each $F_T(1,\cdot)$ is strictly positive.

Write $\|f\|=|f(0)|+\int_0^1 |f'|$ on absolutely continuous
functions. This norm dominates the sup norm and is submultiplicative.
For the latter claim insert $|f(0)|+\int_0^x|f'|$ in the product
rule and likewise for $g$, then integrate. This is a Banach
algebra by the initial-value and derivative representation.
In particular the norm of $b_{T,j}$ is its **single endpoint**
value at one. Logarithms of functions of the form $1+w$ with
$\|w\|<1$ have their usual convergent series. These facts give
control of the positive-part integral as well as its signed value.

## 2. A finite truncation with exponentially small absolute error

Use the input pressure and tube bounds in PI/diffuse (F1) and §2,
including their conditions. Here and below $\mathcal A$ contains
the protected tube up to null sets, as guaranteed for the residual
in [README](README.md) by PI/boundary (F6).
Let $b=b_*$ be the R/pressure comparison floor,
$M=V\beta^{-3-1/100000}$,
$\Lambda=\log(b/t)=(r/2+o(1))\log N$ and
$J=\lceil M/\log N\rceil$. For $K=\#\{i:a_i\le t^2\}$,
$$
 \log \mathbb E_{P^T_t} e^{2\Lambda K}
       \le\log[Q_T(b)/Q_T(t)]\le o(M),\qquad
       e^{-o(M)}\le F_T(1,1)\le1.                                   \tag{C4}
$$
The first inequality follows by multiplying slot ratios.
For the second use $b^k Q_T(b)\le\int C(b)\,d\mu_B$ and
$b^k Q_T(0)\ge e^{-o(M)}\mathcal M_0$ by the minimal and
protected lower comparisons, respectively. In particular
$\mathbb E_{P^T_t} K=o(J)$. The estimate in (C4) uses the
actual protected lower integral. Merely knowing nonzero support
would not give this relative estimate.

Truncate the sum (C2) at $J$ to obtain $F_T^{[J]}$. Then
$$
 \left\|\log F_T^{[J]}(1,\cdot)-\log F_T(1,\cdot)\right\|
             \le e^{-(r-o(1))M}.                                    \tag{C5}
$$
Indeed for $R=e^{2\Lambda}-1$,
$$
 \sum_{j\ge0}R^j\|b_{T,j}\|
       \le\mathbb E_{P^T_t}(1+R)^K\le e^{o(M)}.
$$
The omitted norm at one is therefore at most
$R^{-J-1}e^{o(M)}=e^{-(r-o(1))M}$. Since $F_T(1,\cdot)$ decreases
from one, its reciprocal has norm $1/F_T(1,1)\le e^{o(M)}$.
Multiply the omitted difference by this reciprocal before taking
the log series. This proves eventual positivity and (C5).

Thus **both** readings in (C3) are recovered with this absolute
precision from a finite set of joint occupations measured only
at the top floor. Errors add under the subtraction, and positive
part is one-Lipschitz. $J$ diverges, and alternating sums in (C5)
can be ill-conditioned. The next result gives a different test
using connected quantities.

## 3. Low-order matching and a single-sector condition

Compute signed connected coefficients from (C2) separately in
each law, without taking logarithms of measured small probabilities.
Use the recursion, with $f_j=(-1)^j b_{T,j}$,
$$
  g_{T,j}=f_j-\frac1j\sum_{i=1}^{j-1} i g_{T,i} f_{j-i}.
                                                                    \tag{C6}
$$
These are the formal coefficients of $\log F_T(z,\cdot)$ by
multiplying the derivative by $F_T$. For $U_l=\sum_i d_i^l$
they start with
$$
 g_1=-\mathbb E U_1,\qquad
 g_2=\tfrac12(\operatorname{Var} U_1-\mathbb E U_2).
$$
The second term already measures cancellation between variation
of the spectrum in the conditioned gauge ensemble and exclusion
on each individual line. Higher terms are given by summing
$$
 \frac{(-1)^p}{p!}\!
 \sum_{l_1+\cdots+l_p=j,\ l_i\ge1}
 \frac{\operatorname{cum}(U_{l_1},\ldots,U_{l_p})}{l_1\cdots l_p}
 \qquad (1\le p\le j)
$$
by formal expansion of the product and the ordinary joint cumulant
definition. None of these expressions uses the measure at $y=0$.

Choose a radius $R$ between $4$ and $\beta^4$ and put
$$
 J_R=\lceil R M/\log N\rceil,\qquad
 K_R=\lceil 5\log N/\log R\rceil .
$$
Eventually $K_R<J_R=o(V)$ even at the two extremes. Test the higher connected coefficients **within each sector**
through order $J_R$ by requiring
$$
          \sum_{j=2}^{J_R} R^j\|g_{T,j}\|
                    \le J_R\log R/8 .                              \tag{C7}
$$
This is an additional hypothesis. The term left out at $j=1$
already satisfies $R\|g_{T,1}\|\le R\,\mathbb E K=o(J_R)$ by
(C4). Under (C7) one has
$$
 \left\|\log F_T(1,\cdot)-
             \sum_{j=1}^{K_R}g_{T,j}\right\|
   \le C J_R\log R\, R^{-K_R-1}+e^{-c J_R\log R}=o(1).              \tag{C8}
$$
In particular it suffices to compare the two laws through
$O(\log N/\log\beta)$ orders if $R=\beta$. This still requires
the individual estimate (C7) to the higher order stated.

To prove (C8), write $P(z)=\sum_{j=1}^{J_R} z^j g_{T,j}$ and
$B=\sum_{j=1}^{J_R} R^j\|g_{T,j}\|\le J_R\log R/5$ eventually.
The exponential series $\exp P$ and $F_T$ agree through degree
$J_R$ by (C6). The sum of the radius-weighted norms of the
exponential coefficients is at most $e^B$ by the series and
submultiplicativity. That of $F_T$ is at most
$$
 \mathbb E (1+R)^K
 \le (\mathbb E e^{2\Lambda K})^{\log(1+R)/(2\Lambda)}
 \le e^{o(J)\log(1+R)}
$$
by Hölder and (C4). Evaluate both tails at one, at cost
$R^{-J_R-1}$ times these bounds. Multiplying the difference
by $\exp(-P(1))$ costs at most $e^B$. The resulting error has
norm at most $e^{-c J_R\log R}$. Take the convergent log series
and discard orders above $K_R$, costing at most $BR^{-K_R-1}$.
This proves (C8) without assuming the original polynomial has
a large zero-free disk or summing an infinite measured hierarchy.

One explicit sufficient comparison is
$$
 \sum_{j=1}^{K_R}
      \left\|g_{\mathcal A,j}-g_{\mathcal I,j}\right\|\le C .        \tag{C9}
$$
By (C8) this yields $D_+\le C+o(1)$, irrespective of whether
the two individual integrated counts stay bounded. For just
the signed upper estimate on $D$, under (C7) it suffices that
$\sum_{j\le K_R}(g_{\mathcal A,j}(1)-g_{\mathcal I,j}(1))\le C$.
Only scalar coefficients at $x=1$ are then needed, and (C7) may
also be taken with absolute values there. For an estimate of
$D_+$ the full variation control is important.

These are tests on one measurement height in each of two distinct
laws. A bound on the **unconditioned** variance or on the raw
probabilities of each index would not verify them. For instance
the $j=1$ term alone asks for matching the mean cut deficit, up to
bounded total error, after cancellation of a possible $o(J)$
background. At $j=2$ it is the difference of the two variance
corrections that matters. The tests do not require the centers
of the unperturbed Wilson spectra to match field by field.

## 4. An alternative test by measuring spatial correlations

There is a direct sufficient cluster condition for (C7)–(C9)
that does not privilege individual eigenvectors. It is useful
even when only the endpoint $x=1$ is required. See
[spatial](spatial.md) for the local variables, their correlation
estimates and a finite recursion that also bypasses (C7).

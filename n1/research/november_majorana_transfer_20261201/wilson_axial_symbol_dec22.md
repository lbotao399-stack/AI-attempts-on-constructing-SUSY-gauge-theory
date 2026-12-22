# The Wilson axial insertion on transported low momentum rows

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and C18
at B08. Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Input main **e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f**.

## 1. Original local insertion and the row

Use $D_W(m)$, the shifts $T_\mu$ and the Wilson term $R$ of the
[axial law (4),(8),(9)](../stage30_20261124/wilson/axial_mass/center_axial_law.md)
**32ae3aa3873b45c9a7826f49e846921b4034e075**. In particular
$R=\tfrac12\sum_{\mu\ {\rm axes}}(2-T_\mu-T_\mu^\dagger)$.
Keep $D_0=D_W(0)$, $H_0^2=D_0^\dagger D_0$ and the bound
$\|D_0\|\le8$ of [the Wilson symbol §1](wilson_moving_symbol_dec21.md).
Here the mass in the action remains $m$. Only the external row uses
$D_0$. Use a central site as the origin of lifted coordinates.
For integer $r\ge2$ put $n=r^2$ and take the local axial parameter
$$
 \alpha(y)=\prod_{\mu\ {\rm axes}}(1-|y_\mu|/r)_+,\qquad
 \sum_{y\ {\rm sites}}\alpha(y)=r^4 .
$$
Here the positive part is the maximum with zero. Let $Q(y)$ carry
the full site spin-color fiber at the origin to $y$ along a shortest
coordinate path, with straight runs in fixed axis order, including
the spin seam signs. Use it on $|y|_\infty\le 2n+r+2$ and set it
to zero outside. With $N$ large enough for that box and the support
below to lift without self-intersection take the twelve columns
$$
                  \psi=(1-H_0^2/64)^n Q .                            \tag{1}
$$
This is a finite polynomial in the positive Wilson symbol. Its
output lies within radius $4n+r+2$. Near the parameter support
$\psi=1$ at identity links in the local seam frame. There is no
thermal constant mode in this assertion.

For a matrix of columns, $\operatorname{tr}_{\rm color}$ contracts
the origin adjoint color on the two sides, keeping the spin matrix.
Let $\mathcal M_r$ and $\mathcal R_r$ be the two terms
of the original anticommutator tested on (1),
$$
 \mathcal M_r=\operatorname{tr}_{\rm color}\psi^\dagger\alpha\psi,
 \qquad
 \mathcal R_r=\operatorname{tr}_{\rm color}
                    \psi^\dagger \tfrac12\{R,\alpha\}\psi .         \tag{2}
$$
The braces mean the sum of the two orders. For a polynomial in links
use $[g^j]$ for the coefficient along $U=\exp(-{\rm i}g A\cdot\sigma/2)$,
with the Pauli matrices $\sigma$ and real link angles $A$.
At each fixed $r$,
$$
 [g^0]\mathcal M_r=3r^4\,1,\qquad [g^0]\mathcal R_r=0,\qquad
 [g]\mathcal M_r=[g]\mathcal R_r=0 .                                \tag{3}
$$
Every single color generator is traceless. These are gauge-invariant
spin matrices. Their quadratic coefficients therefore depend only
on the linear curls on the finite patch, as follows also by taking
a tree frame before expansion.

Use the [thermal Schur calculation (2)–(7)](../stage45_20261128/thermal_schur_mass.md)
**214b365f1b1466a1a9c3ba459c7307dc2b97a20a**
for the vertex convention and its infinite lattice transverse
Gaussian on $\mathbb Z^4$. The one-color link covariance in
midpoint coordinates is $\Pi/\hat q^2$, where $\hat q_\mu=2\sin(q_\mu/2)$,
$\hat q^2$ is its Euclidean squared length and $\Pi$ projects
orthogonally onto the complement of $\hat q$. Colors are independent.
Use the [original coefficient](../wilson_one_loop_mass/README.md)
**8a954411ce6965136d7b3a86de3bac30eded3cf9** with
$W=\hat q^2/2$, $F=W^2+|\sin q|^2$,
$$
 \alpha_*=2G_0+4I_W
  =\int_{[-\pi,\pi]^4}
    \left(\frac{2}{\hat q^2}+\frac{4}{F}\right)
                        \frac{d^4q}{(2\pi)^4}.
$$
In the Gaussian $L^2$ norm, using the Hilbert–Schmidt norm on
the four-spinor matrices, we prove
$$
 \boxed{\big\|[g^2]\mathcal R_r-3r^4\alpha_*1\big\|_{L^2}
           \le C r^{7/2},\qquad
        \big\|[g^2]\mathcal M_r\big\|_{L^2}\le C r^{11/2}.}          \tag{4}
$$
Only the finite polynomial coefficient is calculated here. Its use
in the signed law requires a separate argument.

## 2. First variation of the relaxed section

Write $D_{\rm f}=D_0(1)$, using the argument $1$ for identity
links, and $D_j=[g^j]D_0$ for $j=1,2$. On the infinite lattice
$D_{\rm f}$ has symbol $W+{\rm i}\gamma\cdot\sin q$ and
$D_{\rm f}^\dagger D_{\rm f}=F1$. Write $p=1-F/64$ also for
the scalar convolution. It satisfies $0\le p\le1$ since
$F=2W+2\sum_{\mu<\nu\ {\rm planes}}(1-\cos q_\mu)(1-\cos q_\nu)
\le64$. We may use the full coordinate paths on the infinite
lattice in all coefficient calculations near the support of $\alpha$,
by propagation range two per step.

The convolution kernels at $y\in\mathbb Z^4$ obey, for each fixed
positive integer $b$ and $j\ge0$,
$$
 |p^j(y)|+\sqrt{1+j}\,|\partial p^j(y)|
 \le C_b(1+j)^{-2}
               \left(1+\frac{|y|}{\sqrt{1+j}}\right)^{-b},          \tag{5}
$$
where $\partial$ is any forward or backward difference. Indeed
$F\ge\hat q^2$, the first derivative of $p$ is bounded by $C|q|$
and higher ones are bounded. In a derivative of order $k$ of $p^j$,
if $l$ factors are hit with $h$ single hits, $2l-h\le k$.
For $j\ge2k+1$ the corresponding integrand is bounded by
$C_k j^l|q|^h e^{-cj|q|^2}$. Its integral is at most
$C_k j^{k/2-2}$. A difference multiplier adds $j^{-1/2}$,
also if differentiated since then at least one derivative is spent.
Integrate by parts $b$ times on the largest coordinate, or use
the direct integral. The finitely many smaller $j$ have bounded
support. This gives (5), also for $D_{\rm f}p^j$ and
$D_{\rm f}^\dagger p^j$ in place of $\partial p^j$.

For $B=[g]Q$, the Gaussian norm of $B(y)$ is at most $C\sqrt{|y|}$.
Indeed a path current on one run of length $d$ has squared
Fourier norm integrating to $d$ in its running coordinate.
On dropping $\Pi$, the integral of $1/\hat q^2$ in the other
three coordinates is bounded uniformly. Add the four runs by
Cauchy–Schwarz. Also
$\operatorname{Herm}([g^2]Q)=-B^\dagger B/2$ by the unitary path,
where $\operatorname{Herm} X=(X+X^\dagger)/2$.

Put $V=D_1 1$ on the constant columns, and write $\psi_j$ for
(1) after $j$ steps. Denote its first variation by $\phi_j$.
Differentiating the finite recursion gives
$$
 \begin{aligned}
 \phi_j &=p^j B-\tfrac1{64}
      \sum_{0\le l<j\ {\rm filter\ steps}}p^lD_{\rm f}^\dagger V
          =p^j B-(1-p^j)D_{\rm f}^{-1}V,\\
 D_{\rm f}\phi_j+V&=D_{\rm f}p^j B+p^j V .                           \tag{6}
 \end{aligned}
$$
The inverse in this expression is always multiplied by the indicated
zero or a difference. The first line is a finite polynomial on all
fields. In particular the massless inverse applied to $V$ alone
is not used as a random field.

Let $L_i$ be the adjoint generator given by cross product with the
$i$th unit vector in the original Pauli frame. In midpoint variables
the coefficient of $A_\mu^i(q)$ in $V$ is
$L_i[\gamma_\mu\cos(q_\mu/2)-{\rm i}\sin(q_\mu/2)]$ by the forward
and backward hops. The sine part vanishes on the transverse law.
The covariance matrix of $V$ is bounded by $C/\hat q^2$.
For $0\le j\le n$ write $w(y)=1+\sqrt{|y|}+\sqrt r$. Equations
(5)–(6) give, in any fixed finite Gaussian $L^k$ norm,
$$
 \|\phi_j(y)\|_{L^k}\le C_k w(y),\qquad
 \|(D_{\rm f}\phi_j+V)(y)\|_{L^k}\le
                               C_k w(y)/\sqrt{1+j}.                 \tag{7}
$$
For $p^j B$ use (5) and the run bound, costing
$C_k(1+\sqrt{|y|}+(1+j)^{1/4})$ before a derivative. For the
stationary parts in (6) the squared costs are bounded by constants
times the respective integrals
$$
 \int_{[-\pi,\pi]^4}\frac{\min(1,j|q|^2)^2}{|q|^4}\,d^4q
       \le C\log(2+j),\qquad
 \int_{[-\pi,\pi]^4}\frac{e^{-cj|q|^2}}{|q|^2}\,d^4q
       \le C/(1+j).
$$
Use Gaussian moments for higher powers. For $|y|_\infty\le r+1$
the first-order forward bond field in $(T_\mu-1)\psi_n$ thus
differs in $L^k$ by at most $C_k/\sqrt r$ from the stationary field
$$
        Z_\mu=L_{A_\mu}-\partial_\mu D_{\rm f}^{-1}V .               \tag{8}
$$
Here $L_{A_\mu}$ is cross product by the angle on the bond and
$\partial_\mu$ is the free forward difference. The path remainder
is $\partial_\mu p^n B$. The remaining stationary error has
variance at most $C/(1+n)$ since
$\|\partial_\mu D_{\rm f}^{-1}\|$ is bounded in momentum.
The backward bond has the negative field translated by one step.

## 3. The quadratic contact and its fluctuation

In (8) the gradient has midpoint multiplier $\mathrm i\hat q_\mu$.
Its cross term with the angle vanishes after summing over axes in
the mean by transversality. Use $\sum_{i\ {\rm colors}}L_i^\dagger L_i=2\,1$,
$(D_{\rm f}^{-1})^\dagger D_{\rm f}^{-1}=1/F$ and the Clifford
anticommutator against the symmetric covariance. The full matrix mean is
$$
 \begin{aligned}
 \tfrac12\sum_{\mu\ {\rm axes}}\mathbb E Z_\mu^\dagger Z_\mu
 &=\left(3G_0+
   \int_{[-\pi,\pi]^4}
        \frac{\sum_{\mu\ {\rm axes}}\cos^2(q_\mu/2)\Pi_{\mu\mu}}
              {F}\frac{d^4q}{(2\pi)^4}\right)1,\\
 \sum_{\mu\ {\rm axes}}\cos^2(q_\mu/2)\Pi_{\mu\mu}
 &=4-\hat q^2/4-|\sin q|^2/\hat q^2=4-F/\hat q^2 .
 \end{aligned}                                                       \tag{9}
$$
The two contributions are $3G_0$ and $4I_W-G_0$.

Every real or imaginary entry of (8) has spectral covariance
bounded by $C/\hat q^2$, including cross entries by Cauchy–Schwarz.
The sum of squared correlation entries over displacements of length
at most $C_0 r$ is at most $C(1+\log r)$. Indeed cut at $|q|=1/r$.
The inner part costs $C/r^2$ per Fourier coefficient. For the outer
part use Parseval and integrate $C/|q|^4$. By the two cross pairings
in Wick's rule the variance of the sum with weights $\alpha$ of
any centered quadratic in (8) and its nearest translates is at
most $C r^4(1+\log r)$. Replacing the stationary fields by the
actual first variations costs $C r^{7/2}$ in $L^2$ by (8) at
$k=4$ and summing the weights.

## 4. The difference of the axial parameter

For $S(y)=\psi(y)^\dagger\psi(y)$ let $R_{\rm f}$ act on matrix
entries by the free Wilson difference. The local anticommutator
in (2) before the color trace equals
$$
 \sum_{y\ {\rm sites}}\alpha(y)
   \left[\tfrac14\sum_{\substack{\mu\ {\rm axes}\\
                      \epsilon=\pm1\ {\rm orientations}}}
    \big((T_\mu^\epsilon-1)\psi\big)(y)^\dagger
    \big((T_\mu^\epsilon-1)\psi\big)(y)
                  +\tfrac12(R_{\rm f}S)(y)\right].                 \tag{10}
$$
For each oriented neighbor this follows by expanding the square
and using unitarity. The second term cannot be dropped for a local
parameter. For the chosen product tent,
$\sum_{y\ {\rm sites}} |(R_{\rm f}\alpha)(y)|\le 8r^2$,
since the absolute second difference in one dimension sums to $4/r$.

To bound $[g^2]S$ write $\zeta_j=[g^2]\psi_j$. At every contributing
site the exact second coefficient recursion gives
$$
 \zeta_n=p^n[g^2]Q-\tfrac1{64}
 \sum_{0\le j<n\ {\rm filter\ steps}}p^{n-1-j}
 \left[D_{\rm f}^\dagger(D_1\phi_j+D_2 1)
                   +D_1^\dagger(D_{\rm f}\phi_j+V)\right].           \tag{11}
$$
In $[g^2]S$ only $\zeta_n+\zeta_n^\dagger$ and
$\phi_n^\dagger\phi_n$ occur. The path term contributes at most
$C r$ in $L^2$ for $|y|_\infty\le r+1$ by (5) and the identity
after (5), using the real scalar kernel. So does the last square.
The two terms of (11) with a summation cost, by (5),(7) and
Hölder in the Gaussian law, at most
$$
 C\sqrt r\sum_{0\le j<n\ {\rm filter\ steps}}
       \left((n-j)^{-1/2}+(1+j)^{-1/2}\right)
                      \le C' r^{3/2} .
$$
Indeed the local coefficients of $D_1,D_2$ have bounded fourth
moments. The $L^1$ sums of the absolute kernels in (5) against
$w(y-z)$ cost at most $C\sqrt r$ on this region, with the extra
inverse square root for the differenced kernel. This estimate
uses the second line of (6) before summing, so the apparently
undifferentiated second-order term does not cost $n$.

Move $R_{\rm f}$ onto $\alpha$ in (10). The resulting $L^2$ error
is at most $C r^{7/2}$. The same estimate on $S$ with $\alpha$
itself gives the second bound in (4). Apply (9) to the two
orientations in (10) and perform the color trace to finish (4).

[Finite checks](check_wilson_axial_symbol_dec22.py) test (9) with rational
half angles and the tent weights with integers. Matrix checks modulo
65537 test (10), (11) and the Majorana transposition with both seam
signs on finite arrays. They do not test the uniform estimates.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

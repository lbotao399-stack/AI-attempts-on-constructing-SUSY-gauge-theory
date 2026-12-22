# Retaining a positive density under many independent angular changes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c0001bf75afa5c59438854d0cd6b30c7f4a97ce7**.

## 1. Finite products and the loss to avoid

Let there be $n\le N^c$ commuting real translations $g_y$ with
parameter $y\in\mathbb R^n$. We use only the local orbit of a
field $U$. Use a nonnegative scalar $F$ there. Near the point
consider expressions
$$
 F(g_y U)=\sum_{\substack{v\\\mathrm{terms}}}
       e^{\mathrm i\omega_v\cdot y} f_v(g_y U).                     \tag{1}
$$
There are at most $N^c$ terms. Each frequency is real,
$|\omega_{v,i}|\le c$, with at most $d$ nonzero coordinates
for a fixed integer $d$. The coefficients are smooth, possibly
complex. On changing the base point to $g_s U$ each term uses
the same frequency, absorbing $e^{\mathrm i\omega_v\cdot s}$
in the coefficient and its subsequent Taylor polynomials.
The coefficients before this phase have derivative tensors
in the angular variables satisfying, at every fixed order $k$,
$$
 \left(\sum_{\substack{|I|=k\\\mathrm{ordered\ coordinate\ lists}}}
             |\partial_I f_v|^2\right)^{1/2}
       \le C_k N^c\lambda^k,\qquad \lambda=N^{-a},\quad a>0.        \tag{2}
$$
The empty list is included at zero. The same $c$ works at all
orders. We require these bounds at the base point and on moves
of any fixed number of coordinates by at most $N^{2u}$ each,
where $0<4u<a$. All fields and windows in the application
will have fixed margins for the moves. No estimate at a point
obtained by changing all $n$ coordinates is needed.

Choose $T=N^u$ and a fixed truncation order $M$. Form the
polynomial with phases
$$
 P_U(y)=\sum_{\substack{v\\\mathrm{terms}}}
       e^{\mathrm i\omega_v\cdot y}
        \sum_{\substack{0\le k\le M\\\mathrm{Taylor\ orders}}}
                 \partial^k f_v(U)[y,\ldots,y]/k! .
$$
The contraction here is evaluation of the derivative on $k$
copies of the same vector. We need a smooth measure of the
size of $P_U$ which changes slowly along each translation.
A direct bound on the second power of a random Taylor term
can lose a factor $n$ already on the polynomial
$n^{-1/2}\sum_{i\ {\rm coordinates}}y_i^2$.

## 2. A norm with zero moments

Let $\rho_T$ be probability on the line with density proportional
to $T^{-1}\exp(-\sqrt{1+(y/T)^2})$. Use the real polynomial $q_M$
of degree at most $M$ satisfying
$$
 \int q_M(z)p(z)\,d\rho_1(z)=p(0)
        \qquad(\deg p\le M).
$$
Its coefficient system is invertible by strict positivity of the
moment Gram matrix. Write $L f=\int f(y)q_M(y/T)\,d\rho_T(y)$.
In one coordinate take the Hilbert norm
$$
                 \|f\|_*^2=|Lf|^2+\|f-Lf\|_{L^2(\rho_T)}^2 .
$$
It is equivalent to the probability norm with constants depending
only on $M$, by Cauchy–Schwarz and the triangle inequality.
The constant one has norm one. Multiplication by $y^k$, applied
to one, gives a vector orthogonal to one for $1\le k\le M$.
Use the tensor product of these norms on $n$ coordinates.
We use norm equivalence on **bounded numbers** of coordinates
only. The signed functional $L$ is never used as a gauge law.

For a monomial term with frequency $\omega$, a tensor $A_k$
of coefficients of order $k\le M$ and tensor norm given by
the sum of the squared moduli of its entries followed by a
square root, one has
$$
 \boxed{\displaystyle
 \|e^{\mathrm i\omega\cdot y} A_k[y,\ldots,y]\|_*
                         \le C_{k,M,d} T^k \|A_k\|_{\rm HS}.}        \tag{3}
$$
Group the ordered tuples by their set of indices **outside**
the frequency support. Distinct groups are orthogonal by the
zero moments. In one group there are at most $(d+k)^k$ tuples
for $k>0$. Each costs at most $C_{k,M,d}T^k$ since it uses at
most $d+k$ coordinates. Cauchy–Schwarz inside each group
and summation of squares prove (3), also immediate at $k=0$.

The same bound holds if a monomial is expanded by anchoring
at zero and only some sizes of its active sets are kept.
In detail, write $E_i$ for evaluation at zero in variable $i$,
leaving a constant in that variable. For a set $S$ of coordinates
use the commuting product
$$
       A_S=\prod_{i\in S}(1-E_i)\prod_{i\notin S}E_i .
$$
Their sum is identity. For a monomial times the phase, every
positive power off the frequency support must be in $S$ to
survive and remains unchanged, hence orthogonal to constants.
At most $2^d$ choices of the remaining active coordinates occur.
Products of differences with the value at zero on the frequency
support have the same coordinate bounds. Thus (3) applies to
the retained sum with a changed constant. The count of active
coordinates in every summand is at most $d+k$.

## 3. A cutoff with a fixed detection threshold

Set $B(U)=\|P_U\|_*^2$. For every fixed $A>0$ there exists a
fixed $B_0$ **independent of $M$** such that, for each fixed
$M$ and large $N$,
$$
              F(U)\ge N^{-A}\quad\Longrightarrow\quad
                            B(U)\ge 2N^{-B_0}.                      \tag{4}
$$
Indeed use the orthogonal components
$$
       P_S=\prod_{i\in S}(1-L_i)\prod_{i\notin S}L_i\,P_U,
      \qquad B=\sum_{S\ {\rm subsets}}\|P_S\|_{L^2(\rho_T^S)}^2 .
$$
Here $L_i$ denotes $L$ in one coordinate, and in the squared
integral the other coordinates are absent. At $y=0$ only
$|S|\le d$ can contribute: every positive power outside a
frequency support is killed either by $L_i$ or by evaluation
of $(1-L_i)y_i^k$ at zero. There are at most $C_d(1+n)^d$
such components. For $|S|\le d$ their first partial derivatives
on $[-1,1]^S$ are bounded by $C_M N^{2c}$. To see this on one
phase, all Taylor indices outside $S\cup\operatorname{supp}\omega$
must be absent. There are at most $(2d)^k$ remaining tuples at
positive order, the integrations cost at most $C_M T^k$ and
a derivative costs a bounded factor there. Use (2) and
$\lambda T<1$. Thus some component has value at zero at least
$N^{-A}/[C_d(1+n)^d]$ in modulus and retains half that size
on a box about zero of side $N^{-C}$ for an exponent independent
of $M$. The probability of that box is at least an inverse
power independent of $M$ since $|S|\le d$. This also covers
$S$ empty and proves (4).

For fixed $B_0$ and every prescribed $J>0$, choose $M$
sufficiently large. For motion in a single coordinate $i$,
write $\partial_i$ on $B$ for the corresponding orbit derivative.
For each fixed integer $j\ge1$ we have
$$
 \boxed{\displaystyle
       |\partial_i^j B|\le C_{j,M}(T^{-j} B+N^{-J}).}                \tag{5}
$$
The choice of $M$ can work for any finite list of $j$.
For the proof compare the derivatives at zero of
$P_{g_{s e_i}U}(y)$ and $P_U(y+s e_i)$, where $e_i$ is
the unit coordinate vector. One derivative in the base minus
one in the argument leaves only the term of degree $M$
with coefficient $\partial^M\partial_i f_v/M!$ and the
original phase. The phase derivatives cancel by (1).
At higher orders the difference consists of derivatives of
these remainders, with base derivatives on the coefficient,
argument derivatives on the monomial and either kind on the
phase. Fixed indices of a derivative tensor cost no more than
its full Hilbert–Schmidt norm. By (2)–(3) each difference has
norm at most $C_{j,M}N^{2c}\lambda(\lambda T)^M$.
Indeed differentiating a monomial in the same variable only
removes powers of $T$ in the bound. The undifferenced
expressions at each fixed order cost at most $C_{j,M}N^{2c}$.

For translation of the argument alone, the $j$-th derivative
of the squared norm is bounded by $C_{j,M}T^{-j}B$.
Use the other tensor factors as a Hilbert space of values.
In the one moving coordinate change integration variable
in the squared probability norm and in the linear means
with densities $\rho_T$ and $q_M\rho_T$ in the expanded
norm. Derivatives of the first density are bounded by
$C_jT^{-j}$ times itself, and for the second there is only
an additional polynomial in $|y|/T$. Cauchy–Schwarz on the
linear means and single-coordinate equivalence prove the
bound. Combining with the remainders proves (5).
In particular a smooth cutoff of $N^{B_0}B$ between one
and two has derivatives bounded by $C_j T^{-j}$ at the
specified orders when $J$ is sufficiently large.

## 4. Recovering actual values on few coordinates

For the same $B_0$ there are fixed $m_0,C_1$ independent of the
final $M$, such that for all sufficiently large fixed $M$,
$$
 \boxed{\displaystyle
 B(U)\ge N^{-B_0}\quad\Longrightarrow\quad
 \sum_{\substack{|S|\le m_0\\\mathrm{coordinate\ subsets}}}
 \int_{\max_{i\in S}|y_i|\le N^{2u}}
                 F(g_{y_S}U)^2\,d\rho_T^S(y_S)\ge N^{-C_1}.}        \tag{6}
$$
Here $y_S$ is extended by zeros and the empty set uses $F(U)^2$.

Use the zero anchors of §2. By (3) and (2) the sum over
$|S|>m_0$ of $A_S P_U$, **in norm after summing**, costs at most
$$
                  C_M N^{2c}(\lambda T)^{m_0+1-d}
$$
for $m_0\ge d$. Indeed orders less than $m_0+1-d$ have no
such term. Choose $m_0$ large enough to make this at most
$N^{-B_0/2}/4$ eventually. In the remaining terms expand
$1-E_i$. At most $2^{m_0}$ evaluations per set suffice.
Each depends on at most $m_0$ variables, so use the ordinary
probability norm on them, paying $C_{m_0,M}$. By the triangle
inequality some evaluation $P_U(y_S)$ has probability norm
at least $c_{m_0,M}N^{-B_0/2}(1+n)^{-m_0}$.

This last lower bound is polynomial with exponent independent
of the final $M$. The discarded region
$\max_{i\in S}|y_i|>N^{2u}$ costs less than any inverse power
by the exponential tails and (2) on the Taylor coefficients.
On the rest, the difference from $F(g_{y_S}U)$ is bounded
in supremum by $C_{m_0,M} N^{2c}(\lambda N^{2u})^{M+1}$,
by the real remainder on the segment and the fixed number
of active coordinates. Increase $M$ so this is smaller
than one quarter of the same lower bound. Squaring proves
(6). No positivity of the Taylor polynomial was used.
The order used to choose $m_0$ did not have to run with $M$.

Equations (4)–(6) give a slowly varying cutoff detecting a
polynomially large value, whose support can be charged to
actual values at a polynomial number of bounded-dimensional
changes. The norm was used only for these facts. In particular
the argument never integrates the physical density against
a product of signed measures.

Signed by OpenAI Codex GPT-6 /root under Li Botao.


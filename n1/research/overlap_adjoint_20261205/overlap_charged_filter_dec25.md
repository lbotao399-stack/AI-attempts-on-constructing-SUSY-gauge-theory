# A smooth spectral cutoff inside the physical separated propagator

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [cut (1)](overlap_charged_cut_dec25.md)
at **df7460ed935574e59e1e34aa6722e9b18d56b422**,
with the original Hermitian matrix $R$ of
[minors §1](overlap_charged_minors_dec25.md).
Fix the period $d$ and two closed sets $A,B$ at
distance at least $\Delta>0$. The estimate below
is on the **actual** matrix $R$ and uses the
original massless vacuum probability. There is
no spectral calculus on an averaged propagator.

## 1. Two divided differences

Take a complex-valued smooth function $f$ on the
real line with bounded first derivative and
second derivative given by
$$
       f''(x)=\int_{\mathbb R}e^{\mathrm i u x}\,d\nu(u)
$$
for a finite complex measure $\nu$ of total variation
$\|\nu\|$. For Hermitian matrices $P,Q$ on a common
finite space,
$$
              \|f(P)-f(Q)\|_2\le\|f'\|_\infty\|P-Q\|_2 .           \tag{1}
$$
In the basis of $P$ on the left and of $Q$ on
the right both matrix entries are the same
overlap times $f(p)-f(q)$ and $p-q$, respectively.
Sum their squared moduli. Here and below the
subscript on the norm denotes the Schatten order.

For $\delta=[\phi,\,\cdot\,]$ as in cut, we have
$$
   \|\delta^2 f(P)\|_2\le
       \|f'\|_\infty\|\delta^2 P\|_2+
                        \|\nu\|\,\|\delta P\|_4^2.                 \tag{2}
$$
Here are the details. Write $p_i$ for the eigenvalues
of $P$ on an orthonormal basis. The first divided
difference $f^{[1]}(x,z)$ is the difference quotient,
continued by the derivative. The symmetric second one is
$$
 f^{[2]}(x,y,z)=
   \int_{\substack{s,t\ge0\\s+t\le1}}
     f''(s x+t y+(1-s-t)z)\,ds\,dt .
$$
Integration successively gives
$(f^{[1]}(x,y)-f^{[1]}(y,z))/(x-z)$ for distinct
arguments and continuity gives the repeated cases.
Expanding the two commutators in the eigenbasis gives
$$
 \begin{split}
    (\delta^2 f(P))_{ij}
      &= f^{[1]}(p_i,p_j)(\delta^2 P)_{ij}\\
      &\quad+2\sum_{\substack{l\\\mathrm{eigenvectors}}}
              f^{[2]}(p_i,p_l,p_j)(\delta P)_{il}(\delta P)_{lj}.
 \end{split}
$$
Indeed after multiplying out the two coefficients of
$\phi_{il}\phi_{lj}$ the scalar is
$f(p_i)+f(p_j)-2f(p_l)$. The first term obeys
the claimed Hilbert–Schmidt bound entrywise.
In the second the integrand after the Fourier
representation is
$$
 e^{\mathrm i u sP}(\delta P)e^{\mathrm i u tP}
                (\delta P)e^{\mathrm i u(1-s-t)P}.
$$
Its Hilbert–Schmidt norm is at most
$\|\delta P\|_4^2$ by Cauchy–Schwarz on the
trace of the two squared factors. The triangle
has area $1/2$, canceling the factor two.
This proves (2) with constants independent of rank.

Use the coordinate projections $\mathbf1_A,\mathbf1_B$.
Their block of $f(R_0)$ equals the same block of the
double commutator since $\phi$ is zero and one there.
Use (1) for the change to $R$, then (2) and cut (1).
Consequently
$$
 \boxed{\displaystyle
       \left(\mathbb E_0
          \|\mathbf1_A f(R)\mathbf1_B\|_2^2\right)^{1/2}
                   \le C_{d,\Delta}(\|f'\|_\infty+\|\nu\|).}        \tag{3}
$$
The right side holds also for link-dependent choices
with the two costs bounded by the displayed constants
on every draw. The proof is pointwise before averaging
the three costs in cut (1). Varying the spectral
function does not require a new choice of $\phi$.

## 2. Independent smooth bands

Use a fixed smooth even $\chi$ between zero and
one, equal to one for $|t|\le1$, zero for
$|t|\ge2$. For a positive real $T$ the low
singular-height part uses
$$
 f_T(t)=t(1-\chi(t/T)),\qquad
 g_T(t)=f_T(t)-f_{2T}(t).
$$
The complement is $t\chi(t/T)$.
Each of these three functions is $T$ times
a fixed function of $t/T$ whose derivative is
bounded and whose second derivative is smooth
of compact support. If $h$ is the fixed second
derivative, the measure $\nu$ for the scaled
one has density
$(2\pi)^{-1}\widehat h(Tu)$ for
$\widehat h(u)=\int e^{-\mathrm i ux}h(x)\,dx$.
Its norm is at most $C/T$ by two integrations
by parts for large argument. The first
derivative costs $C$.

For $j\ge0$ use $g_{2^j T}$, which is supported
on $2^j T\le |t|\le 2^{j+2} T$. Give these bands
arbitrary coefficients of modulus at most one,
even chosen after the gauge draw. At each $t$
there are at most three nonzero derivatives.
The Fourier costs of the second derivatives
sum to at most $2C/T$. Therefore (3) gives
$$
 \boxed{\displaystyle
    \mathbb E_0\left\|\mathbf1_A
        \left(\sum_{\substack{j\ge0\\\mathrm{bands}}}
                     z_j g_{2^jT}(R)\right)
                 \mathbf1_B\right\|_2^2
                \le C_{d,\Delta,\chi}(1+1/T)^2,\qquad |z_j|\le1 .}  \tag{4}
$$
Only finitely many bands act on a fixed finite
matrix. One can take the pointwise supremum
over coefficients **inside** the expectation:
the proof uses a common bound from cut (1).
In particular taking all coefficients one
gives $f_T$. Averaging independent random
signs proves
$$
  \sum_{\substack{j\ge0\\\mathrm{bands}}}
      \mathbb E_0\|\mathbf1_A g_{2^jT}(R)\mathbf1_B\|_2^2
                         \le C_{d,\Delta,\chi}(1+1/T)^2 .           \tag{5}
$$
The same statements apply to a geometrically
spaced family of smooth annuli with any fixed
positive lower radius and bounded overlap, if
their scaled first derivatives and Fourier costs
of the scaled second derivatives have uniform
bounds. A uniform $C^4$ bound on a common
compact support suffices.

## 3. The precise spectral variable

Write $q_N=a^4\|C_{N,0}\|/h^2$ on the charged
block as in measures (1). For $0<c\le1$ a
singular value of the **original half overlap**,
the modulus of $R$ there is
$$
           q_N\frac{\sqrt{1-c^2}}{c}.
$$
Indeed $K^\dagger K=|D|^{-2}-1$ where
invertible by the circle identity. Thus $f_T$
applies $1-\chi(q_N\sqrt{1-c^2}/(cT))$
on the actual centered propagator. This is
one for $c\le q_N/\sqrt{4T^2+q_N^2}$ and zero
for $c\ge q_N/\sqrt{T^2+q_N^2}$. The signed
orientation and $C^{-1}$ on the legs remain
as in [rows (1)](overlap_spectrum_rows_dec25.md).
For equal real filters on the two cross matches,
(2) of measures is precisely half of the
squared norm in (3) on those chiral blocks.
For different real even multipliers on $K$,
use the **first** rows $(u_f,v_f)$ and
$(u_g,v_g)$ of the corresponding two-by-two
blocks of the scaled $K C^{-1}$. The ordered
cross term is $u_f\bar u_g+v_f\bar v_g$
by rows (1)–(2). Half of the full block
inner product gives its real part, the
symmetrized assignment. Cauchy–Schwarz on
the first rows bounds either assignment
including one unfiltered reading. Complex
linear combinations follow by linearity
on the separate matches. A spectator of
modulus at most one or a bounded joint weight
in the two positions multiplies this bound by
at most its supremum. On singular fields only
the four-slot top can occur, so keep it
unchanged on the low part and zero on the high
part as in [separation §2](overlap_spectrum_separation_dec25.md).

The comparison [powers (3)](overlap_charged_powers_dec25.md)
controls $q_N$ between fixed multiples of
$a^{1+\epsilon}$ and $a^{1-\epsilon}$ for
each $\epsilon>0$. In particular (4) costs
a uniform constant on every window
$T\ge T_0>0$, including $T$ growing at
any rate. It does not replace $q_N$ by $a$
in the cutoff rule. An estimate at fixed
$c/a$ when $q_N/a$ tends to zero needs a
further argument. Sharp jumps are also
outside (3).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

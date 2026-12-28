# A curvature and one open fermion on the fine annulus

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use November (9.28)–(9.29), (9.43)–(9.45),
Lemma 9.5 and the inner and outer bounds following it.
Use $\mu=1/L$ of November, unrelated to the mass parameter
in Pole, which is zero here.

* [Covariance (1)–(4)](overlap_deletion_covariance_dec28.md)
  **89b056b1ff0df60f4d5663dd315b5c505665f604**.
* [Tree (1)–(5)](overlap_deletion_tree_dec28.md)
  **44dc7d9495461c004df368a0f6532156cfef6f10**.
* [Gauge §§1–3](overlap_window_gauge_dec25.md)
  **25bba83cdbfe256887b59afe61ea52c6561beb53**.
* [Pole (1)–(5)](overlap_window_pole_dec25.md)
  **4aeccfbd196154aa6a6885ee2e334b5fca5e0674**.


## 1. Fine variables

Use fine-lattice units, real Lie coordinates on
$e^A$, the derivative $D_i=\partial_i+\operatorname{ad}A_i$
of November (9.43), and flat metric
$-\operatorname{Tr}(XY)/2$ on the Lie algebra.
In Hermitian variables the corresponding connection
term is $-\mathrm i[A_i^{\rm Hermitian},\,\cdot\,]$.
Put $C_A=8$ as in Gauge §3. For the constant curl
$F_{ij}$ at first order take the potential
$$
             A_i(w)=-\tfrac12 F_{ij}(w-x)^j
$$
with its linear part at each link origin. The indices
here are coordinate slots with the Euclidean metric.
Its plaquette curl is $F_{ij}$ with the orientation
of (9.43). Only first derivatives in this background
are taken. Their coefficient is measured on unit
$F$. Write
$$
   I=\int_{\mu<|k|<1}\frac{d^4 k}{(2\pi)^4 |k|^4}
     =\frac{\log L}{8\pi^2},\qquad
   G(r)=\frac1{4\pi^2|r|^2}\quad(r\ne0).
$$
An annular calculation below always uses the actual
$Q_{\rm aux}$ of (9.28) with the same $j_{\rm tail}$
as in Covariance. Take its inverse as the covariance
of the tangent $a$ at the background, before multiplying
by the inverse coupling factor. All angle brackets in
this note denote Taylor contractions. In particular
$q$ and $k$ in the fermion calculation are continuum
zone variables for the stationary symbols.

Use a marked adjoint component at $x$ of Tree §2,
with unit linear curl reading in plane $i,j$. For
a spin projection apply the same formulas to its
linear combination of components. Denote the first
and homogeneous second field derivatives at this
background by $G_1(a)$ and $G_2(a,a)$, with the
Taylor divisor in $G_2$. These subscripts refer
to the marked function, distinct from the scalar
kernel $G(r)$. In a two-point covariance the first
color is the row and the second the column. For
$z=x+r$ and $1\le |r|\le C_J L$ the linear term
in the external curl satisfies
$$
\begin{aligned}
\left[\left\langle a_\rho(z)\otimes G_1(a)(x)\right\rangle
                                                        \right]_{F}
  ={}&\operatorname{ad}\!\left(
       \tfrac12(\delta_{\rho j}r^k F_{ki}-\delta_{\rho i}r^k F_{kj})
                       + r_i F_{\rho j}-r_j F_{\rho i}\right)G(r)
                     +E_\rho(r),\\
 \|E_\rho(r)\| \le{}& C_J\big((1+|r|)^{-2}+\mu\big).
\end{aligned}                                                       \tag{1}
$$
The full linear term is bounded by $C_J$ at $r=0$.
The zero-background contraction has norm at most
$C_J(1+|r|)^{-3}$ and is scalar in color.
At the same site,
$$
 \left\|\left[\langle G_2(a,a)(x)\rangle\right]_F
                         +2 C_A I\,F_{ij}\right\|\le C_J .          \tag{2}
$$

## 2. Deriving the annular kernels

On a fine band $|k|$ of order $b$ between $C_*\mu$
and $r_*$ in Lemma 9.5, use the inverse symbol
and its external variation
$-Q_{\rm aux}^{-1}\dot Q_{\rm aux}Q_{\rm aux}^{-1}$.
Their bounds are $C_J b^{-2}, C_J b^{-3}$,
respectively, for an external **potential** wave.
Their differences from the two continuum expressions
have an extra factor $b+\mu^2/b^2$. These bounds
hold with $m$ derivatives in internal or external
momenta at additional cost $C_{J,m} b^{-m}$.
For the internal derivatives, the same disks of
small radius $c_J b$ as in (9.44) are permissible
in the internal momentum. Indeed the classical
vertices there are analytic on a fixed strip, and
on the disks the continuum denominator and
$\Delta+\mu^2$ have modulus at least $c_J b^2$.
Apply the resolvent identity after the same
decrease of $r_*$ and increase of $C_*$ as after
(9.45), then Cauchy. On the inner ball use the
same absolute bounds at $b=\mu$ without the
extra factor by the estimates following Lemma 9.5.
On the outer zone all these norms are bounded.

In the radial gauge of §1 the constant-curl derivative
on an inverse thus has degree bound $C_J b^{-4}$.
One may route the internal momentum so the Fourier
phase at $z$ stays fixed, with the other end at $x$.
The external momentum derivative then acts on the
symbols alone, including the shifted inverse. For
the leading continuum operator (9.43) this derivative
has a direct calculation. With $y$ the second position,
the scalar inverse has linear term, off zero frequency,
$$
   \tfrac12 (z-x)^k(y-x)^l\operatorname{ad}(F_{kl})G(z-y).
$$
Indeed this is the derivative of transport from $y$
to $z$ in the given potential. Applying $-D_z^2$
to the transported free kernel cancels the two
ordinary first derivative terms because the remaining
coefficient of the radial gradient is the contraction
of $F$ with two copies of $z-y$, hence zero.
The transport is identity at coincidence. The
vector term of (9.43) is $-2\operatorname{ad}(F_{\rho j})$
in row $\rho$, column $j$. In the inverse it adds
$2\operatorname{ad}(F_{\rho j})$ times the inverse
Fourier transform of $|k|^{-4}$.


Take the derivative at the second endpoint $y=x$.
Differentiating the transport gives the first two
terms in (1). For $r=z-x$,
$$
 \mathcal F^{-1}\!\left(\frac{-\mathrm i k_i}{|k|^4}\right)(r)
        =\tfrac12 r_i G(r)
$$
by $-2 k_i/|k|^4=\partial_{k_i}|k|^{-2}$ in
the convention $e^{\mathrm i k\cdot r}$. The
derivative is locally integrable at zero. This gives
the last two terms in (1) in the indicated order.
Only differentiated $|k|^{-4}$ kernels or annular
integrals occur. There is no choice of a constant
infrared extension in the answer. The calculation
with the scalar inverse can equivalently be made
on test functions away from $k=0$ since the linearized
inverse equation fixes the symbol there uniquely.

Here are the bounds passing to the lattice mark.
Its linear vertex differs from the indicated
derivative curl by at most $C_J b^2$, by the
constant and linear Taylor terms in Tree §2.
Its degree-two vertex on constant potentials is
$[a_i,a_j]$. In fact the linear coefficient can
be expressed by based plaquettes. Subtract their
covariant completion with its actual transports.
The first unmatched second order kills gradients
in both slots separately, hence kills constants
by its analytic symbol. The plaquettes on two
constant arguments have exactly their commutator
term with the corresponding curl weights. Left
exponential increments instead of log increments
do not change this conclusion at flat links.
Consequently the error at opposite momenta from
the commutator vertex has bound $C_J b$.
All these estimates permit the indicated derivative
losses by the exponential bounds of Tree §2.

In (1) the change in the first derivative of the
mark itself, at fixed covariance, has a bounded
symbol on the fine zone. The constant-curl background
on its coefficient is centered at the anchor $x$,
so the extra factor is paid by one distance moment.
The same statement applies to the change of
tangent coordinates. With the inverse these terms
have degree bound $C_J b^{-2}$. For (2) the analogous
terms on the mark are integrable for the same reason.
For the other differences in (1), apply the preceding
annular estimates to the derivative-curl vertex and
the varied covariance. The symbol error is bounded by
$C_J b^{-3}(b+\mu^2/b^2)$. By the dyadic calculation
in Covariance §2 the point error on a band is at most
$$
            C_J (b^2+\mu^2/b)(1+b|r|)^{-6}.
$$
Summation gives the right side of (1), including
the inner lattice ball and the missing continuum
tail below it, each of size $C_J\mu$. At large
frequencies the lattice contribution with smooth
cutoff has bounded derivatives. The continuum
one can be restored to infinity, away from $r=0$,
by summing $C_J b(1+b|r|)^{-6}$ over the remaining
dyadic bands. The zero-background bound follows
in the same way from degree $-1$ on each band.

For (2) the scalar transport term at the center
vanishes. At the level of the annular integrand
the scalar orbital derivative acting on $G(z-x)$
is zero already in momentum space since its antisymmetric
generator differentiates the radial multiplier.
The remaining covariance is
$2\operatorname{ad}(F_{ij})/|k|^4$.
For a color vector $v$, the contraction of the
Lie bracket with the matrix $\operatorname{ad}v$
is $-C_A v$ by the invariant metric and Gauge §3.
This gives the sign and the factor two in (2).
The error integrated on a band is bounded by
$C_J(b+\mu^2/b^2)$. Its sum, the inner lattice ball,
the outer zone and the change of the two annular
end radii by fixed factors all cost $C_J$.


## 3. The open line

For a flat external fine spinor of momentum $p$
in a neighborhood of zero, divide the rightmost free
pole out of $K_1$ first. Let the external amplitude
have color and spin independent of $p$ and let
$p\to0$. Call the resulting field at $x$ the
linear response of that end. For the generator
$X$ of a gauge increment in direction $\nu$
and for $k$ in the inner zone away from zero its
symbol differs from
$$
             \mathrm i\,\slashed k\,\gamma_\nu
                       \operatorname{ad}X/|k|^2                    \tag{3}
$$
by at most $C_J$. Indeed by Tree (3)
$K_1=B_0^{-1}B_1B_0^{-1}$. The right factor
$B_0^{-1}(p)K_0(p)^{-1}$ tends to $-1$.
The left factor is $2\mathrm i\slashed k/|k|^2$
up to a bounded matrix. Use Tree (5) and note
the two negative signs. The bounds for differentiated
remainders lose the corresponding powers on a band
and off the inner zone all factors are bounded.
The inverse transform of the response kernel is
bounded by $C_J(1+|r|)^{-3}$ by the same band sum.
The mixed expectation of $a_\rho(z)$ in the
$X$ component and the response at $x$ now differs
from
$$
             \tfrac12\,\slashed r\,\gamma_\rho
                            \operatorname{ad}X\,G(r)                \tag{4}
$$
by at most $C_J((1+|r|)^{-2}+\mu)$ in the range
of (1). Use the unit gauge covariance of §1.
Indeed the phase in the inverse transform of (3)
is $e^{-\mathrm i k\cdot r}$, giving the positive
sign in (4). The error calculation for (1)
applies on the annulus. On $|k|\le C_*\mu$
the response still costs $C_J/|k|$, which
times $C_J/\mu^2$ integrates to $C_J\mu$.
At zero separation the contraction is bounded.

For the two ends together take the homogeneous
quadratic change of $K$ with the same fine
covariance. Denote its fractional pole coefficient by
$$
       \lim_{\tau\downarrow0}\frac1{12}
         \Re\operatorname{Tr}\!
         \left(\frac{\mathrm i\tau\gamma_0}{2}
          \left\langle K_2(\tau e_0,\tau e_0)\right\rangle\right)
                                                                    \tag{5}
$$
in the four spin and three color components. The
trace here includes **both** ends. One may take the
part symmetrized under $p\mapsto-p$ of the fractional
expression in (5), equivalently the odd part of
$K_2(p,p)$, if the auxiliary regulator lacks a link
reversal. We use this latter version throughout for
individual summands. The sum for the original signed
lattice has the pair flips of Pole §3.

**Bound.** The symmetrized value of (5) differs from
$-C_A I$ by at most $C_J$. To see this put
$R=-K_0^{-1}\langle K_2\rangle K_0^{-1}$
on the two external legs near zero. The inner inverse
stays in the form $B_0^{-1}$, also at a doubler.
Multiplying the regular factors of Tree (3) gives
exactly the inverse variation used in Gauge (2).
The direct two-link vertex is bounded with its first
momentum derivative. The annular derivative in the
$e_0$ direction of the term with two linear vertices
has leading value
$$
       \frac{\mathrm i C_A}{|k|^4}
          \left(\gamma_0-2\omega_0\slashed\omega\right),
                  \qquad \omega=k/|k|,
$$
by Gauge §3, with metric $-\operatorname{Tr}(XY)/2$.
The annular error is at most
$C_J b^{-4}(b+\mu^2/b^2)$ by Tree (5) and Lemma 9.5.
In taking the symmetrized value, possible constant
terms in $R$ do not affect the coefficient because $K_0$
is odd by Spin history (1), so two exterior factors
of $K_0$ are even. The limit is therefore the
trace of $2\mathrm i\gamma_0\partial_{p_0}R$
divided by twelve. Since the angular mean of
$\omega_0^2$ is $1/4$, the resulting coefficient
is $-2 C_A(1-2/4)=-C_A$. This uses the kinetic
term of Pole (4) alone. On the inner ball the
first derivative costs at most
$C_J\mu^{-2}(1+|k|^{-2})$ under the integral.
Integrability and continuity of the differentiated
integral follow also with the moving pole at $-p$
by the ball estimate in [Step §4](overlap_window_step_dec25.md),
blob **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
The outer zone contributes a bounded amount.
This proves the bound.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

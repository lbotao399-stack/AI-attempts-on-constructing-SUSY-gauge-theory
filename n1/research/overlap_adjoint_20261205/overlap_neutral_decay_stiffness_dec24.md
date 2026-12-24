# Momentum dependence of the straight-link gauge stiffness

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C16 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the rooted row estimate (2)](overlap_neutral_decay_flat_dec24.md)
at **99c4b82d30e7230860d23893e6e6c5518fd608e0**.
The following calculation concerns the gauge directions.
Their momenta are periodic in all four axes.

## 1. Exact constrained minimum

Use one real Lie axis and complexify the quadratic form.
For a coarse momentum $p$ in the principal cube of side
$2\pi$, let $h_\mu(p)=e^{\mathrm i p_\mu}-1$ be the forward
gradient entries and $\lambda(p)=h(p)^\dagger h(p)$.
For $p\ne0$ use the orthogonal projection
$\Pi_p=1-h(p)h(p)^\dagger/\lambda(p)$.
Use the same symbols for the corresponding fine momenta
$k=(p+2\pi l)/b$, with the unique representatives in
$[-\pi,\pi)^4$. For each direction let
$$
    R_\mu(k)=\sum_{\substack{0\le s<b\\\mathrm{straight\ steps}}}
                         e^{\mathrm i s k_\mu},\qquad
    g_\mu(p)=b^{-4}
       \sum_{\substack{l\in\mathbb Z^4,\ k\in[-\pi,\pi)^4\\
                        \mathrm{fine\ aliases}}}
                 \frac{|R_\mu(k)|^2}{\lambda(k)} .
$$
For the translation invariant $P_{\rm f}$ in flat §1,
$$
 \boxed{\displaystyle
 P_{\rm f}(0)=0,\qquad
 P_{\rm f}(p)h(p)=0,\qquad
 \left(P_{\rm f}(p)|_{h(p)^\perp}\right)^{-1}
       =\left.\Pi_p\,\operatorname{diag}(g_\mu(p))\,\Pi_p
                                                     \right|_{h(p)^\perp}
          \quad(p\ne0).}                                           \tag{1}
$$
All three Lie axes have the same matrix.

In fact let $v$ be a prescribed coarse variation.
Minimize the squared fine curl over all fine link
variations whose straight sums equal $v$. Subtracting
a fine gradient zero in potential at the roots sets
the tree edges to zero, leaving the curl and specified
sums unchanged. The solved edges now equal $v$ and
the remaining independent variations are precisely
the hard columns plus the reference variation of
[response §1](overlap_neutral_decay_response_dec24.md).
This is the stated minimization. A constant fine
variation realizes every constant $v$ at zero cost.

At each nonzero $p$, unitary Fourier coordinates give
the straight sum matrix $b^{-2}\operatorname{diag}(R_\mu(k))$
on the fine alias $k$, since the square root of the
volume ratio is $b^2$. It sends $h(k)$ to $b^{-2}h(p)$.
The fine curl square is $\lambda(k)\Pi_k$ by expansion
of its six oriented plane differences.
The longitudinal constraint can therefore be satisfied
at zero cost after solving the transverse one. On
transverse spaces minimize the weighted square with
diagonal weights $\lambda(k)$ and map given by the
projected straight sums. The induced inverse is that
map times the inverse weights times the adjoint, by
the multiplier equation. The inner $\Pi_k$ can be
removed because the outer projection kills the image
of $h(k)$. The map is onto by the solved-link variations.
This proves (1).

## 2. A uniform expansion including arbitrarily small nonzero momentum

Let
$$
 G_3=\int_{[-\pi,\pi)^3}
        \frac{d^3q}{(2\pi)^3\lambda(q)}
$$
with the same forward difference in three dimensions.
This is finite and strictly positive. Uniformly for
all $p\ne0$ and every covered $b$,
$$
 \boxed{\displaystyle
  \left|g_\mu(p)-\frac1{\lambda(p)}-bG_3
             +\frac{|h_\mu(p)|^2}{4\pi^2}\log b\right|\le C .}      \tag{2}
$$

For a fixed longitudinal alias write $s=|h_\mu(k)|$,
$\rho=b^{-2}|R_\mu(k)|^2$. The longitudinal weights
sum to one by orthogonality of the $b$ phases.
Omit first the transverse index $l_\perp=0$.
For each remaining longitudinal choice the transverse
average with the zero index omitted obeys
$$
 \left|b^{-3}\!
   \sum_{\substack{l_\perp\ne0\\\mathrm{transverse\ aliases}}}
     \frac1{s^2+\lambda(k_\perp)}
       -\int_{[-\pi,\pi)^3}\frac{d^3 q}{(2\pi)^3(s^2+\lambda(q))}
       \right|\le C/b .
$$
Use cubes of side $2\pi/b$ centered at the shifted grid
points, with periodic boundary. Within $8\pi/b$ of zero
the integral costs at most $C/b$ by integration of
$C|q|^{-2}$, and every nonomitted grid point has distance
at least $\pi/b$ from zero. On all other cubes the
linear Taylor term integrates to zero. The error is
bounded by the cube volume times $C b^{-2}|k_\perp|^{-4}$
by the second derivative bound. The shell sum costs
$C/b$ with a constant uniform for $0\le s\le2$.

The integral in this formula differs from
$G_3-s/(4\pi)$ by at most $C s^2$. Indeed for its
difference from $G_3$ use the positive integrand
$s^2/(\lambda(q)(\lambda(q)+s^2))$. Replace $\lambda(q)$
by $|q|^2$ with error bounded by $C s^2/(|q|^2+s^2)$
using $|\lambda(q)-|q|^2|\le C |q|^4$ and
$\lambda(q)\ge4|q|^2/\pi^2$. The extension of the
replacement integral to all of $\mathbb R^3$ costs at
most $Cs^2$. Its value at $s>0$ is
$$
         \frac{s^2}{2\pi^2}\int_0^\infty
                           \frac{dr}{r^2+s^2}=\frac{s}{4\pi}.
$$
At $s=0$ the difference vanishes.

Multiply by $b\rho$ and sum along the longitudinal direction.
Since $\rho s^2=|h_\mu(p)|^2/b^2$ including the continuous
values, the second-order remainder costs at most
$C|h_\mu(p)|^2$. Moreover
$$
 \left|b\sum_{l_\mu\ \mathrm{longitudinal\ aliases}}\rho s
        -\frac{|h_\mu(p)|^2}{\pi}\log b\right|\le C.
$$
The zero index costs at most $\pi$. For a nonzero index
the summand is $|h_\mu(p)|^2/(2b|\sin(k_\mu/2)|)$.
Replacing its denominator by $|p_\mu+2\pi l_\mu|$
costs at most $C|p_\mu+2\pi l_\mu|/b^2$ per term.
Replacing the resulting reciprocal by $1/(2\pi|l_\mu|)$
costs at most $C/l_\mu^2$. Sum both signs up to
$(b-1)/2$ and compare the harmonic sum with its integral.
Here the odd width gives these same index bounds on
the entire principal half-open interval.

Restore $l_\perp=0$. The terms with $l_\mu\ne0$ cost
at most $C\sum_{l_\mu\ne0\ \mathrm{longitudinal\ aliases}}|l_\mu|^{-2}$
using $\rho\le1$ and the lower bound on the longitudinal
frequency. For the full zero index,
$$
       \left|\frac{\rho(0)}{b^2\lambda(p/b)}
                          -\frac1{\lambda(p)}\right|\le C
$$
because $|\rho(0)-1|\le C|p|^2$ and both
$b^2\lambda(p/b)$ and $\lambda(p)$ differ from $|p|^2$
by at most $C|p|^4$ while bounded below by
$4|p|^2/\pi^2$. This proves (2).

## 3. Which response has been evaluated

Let $\mathcal H_x(p)$ be the row at $x$ of the ordered
Hessian $-\beta^{-1}\partial^2\log\mathcal Z$ in flat §1's
frame, summed over all other starting cells $Y$ with
phase $e^{\mathrm i p\cdot(Y-x)}$. Keep the four directions
and three Lie axes at both ends. By flat (2),
$$
     \|\mathcal H_x(p)-P_{\rm f}(p)\otimes1_3\|_{17/16}
                        \le C b^{106}\beta^{-\kappa/4}.
$$
Use e.g. the operator norm inside this moment.
For $b\to\infty$ within target (1), along any nonzero
momenta, (1)–(2) give
$$
 \boxed{\displaystyle
 \left\|b\mathcal H_x(p)-
     \frac{b\lambda(p)}{1+G_3 b\lambda(p)}
                      \Pi_p\otimes1_3\right\|_{17/16}
       \le C\left(b^{107}\beta^{-\kappa/4}
                                    +\frac{1+\log b}{b}\right).}   \tag{3}
$$
Indeed the leading inverse on the transverse space is
the scalar $1/\lambda(p)+bG_3$, and the perturbation has
norm at most $C(1+\log b)$. Use the inverse identity
once the latter is below half the former.
At fixed positive momentum magnitude the coefficient
of $\Pi_p$ after multiplication by $b$ tends to $1/G_3$.
For $b\lambda(p)\to0$ the scaled row tends to zero.
For the deterministic leading matrix the relative error
in using $\lambda(p)\Pi_p$ tends to zero in that last
regime by (2). A corresponding relative estimate for
the actual row would also need the error in flat (2)
small compared with $\lambda(p)$.

Thus the straight segments produce a term linear in
their length in the inverse transverse stiffness,
already at the leading Gaussian evaluation of the true
hard integral. A single momentum-independent multiple
of the coarse curl square cannot describe this entire
response. This is a row statement at shrinking physical
widths. It does not supply a running physical coupling.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

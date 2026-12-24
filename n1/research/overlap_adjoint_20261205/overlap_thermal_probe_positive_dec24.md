# A positive quadratic test of what remains at coincident cells

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [rows (1)–(4)](overlap_thermal_probe_rows_dec24.md) and
[the joint prescription (1)–(3)](overlap_thermal_probe_series_dec24.md)
at **52881df8c0b9ef9de24d7bff1643f7360ba11985**.

## 1. The same scalar at two different widths

At $t=m/\sqrt{1-m^2}$ let $u=b/k$ as in rows §2. For any
ternary width $d$ and one child or parent $I$ of width $d$,
put
$$
 \begin{aligned}
 v_d(x)&=d^{-2}R_{I,x}^T f(x),\quad x\in I,\qquad v_d=0
                                                     \text{ outside }I,\\
 \mathcal X_d(t)&=\max_{\|f(x)\|\le1}
           \mathbb E_m\langle v_d,B_t v_d\rangle .
 \end{aligned}                                                       \tag{1}
$$
The maximum is over deterministic data, after integration.
It exists by compactness at fixed cutoff. The cell position
is immaterial by signed translations. This quantity differs
from $X_d(t)$ of [levels §2](overlap_thermal_probe_levels_dec24.md),
the trace for constant data.

For all $d$ the expected kernel in (1) is exactly
$\mathbb E_m H_I(B_t)\otimes1_{\rm color}$ in the corner
frame. Indeed for each gauge transformation the two transports
and the operator transform with only a common rotation at the
corner remaining. Haar average this rotation and use the
normalized color trace as in diagonal §2. With $b$ at fixed
positive physical width,
$$
          \boxed{\displaystyle
       |\mathcal X_b(t)-\mathcal X_u(t)|
                     \le C\ell^{21/2}\beta^{-1/64}.}                \tag{2}
$$
Apply [diagonal (2)](overlap_thermal_probe_diagonal_dec24.md)
to $Y=B_t$ and the same data twice. On taking expectation
the comparison quadratic is the arithmetic mean of $k^4$
width-$u$ tests, by the preceding exact identity. Its maximum
equals $\mathcal X_u(t)$ since any optimizer on one child
can be repeated in lifted coordinates on all of them.
The error bound is uniform before maximizing. The same argument
works at each of the fixed widths, and two fixed nested widths agree up to
$C\ell^{21}\beta^{-1/16}+C\sqrt{L/b}$ in their normalized
tests. Levels (1) alone would retain an upper transport
acting on the data in a smaller cell. It can depend on
the lower matrix.

Indeed for the larger width $b'=3^j b$, $j$ fixed, take
exactly the same $u$ in diagonal (2), using $3^j k$ in
place of $k$. Equation (2) follows with $b'$ in place of $b$
and a constant depending on $j$. One may also compare the
two widths directly in expectation by replacing the fixed
upper grid of $3^{4j}$ children using products (1), trimming
as in diagonal §2. On the independent array all cross terms
are zero, since there is only one root. The one unaveraged
root has the normalized color trace **after** expectation by
gauge invariance there. Restoring the layers costs
$C\sqrt{L/b}$. This gives the sharper fixed-ratio bound just
stated.

## 2. A necessary estimate with no absolute inverse bound

Write $G=mD_m^{-1}$. By the original overlap circle or
[site covariances (3)](overlap_cell_covariances_dec12.md),
$$
 G^\dagger G=B_t,\qquad
                 (1+m)\operatorname{Re}G=m\,1+B_t .                \tag{3}
$$
To see the first identity use
$|D_m|^2=m^2+(1-m^2)|D|^2$. The real part of $D_m$ is
$m+(1-m)|D|^2$, yielding the second one.
Choose two distinct ordinary tags with the same tree in one
tested physical cell and with data $\bar f$ and $C f$.
They are allowed, including at identical supports.
The real part of their source coefficient after integration is
$$
 (ab)^4\,\frac{a}{m(1+m)}
    \left(m\|v_b\|^2+\mathbb E_m\langle v_b,B_t v_b\rangle\right).
                                                                         \tag{4}
$$
Here $\|v_b\|$ is deterministic, both transports are real and
commute with $C$, and the field-order sign is minus if the
two fields are used instead of their source coefficient.
One can choose any fixed box containing a whole tested cell.
The two labels may be different copies of the same family.
Thus a necessary condition for uniform vanishing of the
ordinary surplus, even in the integral of degree two alone,
is
$$
                            (a/m)\mathcal X_b(t)\longrightarrow0.   \tag{5}
$$
In particular cancellations under a constant gauge test cannot
remove a violation of (5). By (2) the test can be made at $u$.

## 3. A sufficient rate for every ordinary multiplicity

With constants depending on the fixed widths and box, for any
ordinary column $v_i$ of rows §1,
$$
 \mathbb E_m\|G C^{-1}v_i\|^2
      \le C\big(\mathcal X_u(t)+\ell^{21/2}\beta^{-1/64}\big).
$$
For trees use (3) and split the column over its own physical
cells. The squared norm of the sum costs at most the bounded
number of cells times the sum of their squared norms.
Use (2) with the actual width and the charge-rotated data.
Use rows (2) for the other two paths. Hence for the exact
ordinary skew matrix, the first absolute moment of each
entry is bounded by $C(a/m)$ times the square root of the
last bracket. Apply the exponential difference estimate of
series §2, comparing (1) there to its exact mixed exponential
$H_{\rm mix}$. This gives
$$
 \boxed{\displaystyle
 \mathbb E_m\|H-H_{\rm mix}\|_r
   \le C_R\frac a m e^{C_R(1+a/m)}
          \left(\mathcal X_u(t)+\ell^{21/2}\beta^{-1/64}\right)^{1/2}.}
                                                                         \tag{6}
$$
For example **any** upper bound
$\mathcal X_u(t)\le C\beta^{-\epsilon}$ with fixed
$\epsilon>0$ suffices on the complete window in rows (1).
The mixed term goes to its own graph prescription by series
(4) and gauge (2), also for the bounded arrays if the
prescription uses the discrete sums. Countably many tags
and any fixed total radius are allowed.

At $m/a$ bounded away from zero in this window, (5) and (6)
give an equivalence for the vanishing test. At the lower
end they give different rates. Neither estimates
$\mathcal X_u$ from above by a vanishing quantity there.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

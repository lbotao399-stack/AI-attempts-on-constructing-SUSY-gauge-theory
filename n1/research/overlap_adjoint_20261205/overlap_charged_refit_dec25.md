# Keeping both kinetic readings fixed in the mass comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap B08.5 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [ball (1)–(5)](overlap_charged_ball_dec25.md)
at **41c23a134a1f1869dacb71683d77d2f121ca7000**.
The original critical trajectory is unchanged.
We give an analytic comparison through it for
which the two kinetic readings stay exactly
at their prescribed values.

## 1. Three independent variables

First shift the **massless** target from $x_*$
to $x_*+\lambda$ in [trajectory (4)–(6)](overlap_occupied_trajectory_dec24.md)
with all thresholds fixed. Allow a closed
complex disk in $\lambda$ of fixed positive
radius strictly inside the original disk.
All statements about auxiliary parameters
use the numerator integrals before physical
vacuum division. At this shifted solution form
the inverse matrices for the charged probes
as in [continuation §1](overlap_division_continuation_dec25.md),
blob **bd2785fc5830c219a381d9bb9764159d89393331**.
The equality of the two diagonals and of the
two off-diagonals continues holomorphically
from the real interval by scalar §1. The
eigenvalue on $v$ stays nonzero since every
factor is invertible. Here and below write
$b_N(\lambda)$ for (3) of [scalar](overlap_charged_scalar_dec25.md)
on that massless history. It satisfies
$$
       0<|b_N(\lambda)|\le a_0 L^{-99N/100}.
$$
The bound uses the operator norm in inverse
(2), including on complex inputs. Use the
physical bare parameters
$$
     \beta_{\rm bare}=\beta_N(\lambda)-2\kappa,\qquad
                     m=b_N(\lambda)u .                             \tag{1}
$$
No stability of a quotient of inverse products
at different displacements is needed. The
source is always expressed on the unperturbed
columns of its own massless history. Ball §§1–2
hold uniformly on this disk: the coefficient
bounds and fixed tests in continuation §1 are
exactly the complex estimates required there.
The argument uses no positivity for complex
parameters.

As the third variable add $z$ to the fitted
wave on the **last** transfer only. Hold
$b_N(\lambda)$ in (1) fixed in this change.
Keep the last total wave inside the half-disk
of [wave §3](overlap_occupied_wave_dec24.md).
This allows a fixed positive radius in $z$,
since the fitted value has modulus at most
$3r_z/32$ there and $x_0=x$ is fixed. The
coarse links for the two readings are held
on the weak chart. The last wave acts on
the whole ket by $e^{zn/2}$ in centered degree
$n$ relative to the solution at $z=0$.
It has no effect on the empty word. Hence
it does not alter the measured law.

Here are details of the uniformity of this
last step. Through level one use ball (1)–(2).
At the last step use the regular family **before**
the short normalizations of wave (5). It has
the same bound at the varied wave up to a
fixed factor by that estimate. All marked
increments have an absolute output bound
$C_{L,h,x}r$ at small $r$. Indeed apply the
single-occurrence and connected estimates
of [local §2](overlap_division_local_dec24.md)
and [connected §§2–3](overlap_division_connected_dec24.md)
at $x_0$, without using a vanishing projection
on the output. The rectangular inverses and
both end sums hold on the entire allowed
wave disk by integrand §1. In the hit expansion
the change from zero wave costs at most
$C_L |z_0(\lambda)+z|$ per changed kernel
with the same length bounds, by components
§3. Its additive graph term costs at most
$C_A h^2 |z_0(\lambda)+z|$ plus the
$p g |z_0(\lambda)+z|$ remainder of wave (5).
The missing path indicators have their paid
seed, also for the scalar change. These are
the same upper bounds with the radius $r_z$
in place of the fitted value. They consume
only fixed small reserves after delay. For
example the linear estimate can use a fixed
multiple of $L$ times the input bound, and
the remaining series is at most
$p_0 |G|^2/(1-p_0 |G|)$ for the input
increment of size $|G|$ with fixed enlarged
$p_0$. Decrease $r$ once if necessary. This
is one application at $s=0$, with no subsequent
input. The preliminary regular array is
sufficient, since the subsequent rematching
of a short kernel with its mask correction
leaves its intrinsic projected coefficient
unchanged. Likewise an affine scalar
redistribution leaves the full line in
trajectory (2) unchanged. All estimates
include fixed supports and the link jets
through six. Absolute local convergence
and the fixed domains give joint holomorphy.

## 2. The exact two-variable fit

Use the value of [trajectory (2)](overlap_occupied_trajectory_dec24.md)
minus $x_*$ as the first residual and use
[wave (1)](overlap_occupied_wave_dec24.md)
on the opposite-type coefficient of the full
logarithm as the second. Denote them in order
by $F_g,F_f$ and their column by $F$.
The scalar in trajectory (2) is the actual
line at (1) with the varied wave, **including**
all marked scalar increments. Field-independent
extractions have zero Hessian. Use the
fixed reference subtractions $S_{\rm loop},I_0$
and the same denominator $G_{q_g}(S_{\rm cl})$.
Near the identity the line is nonzero by
the exponential representation in §1 and
ball §4. The logarithm under the Hessian
is thus well defined locally. These functions
and the signed reading $\mu_0/a_0$ are bounded
uniformly in $N,i$ on a fixed smaller polydisk.
For the scalar this follows directly from
the anchored second derivative bound divided
by the number of roots, since $q_g$ and
$\tau(x)$ are fixed and the direction has
size at most $1/q_g$ in the unit color
normalization. The denominator is bounded
below by reset §3. For both fermion readings
use the two-leg sums with normalized plane
waves and fixed $q_f$. The background
constants of the scalar, even when extensive,
are never bounded by a per-test variation
before taking the Hessian.

At $z=u=0$, exactly
$$
       F_g(\lambda,0,0)=\lambda,\qquad
                    F_f(\lambda,0,0)=0 .
$$
At the origin, in the order of variables
$(\lambda,z,u)$, the derivative is
$$
  D F(0)=
     \begin{pmatrix}
          1&\partial_z F_g&0\\
          0&\partial_z F_f&0
     \end{pmatrix},\qquad
            |1+\partial_z F_f|\le3/16 .                           \tag{2}
$$
Indeed the last inequality is the Cauchy
bound on the map $z_0+W_{q_f}(E'(z_0))$
in wave §3 evaluated at the solution.
Charge gives both zeros in the last column
by action §4. The full residuals are even
in $u$ and the signed mass reading is odd.
This is the centered family with the
conversion to original sources in action
(3), also on varying $\lambda,z$.

Let $A$ be the first two columns of (2).
Its inverse is uniformly bounded by the
triangular formula, using the uniform
Cauchy bound on $\partial_z F_g$. For
$w=(\lambda,z)$ iterate
$$
                   w\longmapsto w-A^{-1}F(w,u).
$$
For completeness, take a uniform upper
bound $K\ge1$ on $\|A^{-1}\|$ and on
second derivatives in operator norm on
a smaller polydisk. Use the maximum norm
on inputs. Take closed radii $\rho$ therein
with $2K^2\rho\le 1/2$. On
$\|w\|\le\rho$, $|u|\le\rho$ the map has
derivative in $w$ of norm at most
$2K^2\rho$. Its value at zero is at most
$K^2|u|^2$ by (2). It therefore maps the
closed ball into itself. Iteration gives
a unique solution there, holomorphic on
the open disk and real for real $u$.
Furthermore
$$
          w(-u)=w(u),\qquad \|w(u)\|\le2K^2 |u|^2 .                 \tag{3}
$$
The solution at zero is the original one.

On this solution denote the physical
coefficient $\mu_0/a_0$ by $\widehat f_N(u)$.
It is odd. Differentiating at zero and using
(3) gives **the same** derivative as in ball
§4, in $[3/4,5/4]$. By the uniform bound above
and the Cauchy estimate of ball §4, on a
fixed smaller disk
$$
   \tfrac12 |u-u'|\le
    |\widehat f_N(u)-\widehat f_N(u')|
                   \le\tfrac32 |u-u'| .                            \tag{4}
$$
All local radii here are independent of
ultraviolet depth and period. For real
$u\ge0$ in this neighborhood (1) is a
physical mass since $b_N(\lambda)>0$.
Complex and negative marks only served
to compute derivatives. Equation (4)
does not estimate the normalized Ward
determinant or its inverse.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

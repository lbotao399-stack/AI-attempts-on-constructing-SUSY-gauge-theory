# The inherited two-leg cancellation with just one box average

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [end bounds (1)–(8)](overlap_occupied_ends_dec24.md)
through **0afc50cc455cf26c65bba6adf0971402a7554c6e**.
This addresses the flat two-open-leg term at
[November (120.5)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
for the actual composed free box, with the same input
position power two. The fourth-power column of that
calculation admits two pointwise fine differences. We
use one square-summed difference at each end.

## 1. The estimate

Let $k(z)$ be a translation kernel on the fine cover
with the projected symbol of §119.2 of the manuscript.
Write $J(z)$ for the coefficients of
$$
 P_{<}(p)=(1-P_M(p))
     \left(\sum_{\substack{z\in\mathbb Z^4\\\mathrm{displacements}}}
                        e^{\mathrm i p\cdot z} k(z)\right)P_M(p).
$$
All symbols act on the original spin and color space. Assume
$P_{<}(0)=\partial_\mu P_{<}(0)=0$ on all four axes.
The derivatives here include both band factors. Work with
the weight
$$
        \|k\|_\rho
         =\sum_{\substack{z\in\mathbb Z^4\\\mathrm{displacements}}}
                   (1+|z|_1)^2 e^{\rho |z|_1}\|k(z)\|.
$$
This is the full second moment with a separate exponential
weight; $\rho=0$ is allowed. In position coordinates the
flat inherited graph derivative from
[rectangular (8)](overlap_occupied_determinant_dec24.md)
has kernel
$$
 K(Y)=\sum_{\substack{x,z\in\mathbb Z^4\\
                           \mathrm{fine\ sites\ and\ displacements}}}
               E_p(x,0)^\dagger J(z) E_h(x+z,Y).                    \tag{1}
$$
The subscripts $p,h$ on the ends denote particle and hole.
Their range projections already supply $1-P_M,P_M$, so
inserting these projections in $J$ preserves (1).

There are $\rho_0>0$ and $C$ independent of $L,M$ such
that for $0\le\rho\le\rho_0$
$$
                  \boxed{\|K\|_\rho\le C L^{-1}\|k\|_\rho.}         \tag{2}
$$
Here the output distance counts coarse steps. The proof
also gives the two-rate bound $\|K\|_{\rho'}\le
C L^{-1}\|k\|_\rho$ when $0\le\rho'\le\rho_0$ and
$\rho'/L\le\rho\le\rho_0$. It applies in either row or
column order. These are deterministic estimates on the
entire linear operation, uniform in the sizes of the
short patches on which the input is read.

## 2. Proof

By exponential decay of both band kernels,
$\|J\|_\rho\le C\|k\|_\rho$ after taking $\rho_0$ small
enough. The two hypotheses give
$$
 \sum_{\substack{z\\\mathrm{displacements}}}J(z)=0,\qquad
 \sum_{\substack{z\\\mathrm{displacements}}}z_\mu J(z)=0.
$$
For a shift $T_z f(x)=f(x+z)$ and
$\nabla_\mu=T_{e_\mu}-1$ with lattice unit step $e_\mu$,
replace $T_z$ on the second end in (1) by
$$
      T_z-1-\sum_{\substack{1\le\mu\le4\\\mathrm{axes}}}
                                         z_\mu\nabla_\mu.           \tag{3}
$$
There is no assumption of positivity or commutation of
the matrices $J(z)$.

For a shift $u$ on one of the ends, with $d_1,d_2$ each
zero or one fine difference, the sum over $x$ and $Y$
of the product of the two end norms times
$(1+|Y|_1)^2e^{\rho'|Y|_1}$ is at most
$$
       C L^{1-d_1-d_2}
          (1+|u|_1/L)^2 e^{\rho'|u|_1/L}.                           \tag{4}
$$
To see this write $x=L X+r$ in the actual cell. The
parent cell of $x+u$ differs from $X$ by a vector whose
coordinates are floors or ceilings of $u_\mu/L$.
There are at most sixteen possibilities. For each, fix
$X$ and the second coarse endpoint relative to that
parent. The shifted offsets are injective within the
piece. Cauchy–Schwarz on the offsets gives the two cell
square norms in (8) of the end bounds. Sum over $X$ and
the relative endpoint with their exponential weights.
The triangle inequality for the three coarse displacements
gives the two displayed shift factors, with the bounded
rounding loss absorbed by $C$. The exponential rates
in (8) also absorb the two endpoint polynomials.
This proves (4), including differences across cell faces.

For $|z|_1\le L$, expand (3) along a path of $|z|_1$
signed coordinate steps. Each forward step contributes
a forward difference at the preceding partial displacement.
Each backward step contributes a negative forward difference
at the new partial displacement. Subtract that same signed
difference at zero displacement. The difference of its two
translates is a sum of at most $|z|_1$ translates of two
first differences by a second path expansion. Thus (3)
is a signed sum of at most $|z|_1^2$ such terms with
shifts of length at most $2|z|_1+2$. In the full sum over
$x$ integrate one difference by parts. This shifts its
argument by at most one and puts that difference on the
first end, with a minus sign. Formula (4) now gives
$C|z|_1^2/L$ for this part before $\|J(z)\|$.

For $|z|_1>L$ keep (3) as written. Its three terms cost at most
$$
 C\left[L(1+|z|_1/L)^2 e^{\rho'|z|_1/L}
                             + L + |z|_1\right]
             \le C' L^{-1}|z|_1^2 e^{\rho |z|_1}
$$
by (4). This split prevents the output position weight
from requiring a fourth fine moment. Summing gives (2).
The transposed adjoint kernel has the same cancellation,
so the column version follows as well.

## 3. Patch and thermal readings

At a short fine patch with anchor $o$ and two sites
$u,v$, let $d_o$ be the larger of their distances to
$o$. In maximum norm the displacement on the lift has
length at most $2d_o$, hence $|v-u|_1\le8d_o$.
A connected cover by $n$ balls of maximum radius $b$
gives $|v-u|_1\le4n(2b+1)$ using nearest touching
balls. In particular a choice $\rho=\min(\rho_0,1/[8(2b+1)])$
pays the input of (2) from the two-leg part of
(119.5), up to a constant. To check the anchor count,
sum the row with its first slot fixed over all translated
terms of a given shape. For each ordered slot pair of
that shape exactly one translation puts its first slot
there. This is the same multiplicity as in the per-anchor
coefficient sum. The two-site output has a connected
cover of size at most $C_0(1+|Y|_1/b')$ in coarse
radius $b'\ge1$ by following a coordinate path. With
$b\le 2b'$, $b'$ sufficiently large and $L$ sufficiently
large independently of $b'$, one can take
$\rho'=C_0/b'$. Thus (2) also pays this two-site cover
and position power. This count is for the aligned flat
kernel. Additional reads of a varying field, or a mask
that prevents the alignment, must be paid separately.

For a finite torus periodize the input lift, the two
ends and the output. The sums converge absolutely.
In the convolution the winding character of a concatenation
is the product of those of its factors. Thus the finite
answer is the periodization of (1), and the torus norm
using shortest distances is bounded by the cover norm.
For a common lifted flat color gauge the kernel must
also intertwine the color action under simultaneous deck
translations. For a translation kernel this means $J(z)$
commutes with each holonomy. It holds for the color-invariant
identity-background input, because the free ends and
projections act as the color identity. With this condition
each holonomy can be moved past the intermediate kernel,
giving the same periodization proof. An arbitrary constant
color tensor need not have this property.
In particular (2) needs no antiperiodicity of the spatial
directions. At a fixed finite period it uses the projected
**lifted** moment conditions; a zero value on one mesh
point alone would not give (3).

For successive unperturbed transfers on the cover
the projected value and first derivative still vanish.
Indeed in alias coordinates (1) is the sum of the two
end factors around $P_{<}(q_l)$. The principal factor
is regular by (6) of the end bounds, and each other
alias has a zero in **each** end at $p=0$ from a
nonzero alias component of $h_L$. Differentiation therefore
gives zero also for $j=1$. At identity the graph after a
step is again the free reference. Equations (2) and (8)
of rectangular transfer and composition of (2) of the
chain give the direct width-$L$ derivative for the
whole sequence by the chain rule. In particular along
$L=3^m$ the complete flat inherited two-leg derivative
has bound $C3^{-m}$, with only one $C$ even for a long
sequence. The estimate does not bound the nonlinear
gauge fluctuations or their exceptional supports.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

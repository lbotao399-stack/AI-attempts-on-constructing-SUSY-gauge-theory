# Recovering a tensor from the cells

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

## 1. The restricted norm

Use $V,\delta,h,M$ in [Setting (1)–(2)](setting.md).
Let $\tau$ be an alternating coefficient tensor
in $m\le M$ ordinary complex arguments, represented
by columns in $V$ in each slot. Fixed signs in the
slots are allowed. In that case use alternation
within each sign, and the order sign for moves
between the signs. All frames below are chiral.
Write $T$ for the full counting Hilbert norm
of $\tau$ including the original numerical
multipliers, if any.

There is a partition into cores with cell frames
as in [Packets](packets.md) and separation
$\rho\ge h/(64M)$ for which
$$
               T\le 2\,H(\tau).                                    \tag{1}
$$
Here $H(\tau)$ uses the same restricted list rule
with no additional arguments. The tensor need
not be a physical word. In particular this will
be used on a word with only the ordinary-ordinary
form truncated. The sum of the complex dimensions
of the plus frames is at most
$$
        J_1(R+k),\qquad J_1=\lfloor d/h\rfloor^4,\qquad
        k=\dim_{\mathbb C} E_{\{0\},+},                             \tag{2}
$$
since the mark adds a possible direction only on
the minus side.

## 2. One common choice of the boundaries

Divide each torus axis into $\lfloor d/h\rfloor$
equal intervals of length $b_0\in[h,2h]$.
Use $K=64M$ possible translations, shifting all
four origins by $j b_0/K$ for the **same** $j$,
$0\le j<K$. Keep a core in each box by removing
the points at distance **strictly less** than
$b_0/K$ from any boundary plane. Distinct cores
are separated by at least $2b_0/K$ and each
has diameter at most $4h$. Use $\rho=h/K$ below.

A fixed coordinate on one axis fails at most two
offsets. Thus each physical site fails at most
eight. In the original site basis any fixed
$m$-tuple is lost for at most $8m$ offsets.
Weight it by its squared tensor entry. Averaging
over the offsets retains squared mass at least
$7T^2/8$ for some **one** offset, without any
condition on the individual position weights.
For $m=0$ use any offset. See
[Margins](Margins.lean).

Keep that offset and change to paired frames
in the cores. For a core $C$ take the space
$U_C=\mathbf1_C V$. The map $\mathbf1_C:V\to U_C$
commutes with the spin partner. Its squared
singular values are the nonzero
$\lambda_i(V,C)$, each twice. Choose the frame
in $U_C$ as an orthonormal left singular basis
with one leading quaternion line $D_C$
designated. It can be chosen chiral even at
ties, since the restriction splits by sign.
Use a zero projection for an empty cell.
The sum of the squared entries retained in the
cores is unchanged by this choice. In fact the
tensor restricted to any product of cores is
already supported on their local spaces. This
proves (2) as well.

## 3. Lose only the second local direction

Write $Q_C$ for projection onto
$U_C\ominus D_C$. The spectral theorem and
(2) of Setting give
$$
          \|Q_C v\|^2\le\delta\|v\|^2\qquad(v\in V).                \tag{3}
$$
Indeed the core lies inside the specified ball
about any one of its sites, and the second
quaternion eigenvalue is monotone by the
min–max principle. This inequality uses the
projection of the vector in the **whole**
space $V$.

For ordered distinct slots $i,j$, look for a
non-leading coordinate in $i$ in a core also
occupied in $j$. Its squared mass is at most
$$
     \sum_C\| Q_C^{(i)}\Pi_{U_C}^{(j)}\tau\|^2
           \le\delta\sum_C\|\Pi_{U_C}^{(j)}\tau\|^2
           \le\delta T^2 .                                        \tag{4}
$$
The superscripts denote the arguments. For the
middle bound, fixing the $j$th coordinate in the
core leaves a tensor with its $i$th argument
still supported in $V$. Apply (3) in each slice.
The sum has **no number of cells** in the bound.
It is harmless to leave all the other slots
unrestricted throughout (4).

For clarity, when accounting for margins first,
use as the slice budget the **whole** $T^2$,
not just the norm inside the cores.
Equations (3)–(4) imply a loss
at most $M(M-1)\delta T^2\le T^2/64$.
In what remains a multiple visit lies in a
single designated quaternion line. Any three
complex choices there repeat a member. So do
any two with the same spin coordinate. These
terms vanish by alternation. The rest are
exactly the allowed single and double visits.
We have retained at least $55T^2/64$ in the
restricted norm, proving (1).
See [Crowding](Crowding.lean).

Neither the offset nor the local bases need
be used in a regulator. They prove uniform
bounds for the original spectral tensor.

# Reduction to polynomial width at the actual physical mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original law (1)](overlap_thermal_probe_target_dec24.md),
[two buffers (2)–(3)](overlap_thermal_probe_bridge_dec24.md)
and [the translated projection bound (1)](overlap_thermal_probe_rank_dec24.md)
through **4ba88fb3a73224ed35f0af0115b41cab9f27032d**.
Keep $e^{-B\beta}\le m\le e^{-b_0\beta}$,
$t=m/\sqrt{1-m^2}$, $\ell=1+\log\beta$,
$L=\lceil\beta\ell^2\rceil$, $d=\lceil C_1\beta^{23/16}\rceil$,
$\delta=\ell^{35}\beta^{-1/2}$ and $\eta=\ell^{53}\beta^{-21/16}$.
In particular $B_t=t^2/(A^2+t^2)$ retains every zero mode.

For a single width-$b$ cell and two bounded deterministic
profiles use the columns $v,w$ and diagonal sum $Z_u$ of
[levels §1](overlap_thermal_probe_levels_dec24.md).
Take $u\ge4L$, $b\le N/32$ with $b/u$ any power of three.
For the positive test of [positive (1)](overlap_thermal_probe_positive_dec24.md),
$$
 \boxed{\begin{aligned}
 |Z_b(B_t)-Z_u(B_t)|&\le C\left(\sqrt{L/u}+\beta^{-1/5}\right),\\
 |\mathcal X_b(t)-\mathcal X_u(t)|
                    &\le C\left(\sqrt{L/u}+\beta^{-1/5}\right).
 \end{aligned}}                                                       \tag{1}
$$
For example at the least ternary $u\ge\beta^{5/4}$ the cost
is at most $C\ell\beta^{-1/8}$ even for $b$ exponential
in $\beta$. This includes the signed conditional sum left
in [centered §3](overlap_thermal_probe_centered_dec24.md).
Only the *small-cell reading itself* remains in this test.

## 1. A cross term through a common cut

Consider two distinct children of ternary width
$n\ge\beta^{10000}$ of one parent. Use first their own
descending columns $v_1,v_2$ with site norms at most $n^{-2}$.
Then
$$
 \boxed{\displaystyle
 \mathbb E_m|\langle v_1,B_t v_2\rangle|
 \le C\left[\beta^{-2}+\ell^{30}
       \left(\frac{\delta}{1+\log n}+\eta+\beta^{-8}\right)\right].} \tag{2}
$$
The absolute value is **inside** the expectation.

Pick an axis along which the children differ. Order them
from left to right in the lift. Put $l=\lfloor n/\beta^4\rfloor$.
Delete the last $4l$ layers from the left one at cost at
most $2\sqrt{l/n}$ in norm. Place the end of the undeleted
full left cell at coordinate zero, i.e. its original sites
are $-n,\ldots,-1$. The second cell starts at zero or $n$.
Translate both by $0,\ldots,l-1$ along this axis and by
every common transverse translation. All $M=N^3 l$ resulting
pairs have their restricted left and right supports in the
same two intervals $E_1,E_2$ respectively of two buffers §1.
Indeed the left ends no later than $-3l-2$ and the right
starts no earlier than zero. Use a length-$d$ buffer starting
at $-2l$ and another starting at $N/2$, since $d<l$ and
$3n\le N/32$. Both exterior intervals are longer than $d$.
The two lists of origins are each distinct. Restore the
spin seam under translation. Thus all translated absolute
expectations are equal with the transported deterministic
profiles, and we may average these expectations.

On the common torus use the sign square $K$ and its Schur
complement on $E_1,E_2$ as in two buffers §2. No links need
to be resampled. Invert after truncating the off-diagonal
block to $F_0$ there. Exactly as in [outside §1](overlap_thermal_probe_outside_dec24.md)
the two replacements cost $C V^{-2}$ in the norm of the
scaled inverse. The new cross block is
$$
          -t^2 L_1^{-1}F_0
                       (L_2-F_0^\dagger L_1^{-1}F_0)^{-1}.
$$
Its norm is at most two. Its rank $r$ has expectation at most
$C N^3\eta$, by two buffers (3) applied on the original field.
Let $P_1,P_2$ project onto its range and the range of its
adjoint respectively, taking the zero projections at rank
zero. They are **common to all translations** and
$\mathbb E_m r/M\le C\beta^4/n$.

For each translated pair the absolute contribution is
bounded by
$$
 2\|P_1 v_{1,\tau}\|\,\|P_2 v_{2,\tau}\|+C V^{-2}
      \le \|P_1 v_{1,\tau}\|^2+\|P_2 v_{2,\tau}\|^2+C V^{-2}.
$$
The first column denotes the restricted one here.
Apply translated projection (1) on the two lists. Restore
the deletion to prove (2). Using just the bound on the rank
against one particular column would not give the two squared
estimates.

## 2. The sum of all siblings

For a restriction of a width-$b$ column to an $n$-child,
the higher transport is common in the child's corner frame,
including the possible spin sign. Expand its color rotation
in the nine matrix units acting on the prescribed data.
Each scalar coefficient has modulus at most one, and the
resulting columns have precisely the form of §1 times
$(n/b)^2$. Thus (2) applies to each pair with at most a
factor $81(n/b)^4$, without requiring the higher transports
to be independent of $B_t$ or of each other. The number of
ordered sibling pairs is $81\cdot80(b/(3n))^4$ at this level.
The large-width contribution, using $b\le N/32$ and
$\log N\le C\beta$, is bounded by
$$
 C\left[\beta^{-1}+\ell^{30}
          \left(\delta\ell+\beta\eta+\beta^{-7}\right)\right].
                                                                         \tag{3}
$$
Indeed the sum of $1/(1+\log n)$ over ternary widths is
at most $C(1+\log(1+\log N))\le C'\ell$.
Here $\beta\eta=\ell^{53}\beta^{-5/16}$.
Both products of the two projected norms and the conditional
rotation costs were estimated in squared mean.

At $u\le n<\beta^{10000}$ there are at most $C\ell$
levels. Use the single passage in [stopped entropy §3](overlap_thermal_probe_entropy_dec24.md)
with $q\le C\ell$ in the proof of levels (1).
Use the actual signed expectation here, keeping the full
higher transports in both columns. The last $L$ layers
of the smaller child in the chosen direction are removed
at cost $C\sqrt{L/n}$ per level. The other branch has just
one consecutive unpaired passage. The sum at these widths
is at most
$$
          C\left[\ell^{39/2}\beta^{-1/4}+\sqrt{L/u}\right].
$$
Combining with (3) gives the first part of (1).

## 3. Taking the maximum after integration

In a width-$u$ child $I$ the higher transport conjugates
each spin block of the local color kernel. Its color trace
is unchanged field by field. The expected conjugated block
is a multiple of the color identity by gauge invariance
at the upper corner. The same holds for the unconjugated
block by invariance at the child corner. They therefore
coincide after expectation, including when the two corners
agree. The spin sign cancels on the two sides. Consequently
$Z_u(B_t)$ with identical data is exactly the arithmetic mean
of the $(b/u)^4$ child readings with their own corner
transports and normalized data. Its maximum equals
$\mathcal X_u(t)$ by using a maximizing array on each
translated child. This proves the second part of (1).

Thus any polynomial decay of $\mathcal X_u(t)$ at the stated
$u$ would suffice for the whole ordinary surplus on the
[physical window](overlap_thermal_probe_rows_dec24.md),
by [positive (3)–(6)](overlap_thermal_probe_positive_dec24.md).
The trace estimate of levels (2) alone still gives only
$\min(1,C u^4\ell^2\beta^{-3-1/100000})$ there.
No vanishing of this last reading is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

# The opposite-Weyl resolvent on physical means and inclined rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [the opposite-line test (1)–(5)](overlap_spectrum_rows_dec25.md),
[passage (2)–(4)](overlap_division_passage_dec24.md)
blob **3bd287a89c41638c7a064e2696c8ba85c6715346** and
[profiles (1)–(2)](overlap_division_profiles_dec24.md)
blob **4944a3e51a6941f607060b420a0d189d982d270e**.
We keep the real fitted zero-mass law on the specified
periods. No projector derivative enters the proof.

## 1. Two paths and one arbitrary additional site

Fix a root and, on a common lift of coordinate spans
at most $n/2$, a set of sites $y$. Use arbitrary
coordinate-monotone paths from the root to each site.
The signs of the directions can differ for different
sites. Use the site row $f_y$ obtained by transporting
deterministic data of length at most one, in one
chirality. For the moment take one row at the root
per site. Write $D_*=\lceil a^{-1/20}\rceil$ as
in passage §3. If $\rho(y,z)>100D_*$, then for
every opposite coordinate line $e$ at **any** $x$,
$$
       \mathcal Z^{-1}
          \left|\int P(f_y,f_z;e)\,d\mu\right|
                                      \le C e^{C_0 V_0}a^{32}.      \tag{1}
$$
This bound is on a signed integral of the polarized
form. There is no spectator inside it.

To see this take $y$ to be the endpoint of the longer
path in number of bonds, conjugating if necessary.
Distance in the sum metric of the lift from the root
equals the number of steps. If some point $v$ on
the other path were within $10D_*$ of $y$ in
maximum distance, then its remaining length to $z$
would be at most $40D_*$ by the reverse triangle
inequality in the sum metric. This would give
$\rho(y,z)\le50D_*$. Thus the last $6D_*$ bonds
of the longer path miss the entire other path.
They exist since the longer length is greater
than $50D_*$. Use the two stretches from $D_*$
to $2D_*$ and from $5D_*$ to $6D_*$ steps back.
Each has distance at least $D_*/4$ from $y$,
and their mutual distance is at least $3D_*/4$.
One is at distance at least $D_*/4$ from $x$.
The unchanged estimates with one endpoint lost
still give $20a^{-1/100}$ for sufficiently late
cutoffs.

Now expand the polarization into the four-letter
centered word with sites $y,z,x,x$. Its two path
entries are a bounded number of adjoint matrix
elements with the actual spin signs. Along the
chosen stretch one entry traverses the bonds once,
the other does not use them. Apply the proof of
passage (4) at $m=4$ with its separated segments
on that stretch. Endpoint differentiation there
does not act on a coincident $x$ slot. In particular
there is no need to exclude $x=y$ or $x=z$. The
real adjoint matrix can be transposed or conjugated
in this argument. The derivative bound of
[bonds (2)](overlap_division_bonds_dec24.md) is
for the undivided word at all ranks. This proves (1).

## 2. A row on one cell

Let $\sum_y |c_y|^2\le1$, in counting norm on this
set, and put $f=\sum_y c_y f_y$. Then
$$
         \mathbb E_0\|fK\|^2\le C a^{-1/8}.                          \tag{2}
$$
Use rows (1), polarizing before summing opposite
lines. The far terms have total contribution at most
$C e^{C_0 V_0}a^{32}n^8$ by (1), the three color
choices per site, and $\sum_y|c_y|\le n^2$.
For the remaining terms sum rows (5) over $x$.
The maximum row sum and maximum column sum of the
resulting restricted matrix are at most
$$
      C A \sum_{\substack{0\le j\le100D_*\\
                            \mathrm{distance\ shells}}}
                     (1+j)^{7-2\theta}
              \le C A D_*^{8-2\theta}.
$$
The counting $\ell^2$ bound follows by
$2|c_y c_z|\le|c_y|^2+|c_z|^2$.
Since $1/1000+(8-2\theta)/20<1/8$, the
onsets in rows §3 give (2). This proof also
bounds the larger, still undivided, right side
of rows (1). It allows different data at every
site and no profile regularity. In particular
a row can consist of just one site.

## 3. All the means

Use profiles (2) with the same weights on the
joint tower. At a single width $h$ the squared
norm under $\mathbb P_0$ after applying $K$
has no terms between two different cell roots.
Indeed $KK^\dagger$ is gauge covariant. After
the transports have been included, an independent
Haar rotation at the unmatched root has a single
adjoint entry and integral zero. Equivalently,
sum over the color of the opposite line in
rows (1) before applying the rotation. That
sum of complete pairs is invariant also when
its position is the unmatched root. This works
for the larger positive evaluation as well.
At a single root $h^{-2}$ times the site
profiles gives counting norm at most one.
Hence (2) on a width holds with its right side
multiplied by $\sum_X |w_{h,X}|^2$.

For the sum over widths apply Cauchy–Schwarz
in their number. This costs at most $C(1+\log n)$
in the squared estimate. Splitting the chiralities,
including finitely many further path rules and
using (2) for the [inclined physical rays](overlap_radial_target_dec23.md)
with their fixed anchors gives
$$
  \mathbb E_0\|fK\|^2\le C_B a^{-1/7},\qquad
  \|f\|^2\le C_B(1+\log n).                                         \tag{3}
$$
Here the second estimate is pointwise in all
links. For rays the factors $a^2$ on a fixed
compact box $B$ give bounded counting norm and
the rounded segments are coordinate-monotone.
Require the common enlarged compact lift to
fit in half a period. The constant can depend
on the number of anchors. We have used
$1+\log n\le C a^{-1/56}$ after delay.
The original descent at every ternary width
satisfies the same geometry within its own cell
without a restriction on the total union of cells.

For example with any other ordinary row $a^{1/2}g$
of $\mathbb E_0\|g\|^2\le C_B(1+x_N)^C$, rows (3)
gives at most $C_B a^{9/10}$ for the absolute
variation of the entire singular measure. This
holds both on $s<\delta a$ and its complement,
with unrestricted choice of $\delta\ge0$. Indeed
$1-1/14>9/10$. It also holds for mixed chirality,
before the gauge integration in the absolute-value
order of that formula. Blocking noise and mixed
equation contacts remain exactly as specified there.
The physical current power with two additional
inverse powers of $a$ is a separate test.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

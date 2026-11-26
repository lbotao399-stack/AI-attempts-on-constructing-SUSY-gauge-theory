# A larger mass domain for the complete repeated free Wilson operator

26 November 2026, Asia/Shanghai. Human operator: Li Botao. Author:
ChatGPT, GPT-6 Astra Pro, coordinating agent. Wilson–Majorana route;
bounded contribution to Issue #149, with the B08 and C15 interfaces.

## Statement and exact inputs

This proof enlarges the mass disk of the **actual repeated free family**
from `1/(2^20 pi^2)` to `1/64`. It keeps the original momentum tube,
all aliases, four spinors, three adjoint colors, the contact covariance,
and the exact mass transport. It does not replace a repeated operator by
a new bare Wilson matrix. The pointwise compact-field statement in the
companion recentering proof has a different scope.

The immutable input is main
`aac65b7e7e20d09d761487254c62fb962c06301c`:

- `n1/research/stage35_20261124/sources/free_blocked_fermion_family.md`,
  Git blob `9e596906aea8cd1d31d27ef8b5eb45adb2042c75`, equations
  (1)–(5), (10)–(12), and its complete Fourier convention.
- `n1/research/stage45_20261124/mass/complete_mass_chart.md`, Git blob
  `657f3f4e7ece9d08b34e65a90891ef9b35eb1960`, equations (1)–(6),
  (14)–(19), and its full compensation/source identities.

Use exactly their notation. In particular, `m` is the **current
infinite-cover symbol mass**, and the original mass is

\[
 \mu_b(m)=\frac{m}{b-(b-1)m/2},\qquad
 c_b=\frac{1-b^{-1}}2,\qquad b=3^j.
 \tag{1}
\]

The input Wilson matrix is
\[
 D_W(p)=\sum_{\mu=0}^3(1-\cos p_\mu)
             +i\sum_{\mu=0}^3\gamma_\mu\sin p_\mu.
 \tag{2}
\]
The sum over `ell` below is the entire centered `b^4` alias list. The
weights `w_b` are the squared centered box averages of the input note.
Where the original inverses exist,
\[
 G_b(p;m)=c_b+\frac1b\sum_\ell w_b(p,\ell)
          [D_W((p+2\pi\ell)/b)+\mu_b(m)]^{-1},
 \qquad D_b(p;m)=G_b(p;m)^{-1}.
 \tag{3}
\]

Keep the input momentum constants, and replace only its mass radius:
\[
 \delta=\frac1{2^{18}\pi^2},\qquad
 \sigma=\frac1{2^{21}\pi^2},\qquad r_m=\frac1{64}.
 \tag{4}
\]

**Theorem.** The complete matrix `D_b(p;m)` has a jointly holomorphic
continuation to
\[
 |m|<\frac1{64},\qquad
 \|\operatorname{Im}p\|_1<\delta.
 \tag{5}
\]
For all these arguments, independently of depth and volume,
\[
 \boxed{\|D_b(p;m)\|<8\quad(b\ge3),\qquad
         \|D_b(p;m)\|<9\quad(b\ge1),\qquad D_b(0;m)=mI.}
 \tag{6}
\]
At a zero of the physical fine Dirac matrix the statement concerns its
continued blocked matrix, not an inverse on the physical kernel.

## 1. Common elementary bounds

For `|m| <= 1/64`, direct use of (1) gives
\[
 b|\mu_b(m)|\le\frac{|m|}{1-|m|/2}\le\frac2{127}.
 \tag{7}
\]
Write `p=x+i eta`, with `x` in the centered real Brillouin zone.
The subscripts 1 and 2 mean the sum norm and Euclidean norm of the
four-vector, respectively. The inherited complete-weight estimates are
\[
 \sum_\ell|w_b(p,\ell)|\le e^{\|\eta\|_1},\qquad
 \sum_\ell|\partial_{p_\mu}w_b(p,\ell)|
               \le e^{\|\eta\|_1}.
 \tag{8}
\]
For real centered fine momentum the full Wilson inverse has norm at
most `pi/(2|p|_2)` and nonnegative Hermitian part. The full matrix
derivative in one coordinate is at most `exp(|Im p_mu|)`. Therefore
an imaginary shift of an alias changes its Wilson matrix by at most
\[
 \frac{\|\eta\|_1}{b}e^{\|\eta\|_1/b}
                 \le\frac{2\delta}{b}.
 \tag{9}
\]
All numerical comparisons below use the rational bounds
`3 < pi < 22/7`, `pi^2 < 10`, `delta < 1/1024`, and
`exp(t) <= 1/(1-t)` for `0 <= t < 1`.

## 2. Region away from the moving physical zero

Suppose `||x||_1 >= 1`. Every centered real fine alias then has
Euclidean norm at least `1/(2b)`, since `||x||_2 >= ||x||_1/2`.
Thus the massless original inverse is at most `pi b`.

First keep the momentum real and allow the full complex mass disk.
The mass Neumann parameter is at most
\[
 \frac{2\pi}{127}<\frac1{16}.
\]
Consequently the massive original inverse is at most `16 pi b/15`.
The real alias weights are nonnegative and sum to one. The exact
resolvent identity therefore gives
\[
 \begin{split}
 \|G_b(x;m)-G_b(x;0)\|
 &\le\frac1b(\pi b)\frac2{127b}\frac{16\pi b}{15}\\
 &=\frac{32\pi^2}{1905}<\frac15.
 \end{split}
 \tag{10}
\]
For `b >= 3`, `Re G_b(x;0) >= c_b >= 1/3`. This comparison uses
the entire sum and requires no positivity for complex mass.

Now admit the imaginary momentum. Relative to each real massless
alias, its combined perturbation has Neumann parameter bounded by
\[
 \pi\left(\frac2{127}+2\delta\right)
 <\frac{22}{7}\left(\frac2{127}+\frac1{512}\right)
 =\frac{12661}{227584}<\frac12.
 \tag{11}
\]
Every massive complex alias inverse is therefore at most `2 pi b`.
Differentiate (3) with the original matrix ordering. Equations (8)–(9)
give, along the whole imaginary segment,
\[
 \|\partial_{p_\mu}G_b(p;m)\|
 \le2\bigl(2\pi+2(2\pi)^2\bigr)
 =4\pi+16\pi^2<32\pi^2.
 \tag{12}
\]
The segment integral costs at most `delta 32 pi^2 = 1/8192`.
For every vector in the full spin/color space,
\[
 \operatorname{Re}G_b(p;m)
 \ge\left(\frac13-\frac15-\frac1{8192}\right)I
 =\frac{16369}{122880}I>\frac18 I.
 \tag{13}
\]
Its inverse is jointly holomorphic and has norm less than eight.

## 3. The centered weight pays for the complete nonzero-alias sum

Suppose `||x||_1 < 1`. The improvement is to use centering in the
zero-alias weight before bounding the remaining aliases.

In the exact definition of `w_b(p,0)`, take two independent, uniformly
distributed centered box coordinates, each in
`{-(b-1)/2,...,(b-1)/2}^4`. The weight is the average of the exponential
of `i p` paired with their sum divided by `b`. This is an identity for
the finite averaging weights, not an expectation over gauge fields.
Each coordinate of that sum has mean zero and second moment
`(b^2-1)/(6b^2)`; different coordinates have zero mixed moment.

Taylor's integral identity with its linear term canceled by centering
proves
\[
 |w_b(p,0)-1|
 \le\frac{b^2-1}{12b^2}e^{\|\eta\|_1}\|p\|_2^2
 \le\frac1{12}\frac{1024}{1023}
                    \left(\frac{1025}{1024}\right)^2
 =\frac{1050625}{12570624}<\frac1{11}.
 \tag{14}
\]
Indeed the exponential in the remainder has absolute value at most
`exp(||eta||_1)` because every coordinate of the summed box position
divided by `b` has absolute value at most one. The expectation of
the squared modulus of its pairing with `p` is exactly the stated
second moment times `||p||_2^2`.

Equation (8), together with `|w_b(p,0)| > 10/11`, now gives a bound
on the **entire** other-alias sum:
\[
 \sum_{\ell\ne0}|w_b(p,\ell)|
 <\frac{1024}{1023}-\frac{10}{11}
 =\frac{94}{1023}<\frac1{10}.
 \tag{15}
\]
The vanishing at zero momentum has not been imposed on these aliases;
their full nonzero contribution is bounded in (15).

For each such alias, its real fine momentum has norm at least
`(2 pi-1)/b`. Its massless inverse is consequently bounded by
\[
 \frac{\pi b}{2(2\pi-1)}<\frac b3.
\]
The combined mass/imaginary Neumann parameter is at most
\[
 \frac13\left(\frac2{127}+\frac1{512}\right)
 =\frac{1151}{195072}<\frac13.
 \tag{16}
\]
Thus every nonzero-alias massive complex inverse is at most `b/2`.

Use exactly the input note's `E_b`: the contact `c_b` plus the complete
nonzero-alias contribution to (3). Its `A_b` is the full matrix
`b[D_W(p/b)+mu_b(m)]`. Equations (15)–(16) imply
\[
 \|E_b(p;m)\|<\frac12+\frac12\frac1{10}=\frac{11}{20}.
 \tag{17}
\]
The line integral of the Wilson symbol from zero, and (7), give
\[
 \begin{split}
 \|A_b(p;m)\|
 &\le\|p\|_1 e^{\|\eta\|_1/b}+b|\mu_b(m)|\\
 &<\frac{1025}{1024}\frac{3072}{3071}+\frac2{127}
 =\frac{396667}{390017}<\frac{33}{32}.
 \end{split}
 \tag{18}
\]

## 4. Exact continuation through physical zeros

The input note's full, ordered matrix factorization is unchanged:
\[
 G_b=E_b+w_b(p,0)A_b^{-1},\qquad
 D_b=[w_b(p,0)I+A_bE_b]^{-1}A_b.
 \tag{19}
\]
Only the first expression needs `A_b` invertible. The second has a
uniformly invertible bracket throughout the whole region because
\[
 \|w_b(p,0)I+A_bE_b-I\|
 <\frac1{11}+\frac{33}{32}\frac{11}{20}
 =\frac{4633}{7040}<\frac23.
 \tag{20}
\]
It is jointly holomorphic even where `A_b` has a zero, and
\[
 \|D_b(p;m)\|<3\frac{33}{32}=
                  \frac{99}{32}<4.
 \tag{21}
\]
The two regional formulas are the same rational matrix wherever both
original inverses exist. Their invertibility margins give an open
neighborhood of the dividing surface, so they glue holomorphically.
Relabel the complete alias list at Brillouin boundaries, as in the
input family. This proves the periodic continuation in every coordinate.
For `b=1`, the original symbol has real norm at most eight; its imaginary
change is at most `2 delta` and its mass change at most `1/64`, giving
the bound nine. Finally all nonzero alias weights vanish at `p=0`;
the complete continued identity in (3) gives `D_b(0;m)=mI`.

## 5. Full locality, compensation and the exact mass map

Let `[m^n]D_b(r;m)` denote the coefficient of `m^n` in the complete
cover kernel at displacement `r`, as in the input mass-chart proof.
Cauchy's formula and its unchanged Fourier shifts yield
\[
 \boxed{\|[m^n]D_b(r;m)\|
          \le9\,64^n e^{-\sigma|r|_1}.}
 \tag{22}
\]
More generally, inside the disk the full derivatives obey
\[
 \|\partial_m^n D_b(r;m)\|
 \le\frac{9n!}{(1/64-|m|)^n}e^{-\sigma|r|_1}.
 \tag{23}
\]
The entire kernel is periodized with the original thermal signs and
unitary flat twists. The same cover sums bound its weighted rows and
columns; no source coefficient or winding term has been removed.

The exact source note's mass composition remains
\[
 m'=\frac{Lm}{1+(L-1)m/2},\qquad
 \mu_{bL}(m')=\mu_b(m),\qquad
 D_{bL}(p;m')^{-1}=c_L+L^{-1}Q_LD_b(m)^{-1}Q_L^\dagger.
 \tag{24}
\]
The inverse equality is used where both inverse sides exist, and as a
meromorphic identity elsewhere. At a physical zero one retains the full
Gaussian polynomial, its scalar Pfaffian and source coefficients; no
value is assigned to an inverse at that zero. A sufficient complex input
radius for both mass arguments to remain in (5) is
\[
 |m|<\frac{2}{129L-1}.
 \tag{25}
\]
It follows directly from
`L|m|/[1-(L-1)|m|/2] < 1/64`, with no truncated mass series.
For the original real Ward cap and a ratio-three step,
\[
 |m|\le\frac1{2592},\qquad
 |m'|\le\frac3{2591}<\frac1{64}.
 \tag{26}
\]
In particular the **complete free analytic disk** no longer excludes
the period-48 reference root of PR #167, nor the rest of that mass cap,
on this single step. This comparison concerns the two free Dirac symbols;
it does not assert invertibility of the next conditional fine matrix.
The grouped fine-disk and full compensation hypotheses remain separate.
This is a domain comparison only; the Ward-root
existence is the separately scoped input of PR #167, and its geometry
does not imply an arbitrarily repeated scale-three calendar.

The full curved path compensation of the old mass-chart note remains
an interaction, with its original sign. Its equations (16)–(17) apply
with `x=64r` when the new mass Taylor radius is `r<1/64`:
\[
 \left\|\frac12\lambda^TC
       [D_b^{\rm cov}(U;m)-D_b^{\rm cov}(U;0)]\lambda\right\|_{h,r,\mathrm{root},a}
 \le648h^2e^a\frac{64r}{1-64r}
 [S_0(e^{-\sigma/2})+S_1(e^{-\sigma/2})].
 \tag{27}
\]
Here `h,a,S_0,S_1` are exactly the fermion radius, support exponent,
and explicit lattice moments in the cited source; its gauge-radius and
guard hypotheses still apply. The `mI` subtraction, if that was the
previous split, still costs its complete `6rh^2 e^a`. Scalar Pfaffians,
mixed physical-source terms and source contacts remain the exact ones
in the original Gaussian identity.

The old all-compact stabilized-reference comparison consequently has
the improved sufficient disk
\[
 r_{\rm lifted}=\frac{1}{64(1+16M_fK_D)},\qquad
 K_D=9S_0(e^{-\sigma/2}),
 \tag{28}
\]
under the same `M_f`, curvature compensation and source hypotheses.
This does **not** equate (28) with the larger free disk (5). Neither
(27) nor (28) proves that the complete generated interaction fits the
next input budget at the interacting critical mass.

## Review boundary

New proved result: the full free operator's uniform disk (5), the
complete coefficient bound (22), and the exact radius comparison
(25)–(26), with no mode truncation. This removes a particular overly
small free-reference constant in the mass chart. It does not establish
the physical signed source normalization, an interacting root at fixed
output coupling through growing cutoff, the compensated next-input
budget, or whole B08/C14/C15. No official point is requested from this
lemma alone.

`verify_enlarged_free_mass_chart.py` checks the exact rational margins,
centered finite-box moment identities, complete finite alias controls,
mass composition, and a negative control for deleting the contact.
Its finite calculations are separate from the all-depth analytic proof.

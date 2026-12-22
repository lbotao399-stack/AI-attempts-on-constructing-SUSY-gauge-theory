# Physical four-dimensional Wilson readings with local polynomial spectators

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at E07, E10, E12, D02 and D03. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

## 1. Common sequence and sources

Use [the cylinder (1)–(3)](wilson_cylinder_transport_dec22.md)
and [its physical sequence §3](wilson_cylinder_sources_dec22.md),
**3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f** and
**d6ef60c3059d0b6cfe65f76db3145bbcf44ef2cb**. In detail use
$$
 a=(36\cdot3^j)^{-1},\qquad N=36\cdot3^{2j},\qquad
 \beta=4/g^2=4\log N,\qquad |m|\le1/2592 .
$$
The spatial period $L_1$ is any multiple of $N$ beyond the
common threshold $L_*(N)$ of the cylinder, the other three periods
are $N$. Links and spatial spin are periodic, time spin antiperiodic.
Every physical length tends to infinity. Retain the original
negative Majorana exponent, charge division and thermal $Z_1$.
Use [spacetime forest §1](wilson_spacetime_forest_dec22.md) with
$1\le b\le C_0/a$, including $b=3^j$, and the gauge Fourier norm
$\mathcal A_s$ there. Thus $b$ is a common ternary divisor and
$b\ge\beta^3$ if any terminal link products are observed. Every
constant below is uniform over the mass interval and all such
periods, cells and observations at fixed polynomial count bound
and fixed orders including $s$.

Use the following ordered insertions.

* At the front allow no insertion, a single full $S_\mu/g$ or
  a single full $B/g$ of [the original Wilson Ward identity (4)–(21)](../stage30_20261124/wilson/ward/current_and_ward.md),
  **05529a8a27a14f7d99d927dc5f1daac5a51e85f5**. Use a site sum
  with weight $a^{1/2}$ for the current and $a^{-1/2}$ for the
  breaking, keeping all spinor entries.
* Next take $k$ equation rows of $D_W(m)\lambda$ and $l$ ordinary
  rows of $\lambda$ with respective site weights $a^{3/2}$
  and $a^{5/2}$. Use the original common spacetime tree transport
  on **both** types at each site, followed by bounded deterministic
  spin and color covectors. Keep the joint equation subtraction of
  [ordered contacts (3)](wilson_critical_products_dec21.md),
  **a71f928510b93ca042d71b72a31e3ead6c82b118**.
  All $k,l\ge0$ are allowed.
* Include an ordered product $O$ of gauge-singlet local polynomials
  with even total Grassmann parity. Each is a bounded sum of
  monomials of bounded degree in links, their inverses and original
  gluinos within a fixed number of lattice steps of its location.
  Take bounded coefficients and a fixed number of polynomials.
  Their locations can be arbitrary, including coincidences. One
  may also sum each against a compact physical profile with
  weight $a^4$. These are lattice polynomials without extra
  negative powers of $a$ or $g$.

Use a smooth joint test $\Phi$ of the summed positions supported
in a fixed centered box with a fixed margin. Define
$\mathcal T(\Phi)$ by the maximum sup norm after applying
$(1-\Delta)^4$ in any subset of its original arguments, including
the empty subset, with $\Delta$ the physical four-dimensional
Laplacian. Denote by $\mathcal I,\mathcal S_\mu,\mathcal B$ the
three resulting densities in the order of the first item.
Different choices of front field use the corresponding tests.

For some constants $C,D$ the bounds are
$$
 \boxed{\begin{aligned}
 \mathcal A_s(\mathcal I-\mathcal I_{\rm pair})
          &\le C a\beta^D \mathcal T(\Phi),\\
 \mathcal A_s(\mathcal S_\mu)&\le C a\beta^D\mathcal T(\Phi),\\
 \mathcal A_s(\mathcal B)&\le C(g+a\beta^D)\mathcal T(\Phi).
 \end{aligned}}                                                     \tag{1}
$$
Here $\mathcal I_{\rm pair}$ vanishes unless $k=l$. In that case
it is the sum in §2 with **every** equation assigned to an ordinary
row and none to $O$, the remaining $O$ averaged in the original
vacuum with all gauge observations integrated, and constant density
in the observed products. In particular (1) retains the original
fermion equation contact without any further diagonal subtractions.
The vacuum averages of $O$ are not assigned continuum values.

## 2. Original ordered coefficients

In one monomial of the front field let $d'$ be the number of its
gluino slots, zero when absent. In the given order list the
nonequation rows $G$ of the front, ordinary insertions and $O$.
For the covectors $F$ of the equations before $D_W(m)$ put
$M=FC^{-1}G^T$, with $C$ the original charge matrix. At fixed links
use ordered contacts (3) with all positions of $O$ appended:
$$
 (-1)^{d'k+k(k-1)/2}
 \sum_{\substack{J'=\{j_1<\cdots<j_k\}\\{\rm partner\ columns}}}
 (-1)^{\sum_{i\ {\rm ordered\ partners}}(j_i-i)}
              \det M_{J'}\, I(G_{(J')^c}).                        \tag{2}
$$
Here $I$ is the undivided Berezin integral in the original
orientation. Appending the columns of $O$ to the right has not
changed the sign for moving the equations to the front.
Expand the determinants with their actual permutation signs.
The identity is polynomial at every zero. There is no
configurationwise division.

An ordinary partner identifies two sites, cancels both identical
orthogonal transports and gives a deterministic on-site $C^{-1}$
contact with the two covectors. Its shared $a^4$ sum costs a constant.
Let $q$ count assignments to front slots and $h$ those to $O$.
The latter sites are now fixed after fixing $O$. The former
are at the moving front anchor or within one step by (5),(19)
of the Ward identity. The number of ordinary labels left is
$$
                         p=l-k+q+h .
$$
Only nonnegative counts are considered. At $q=0$ keep the
whole front unexpanded with its ordered sign. At every assignment
retain a complete covariant tensor in the remaining colors before
taking any absolute values. This is possible by contraction of the
selected slots against the external triplets, or equivalently by
coefficient extraction with independent replacements in the
original singlet. For a polynomial presented in components one
can first Haar project its local coefficient tensors. The projection
uses only the bounded number of incident slots, preserves the
polynomial, and all terms are then handled with their projections.
Thus the $q+h$ assigned equation slots and $p$ remaining ordinary
labels give exactly the occurrences in spacetime forest §1.

Summed locations in $O$ cost only bounded $a^4$ sums. Keep them
and the ordinary pair positions fixed in the estimates. The joint
test can first be expanded in its original independent arguments
as in [tree Ward §1](wilson_tree_ward_dec21.md),
**14dc91671039550ee192cdc147098a3e33500d90**. In a larger fixed
box use a Fourier series of the zero extension and a smooth cutoff
per argument equal to one on the original support. The sum of absolute
coefficients weighted by one plus the length of the front frequency
is at most $C\mathcal T(\Phi)$, since the shell count is cubic and
decay per argument is of eighth order. Thus one may use bounded
separate profiles with the front profile also bounded in first
physical derivatives, **before** any contacts. In particular the
bounds will apply to the true neighboring test values in (2).

## 3. All assignments without a free front sum

In the long part of spacetime forest §3 every position count and
power here is polynomial in $N$, so that part is smaller than
any fixed power of $a$. In the short part use (4)–(5) there.
All explicit factors in what follows include the original site
weights. Unstated powers of $\beta$ are fixed and may increase.

With no front $q=0$ and $p+h$ is even by Grassmann parity.
The power of $a$ after all moving choices is at least
$$
             3h/2+5p/2-4\lfloor p/2\rfloor
                =3h/2+p/2+2(p\bmod2).
$$
Unless $p=h=0$ it is at least one. At $p=h=0$ there are no
occurrences, so the short graph is empty. Nonzero Fourier labels
are in the long part, proving the first line of (1).

With an odd front $p+q+h$ is odd. For $q>0$ the difference
between a breaking and a current front includes one additional
power of $a$ for the current. The following powers are for
the breaking.
$$
\begin{array}{c|l|c}
 q & \text{power after the position count} & \text{coupling}\\ \hline
 1 & 1+3h/2+5p/2-4\lfloor(p+1)/2\rfloor & 1/g\ \text{or }g\\
 2 & -3/2+3h/2+p/2+2(p\bmod2) & g\\
 3 & 3h/2+p/2+2(p\bmod2) & g
\end{array}                                                         \tag{3}
$$
Indeed the initial power is $-1/2+3(q+h)/2+5p/2$. Both $q=2,3$
require the point-split cubic with its $+g^2/4$ before $1/g$.
For $q=1$, $p+h$ is even. For odd $p$ one has $h\ge1$, so the
power is at least one in both parities. The current has only
this line, with its extra power and $1/g$.
For $q=2$ the power is at least one except at $(h,p)=(1,0)$.
For $q=3$ the only exception is $(0,0)$. At both exceptions
the power is zero and the short-part bound is **$C g$**.
In fact only the anchor is summed, with $C a^{-4}$ choices.
The other positions are fixed up to bounded offsets. By spacetime
forest §4 the number and cost of the short label lists per tuple
are bounded with no growing factor in $\beta$. The remaining site
coefficients are bounded after the displayed cubic coupling is
extracted. No differentiated transport or angular derivative
estimate enters either exception.

The remaining $q=0$ current and breaking terms are proved in
[the free front sum](wilson_spacetime_ward_dec22.md). The rates
in (1) are uniform through the stated mass cap. They apply to
the entire signed density and therefore against arbitrary Borel
tests of the observed terminal links bounded by one.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

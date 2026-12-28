# Rapid decay of the separated high part at fixed physical height

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **7bbd864741e7dbca745d340db1627e0cbf5883cf**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Births (1)–(5)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Joint (2)–(6) and §3](overlap_window_joint_dec27.md)
  **31845068d9861de3d26d7bdcb9c5463bc9dacf38**.
* [Regulator §1](overlap_spin_regulator_dec25.md)
  **e659b37f56ac5a4ba1bd13e4b9806ae4b4310ef4**.
* [Mixed (1)–(7)](overlap_window_mixed_dec27.md)
  **d81a56bc8b44ddb2208da0238cea0840ec133e47**.
* [Bands (1)–(3)](overlap_window_bands_dec25.md)
  **24801a6b77d501192ade4c287d3d185c4651a5b4**.
* [Endpoint (1)–(5)](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Distance §§1–2](overlap_charged_distance_dec25.md)
  **b4da1230367f99c0a3d6bf0b03e654a3dda54da1**.
* [Measures (1)–(2)](overlap_charged_measures_dec25.md)
  **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.
* [Scalar §4](overlap_division_scalar_dec24.md)
  **ada8435b94c8e452577f8dfbb943ba1707e3d01c**.
* [Filter §§1–3](overlap_charged_filter_dec25.md)
  **c1fffdd3ea5de8bdefdbe0e2eb94baa286c2025a**.
* [Earlier high estimate §3](overlap_spectrum_separation_dec25.md)
  **849ce30c238aad5a1162029a4a796568458a1630**.
* [Signed lifts §§1–4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Running (1) and §§2–4](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.

## 1. Two inverse bounds and one commutator

Use Births §1 with $a=a_N$, $q=q_N$ and $t=N$ for the
microscopic charged column. On invertible draws set
$K=D^{-1}-1$. Write $\|T\|_{2,0}=(\mathbb E_0\|T\|_{\rm HS}^2)^{1/2}$,
using the single original probability $p_0\,d\mu/\mathcal Z$.
Use operator norms without a subscript. Take a real scalar
Lipschitz function $\phi$ on the physical torus and let
$\partial T=[\phi,T]$, sampling at $ao$ and using all spin
and color components at a site.

We need the following three inequalities, the last for the
fixed-resolution output $B_s$,
$$
    q\|D^{-1}\|_{2,0}\le C_d/a,\qquad
    q\|\partial K\|_{2,0}\le C_d\,{\rm Lip}(\phi),\qquad
    \sqrt q\,\|B_sD^{-1}\|_{2,0}\le C_{s,d}.                       \tag{1}
$$
Here and below constants can depend on the fixed scheme. In
particular $q$ is in the units of the charged mass tangent.

For the first bound, include the **unsubtracted diagonal** in
Measures (1). For constant profiles one has, for each pair of
signs and any $0<\eta<1$,
$$
  \mu_{N;\sigma,\sigma'}(\mathbb T_d^4\times\mathbb T_d^4)
    \le C_{d,\eta}\left(1+\sum_{j=0}^{N-1}
                      L^{2j}(1+j)^{-2+\eta}\right)
    \le C'_{d,\eta} a^{-2}.                                       \tag{2}
$$
Indeed use the two raw marks of Endpoint §1, with zero initial
quadratic change and no scalar subtraction. A single mark has
zero scalar by the quarter turn, including on the four-sign
history. In Endpoint (2) the scalar with both labels costs
$C_\eta L^{-2j}(1+j)^{-2+\eta}$ per root on constant profiles.
There are $(n_0d)^4 L^{4j}$ roots. A two-label scalar multiplies
only the unmarked vacuum. The remaining terminal coefficient has
the uniform bound of Distance §2 and Scalar §4, with either two
linear factors or one quadratic factor at level zero. There is
no Taylor cancellation used in (2). The inputs of Endpoint §1
hold with the signs here. Births (2) at microscopic start and
the condition number supply $a_j^4\|C^{[N]}_{j,0}\|$ of size
$O(L^{-j}/(1+j))$ on the fitted trajectory by Running. The
half-Hölder test restriction and the connected two-label
recursion have unchanged costs by Signed lifts. Each paired
reading loses both frame signs. All other signs on swept slots
are retained with modulus one. This gives the same forcing
$C_\eta L^{-2j}(1+j)^{-2+\eta}$ and linear factor $CL$ in
Endpoint (2), starting with the stated zero. The position
calculation of Endpoint §§2–3 uses periodic scalar tests
only. Thus its (5) also holds here.

Now sum Measures (2) on the two orientations and drop the
nonnegative singular readings. This bounds $q^2\|K\|_{2,0}^2$
by twice the corresponding sum in (2). Use
$D^{-1}(D^{-1})^\dagger=1+KK^\dagger$ and
$q^2\,12(d/a)^4\le C_d a^{-2}$ by Births (2).
The second bound of (1) follows from Endpoint (5) by the entry
formula for the commutator. The last bound follows from Mixed (2)
and the same inverse identity, since $B_s$ has a fixed number
of rows and uniformly bounded operator norm.

A separate pointwise input, for every integer $j\ge1$, is
$$
                 \|\partial^j D\|\le C_j(a\,{\rm Lip}(\phi))^j .    \tag{3}
$$
The finite range truncations in Regulator §1 give a uniform
exponential bound on each block in periodic lattice distance by
choosing range just below that distance. At bounded distance
use $\|D\|\le1$. The entry of the iterated commutator has the
factor $(\phi(ao)-\phi(ao'))^j$. Sum in block rows and columns
using that each sphere of lattice radius $r$ has at most
$C(1+r)^3$ sites, and use the Schur bound. In particular this
uses no regularity of a gauge potential.

## 2. Two rational functions of the same operator

For $0<\lambda\le1$ and $\sigma=\pm1$ put
$$
 \begin{aligned}
    T_\sigma&=(\sigma\lambda+(1-\sigma\lambda)D)^{-1},
       &S_\sigma&=D T_\sigma=(1+\sigma\lambda K)^{-1},\\
    G_\sigma&=(1-D)T_\sigma=K S_\sigma,
       &S&=(S_++S_-)/2=(1+\lambda^2 K^\dagger K)^{-1},\\
    G&=(G_++G_-)/2=KS .
 \end{aligned}                                                       \tag{4}
$$
The equality for $S$ uses $K^\dagger=-K$.
The squared modulus of the denominator of $T_\sigma$ at height
$c$ is $\lambda^2+(1-\lambda^2)c^2$ for **both** signs.
Thus $\|T_\sigma\|,\|G_\sigma\|\le1/\lambda$, $\|S_\sigma\|\le1$.
These are matrix identities on the invertible stratum.
The measure and the normalization still have zero mass.

Take $\operatorname{Lip}(\phi)\le1$ for the estimates, reinstating its
powers by homogeneity. With $h_\lambda=a/\lambda$ we claim
for $j\ge1$
$$
 \begin{aligned}
 \|\partial^j G_\sigma\|&\le C_j\lambda^{-1}h_\lambda^j,
 &\|\partial^j S_\sigma\|&\le C_j h_\lambda^j,\\
 q\|\partial^j G_\sigma\|_{2,0}&\le C_{j,d} h_\lambda^{j-1},
 &q\|\partial^j S_\sigma\|_{2,0}&\le C_{j,d}\lambda h_\lambda^{j-1},\\
 \sqrt q\,\|B_s\partial^j G_\sigma\|_{2,0}
                         &\le C_{j,s,d} h_\lambda^j .                \tag{5}
 \end{aligned}
$$
The last estimate also holds for $j=0$.

Indeed $\partial G_\sigma=-T_\sigma(\partial D)T_\sigma$
by the product rule, including at $\sigma\lambda=1$.
Every higher derivative is a finite linear combination with
bounded coefficients depending on $j$ of chains
$$
  T_\sigma(\partial^{i_1}D)T_\sigma
       \cdots(\partial^{i_m}D)T_\sigma,\qquad
       i_l\ge1,\quad i_1+\cdots+i_m=j .                            \tag{6}
$$
This follows by differentiating one inverse or one marked
$D$ at a time, with $|1-\sigma\lambda|\le2$. Equation (3)
bounds the chain in operator norm by $C_j a^j/\lambda^{m+1}$.
Also $S_\sigma=1-\sigma\lambda G_\sigma$.

For the second line of (5) there are two cases.

* If any $i_l=1$, use
  $T_\sigma(\partial D)T_\sigma=-S_\sigma(\partial K)S_\sigma$
  at that occurrence. Its $q$-weighted norm in (1) is bounded.
  The remaining factors cost $C_j a^{j-1}/\lambda^{m-1}$.
* If all $i_l\ge2$, use the leftmost inverse in the mean squared
  norm with $q\|T_\sigma\|_{2,0}\le q\|D^{-1}\|_{2,0}\le C_d/a$.
  All others cost $C_j a^j/\lambda^m$. Here $m\le j-1$.

Both give the asserted bound since $\lambda\le1$.
With $B_s$ on the left, use $B_s T_\sigma=B_sD^{-1}S_\sigma$
in the last bound of (1) and pay $C_j a^j/\lambda^m$ for the
rest, regardless of the orders. For order zero use
$B_sG_\sigma=B_sD^{-1}(1-D)S_\sigma$. This proves (5).
The power in the second line is obtained by using one weighted
Hilbert–Schmidt bound **inside** a chain. Bounding every factor in
operator norm and paying for the full dimension would lose cutoff
powers.

## 3. The actual physical filter

Let $w$ be smooth, zero on $[0,1]$ and one on $[2,\infty)$.
Take a physical height $M\ge1$ and $\lambda=aM$. If $\lambda>1$
the high part vanishes. Otherwise define
$$
      K_M=K\,w(|D|/\lambda)=G\,g_\lambda(S),\qquad
      g_\lambda(v)=\frac1v\,w\left(
        \sqrt{\frac{v}{1-v+\lambda^2 v}}\right),\quad 0<v\le1 .     \tag{7}
$$
Use zero at $v=0$. Indeed the spectral value of $S$ is
$v=c^2/(c^2+\lambda^2(1-c^2))$, giving the argument $c/\lambda$
exactly. The functions $g_\lambda$ have uniformly bounded
derivatives of every fixed order on $[0,1]$. They vanish for
$v\le1/2$. On the transition set $v\ge1/2$ and the denominator
inside the square root is at least $v/4$. Beyond the transition
use $1/v$.

For each fixed $j$ extend $g_\lambda$ to a compact interval
of the line with uniformly bounded $C^{j+2}$ norm, then zero
outside. For example join its endpoint Taylor polynomials
through degree $j+2$ with a fixed smooth cutoff equal to one
near the join. Integration by parts gives a uniform integral
of $(1+|u|^j)|\widehat g_\lambda(u)|$. Apply Fourier inversion
to $S$. In the $k$th commutator of $\exp(iu S)$ the iterated
Duhamel formula gives products of unitary factors with
$m\le k$ factors $\partial^{i_l}S$ of total order $k$,
integrated over simplexes with coefficients bounded by
$C_k |u|^m$. This follows by applying the product rule and the
first derivative integral to each intervening exponential.
For $1\le k\le j$ use (5) on all factors, and for the second
bound use its second line on any one factor. This yields
$$
  \|\partial^k g_\lambda(S)\|\le C_k h_\lambda^k,\qquad
  q\|\partial^k g_\lambda(S)\|_{2,0}
                    \le C_{k,d}\lambda h_\lambda^{k-1}.
$$
The order-zero operator norm is bounded. Applying the product
rule in (7), if at least one derivative hits $G$ use (5)
on that factor, otherwise use $\|G\|\le1/\lambda$ on the
left of the last Hilbert–Schmidt estimate. With $B_s$ use
the last line of (5) even if no derivative hits $G$. Thus
$$
 \boxed{\begin{aligned}
 q\|\partial^j K_M\|_{2,0}
      &\le C_{j,d,w}\,{\rm Lip}(\phi)^j M^{1-j},\\
 \sqrt q\,\|B_s\partial^j K_M\|_{2,0}
      &\le C_{j,s,d,w}\,{\rm Lip}(\phi)^j M^{-j}
                                      \qquad(j\ge1).
 \end{aligned}}                                                       \tag{8}
$$
Only $K_M$ is differentiated in the second row. No sign or
positivity assumption on $w$ between its two constant parts
is needed.

## 4. Consequences for the separated coefficients

For two sets $P,Q$ of fine positions at distance at least
$\Delta>0$ take $\phi$ zero on $P$ and one on $Q$, for example
the distance from $P$ divided by $\Delta$ clipped at one.
The restricted commutator equals the restricted kernel times
$(-1)^j$. For $t,u\ge\epsilon N$ restrict the moving rows of
$H_t,H_u$ to positions in two fixed regions at distance at
least $2\Delta$. By Births (2), for $N$ large their fine supports
are separated by $\Delta$. The case of $B_s$ uses rows whose
whole fine support is in $P$ and a moving mark supported in $Q$.
With these row restrictions understood, for every $p\ge1$
$$
 \boxed{\begin{aligned}
  q\|H_t K_M C^{-1} H_u^T\|_{2,0}&\le C_{p,\epsilon,d,w,\Delta} M^{-p},\\
  \sqrt q\,\|B_s K_M C^{-1} H_u^T\|_{2,0}
                      &\le C_{p,\epsilon,s,d,w,\Delta} M^{-p}.
 \end{aligned}}                                                       \tag{9}
$$
Use $j\ge p+1$ in the first line and $j\ge p$ in the second.
The charge matrix is site local and unitary. If the fine support
is only known to lie in specified envelopes for every draw, choose
the separating function on those envelopes. The same bounds hold
for arbitrary fixed coordinate projections.

For the two ordered crossing contractions of the charged probes,
use (9) on a high line. For an unfiltered second line the first
line of (9) with $K$ replacing $K_M$ and no $M^{-p}$ follows
from (1) with the same separating function, and the second from
Mixed (2). A second smooth low or complementary line at any
height with uniformly bounded $|w_2(v)|+|vw_2'(v)|$ costs a
constant by Bands (3) before compression in the first case
and Joint (3) before compression in the second. Cauchy–Schwarz
in the ordered entries and the original probability thus makes the
integrated absolute contribution of any term carrying the high
line $O_p(M^{-p})$. Bounded joint position profiles and bounded
history observations cost their supremum. A singular contribution
requires filling all four kernel slots and is assigned entirely
to the low-low term. In particular the zero-stratum contribution
to the error is zero with the undivided prescription.

This gives decay uniformly for the **physical** high endpoint
$M$ at separated support, and also along $M=M_N\to\infty$.
The earlier high estimate treats more insertions and uses a
growing upper endpoint. Here the physical high endpoint can be
sent to infinity after the cutoff limit, with zero surviving
smooth high term in these two tests.

For the second test, an additional conclusion holds **after**
the selection and cutoff limit of Joint §3, with joint weight
one. The sharp high contribution tends to zero as $M\to\infty$.
Indeed changing $w(c/(aM))$ to either sharp high convention
costs at most a constant times the limiting square root of the
mass of $M/2<c/a\le 2M$ in Joint (2)–(3), even if the other line
carries any bounded scalar filter admitted there. This tends to
zero by bounded monotonicity. The smooth error has just been
bounded in (9), which also permits the bounded second filter in
this mixed case. This argument allows a positive limiting mass
of the unrestricted vectors at escaping heights. It gives no
uniform estimate for a jump on a moving fine spectrum. For two
charged marks both of whose levels increase we have proved the
smooth assertion only. In particular no bare two-retained-row
limit at a fixed spectral cut follows from (8).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

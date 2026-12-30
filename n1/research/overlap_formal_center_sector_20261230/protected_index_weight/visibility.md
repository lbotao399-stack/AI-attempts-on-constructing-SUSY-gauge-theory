# Same-chirality visibility on the protected stratum

Use A, F, L and the conventions of Q/signed.md §1 (Q is
first_quartet_integral). Use W = positive_words/susceptibility.md
at 8c24cb1ead6a933d3448a19077527f4b9e2f6d6b, §§1–2.
Work at fixed sufficiently large physical side $d=aN$, equal even
sides, all four AP spin seams, zero mass, a single adjoint Majorana
half-overlap and the original corrected fundamental SU(2) law of
F/sources.md. Fix the closed background class and take $z_h>0$.
Set $r=h+2$ and for $\chi=\pm1$ write
$$
 {\cal P}_\chi=\{s=r,\ \nu=2r\chi\},\qquad
 R_\chi(X)=z_h^{-1}\int_{{\cal P}_\chi} H_r X\,d\mu_B .
$$
Here $2s=\dim_{\mathbb C}\ker D$, $\nu=\operatorname{Tr}\Gamma(1-D)$
and $H_r=\prod_{j>r}\sigma_j$ once per skew pair as in Q/block.md (B12).
This is a positive finite functional at each cutoff. No fieldwise
vacuum divides any insertion.

## Measuring the integral by physical rows

Use $r$ ordinary Weyl rows of chirality $\chi$ and their partners,
in the order $(f_i,\bar f_i J_{\rm spin})$ per pair. The polar type
uses one real column of $P=P_{\rm pol}$ per pair, with a unit $C^1$
spin profile and the factor $a^2$ of F (14). Let $T$ stack these
rows before the additional $\sqrt a$ per slot. On $\mathcal P_\chi$
write $E$ for any paired orthonormal kernel basis. The normalized,
signed, **centered** full coefficient, multiplied by $\chi^r$, is
$$
                   a^r R_\chi(\det_{\mathbb C}(TE)).                 \tag{V1}
$$
Indeed only kernel saturation survives since all centered nonzero
contractions require opposite chiralities and any omitted zero mode
kills the word (Q/signed.md). Thus also the low centered coefficient
and the ordinary all-zero list give (V1). The determinant is
nonnegative by paired quaternionic symmetry. Field order adds
$(-1)^r$. On this stratum the ordinary uncentered term is also (V1).
On the other strata the ordinary sum may have additional terms
of the same sign by L/detection.md 135–162. Nothing requires spectral tags in a
centered reading.

Let $b_\chi$ be the supremum of (V1) over the specified polar
tests, chosen independently of the links. First fix one physical
chart as in F and a compact support with an interior. For a set $S$
of lattice sites with physical balls of radius $a/3$ in that support,
put
$$
 \delta_S=\sqrt{\det_{\mathbb C}(E^\dagger 1_S E)} .
$$
Then for a numerical constant $c>0$ and small enough $a$,
$$
 b_\chi\ \ge\ \frac{r! c^{2r}}{6^r} a^{7r} R_\chi(\delta_S).
                                                                    \tag{V2}
$$
Choose a fixed real smooth bump $\varphi$ supported in the radius
$1/3$ ball with value one at zero. For row $i$ use the profile
$c a\sum_{x\in S}\xi_{ix}\varphi((X-ax)/a)e_1$ in the first Weyl
coordinate, with independent uniform signs. Disjoint supports
give unit $C^1$ bounds for small fixed $c$. Use the same signs
on the partners. In the row determinant the sign expectation forces
both rows of each pair to come from the same site. Sum over all
six plane choices independently per pair. Almost everywhere
$PP^T=1$ by W §1, also for $R_\chi$ by absolute continuity
with respect to Haar. Hence only matching colors remain, with
weight one. Repeated site-color pairs give zero and exchanging
whole pairs preserves sign. With $I$ a subset of $r$ complete
site-color pairs and $E_I$ its row restriction, this yields
$$
 \sum_{p_1,\ldots,p_r}\mathbb E_\xi\det_{\mathbb C}(TE)
   = r!(ca^3)^{2r}\sum_{I\subset S}p_I
   = r!(ca^3)^{2r}\delta_S,\qquad p_I=\det_{\mathbb C}E_I .
$$
The paired Gram identity in the last equality follows by expanding
the Pfaffian of $E^T 1_S J E$, with $J$ the standard two-form in
each pair. Its square is the complex Gram determinant by quaternionic
symmetry, and all summands are nonnegative. In particular $\sum_I p_I=1$.
Integrate and take the largest test to get (V2).

## Global geometry and fixed profiles

For a finite cover of the physical torus by $m$ translated
F chart interiors, permit each pair its own chart. Choose the
interiors of fixed compact supports to cover, assign each lattice
site to one such support with a common positive margin, and in the
proof sum also over the selected chart per pair. This gives (V2)
with denominator $(6m)^r$ and $\delta_S=1$. Here $m$ is fixed
at fixed $d$. The cuts in each chart are local descriptions of the
**same** links and spin structure. Use corrected clovers everywhere,
and express the profiles in a common AP frame using the spin site
signs of F/sources.md 74–85. No fundamental spectators occur.
The local signs square to one in the matched pair sums. Site-color
rotations cancel in $TE$ and in the Gram determinant.

There is also a one-chart global bound if enlarged charts are
permitted. Take one compact support in a lift of side less than $d$
containing a cube of side $\theta d$, $1-1/r<\theta<1$, with positive
margin. Each $I$ uses at most $r$ positions in each coordinate.
A uniform lattice translate of this cube contains them all with
probability at least $[1-r(1-\theta+1/N)]_+^4$, by the union bound
on each independent coordinate. Average $\delta_S$ and use translation
invariance of $R_\chi(\delta_S)$ from the same cut moves, which work
for translations by single sites. Thus (V2) again sees $R_\chi(1)$
up to constants. Both global readings enlarge the single small tile
geometry. For that tile alone (V2) keeps the local Gram factor.

For any $\varepsilon>0$ these lower bounds still hold up to a factor
$C_{d,\varepsilon}(1+\log N)^{-2r-\varepsilon}$ for the **maximum
among a fixed finite dictionary**, along a prescribed refinement
sequence indexed by $a^{-1}=32\cdot3^j$ with $N=d\,32\cdot3^j$. To see this, at each $j$
take one winning test of (V2). Group the winners by their finitely
many chart and plane patterns. Within each group superpose the
winning profiles in each of the $r$ slots with common coefficients
$$
 w_j t_j,\qquad w_j=c_\varepsilon(1+j)^{-1-\varepsilon/(4r)},
 \qquad t_j\ \text{independent uniform on }[-1,1].
$$
Choose $\sum w_j\le1$. This converges in $C^1$ with the required
compact supports. Include partners. Conditional on all other
variables the signed response (V1) at cutoff $j$ is a polynomial
of degree at most $2r$ in $t_j$ with leading coefficient $A_j$
equal to $w_j^{2r}$ times that winner's response. If $A_j>0$, the
probability of response below $u A_j$ is at most $2r u^{1/(2r)}$
since then some complex root lies within $u^{1/(2r)}$ of $t_j$.
If $A_j=0$ the desired lower bound already holds. Use
$u=(1+j)^{-\varepsilon/2}$ and more than $4r/\varepsilon$
independent copies. The probabilities of simultaneous failure are
summable, so a deterministic finite dictionary works for all
sufficiently late cutoffs. Take a finite union for both signs
and the 64 classes if desired. With distinct tags for all slots,
including partners, any fixed positive radius budget $R$ can give
each of $M$ tags radius $R/M$. This costs just $(R/M)^{2r}$ in
a packed coefficient norm. This argument needs neither a random
choice of fields nor a dictionary of growing size.

## Two upper bounds sensitive to the kernel

For any $2r$ polar rows supported in $S$, paired or otherwise,
on the protected stratum put
$$
 {\cal N}_S=\left(\sum_{I\subset S}\sqrt{p_I}\right)^2 .
$$
Then
$$
          a^r|\det_{\mathbb C}(TE)|\le C_r a^{5r}{\cal N}_S .
                                                                    \tag{V3}
$$
Indeed use complex Cauchy–Binet. The row minor of $T$ costs at most
$C_r a^{4r}$. For complex row subsets $J$ of size $2r$, comparison
of the ordinary Gram determinant with the squared paired expansion
gives the polynomial identity
$$
 \sum_{J\subset S}|\det E_J|^2\prod_{j\in J}u_{\mathrm{pair}(j)}
      =\left(\sum_{I\subset S} p_I\prod_{i\in I}u_i\right)^2
$$
by inserting arbitrary positive weights repeated in each pair.
Each monomial has at most $2^{2r}$ summands on the left. Cauchy
on each group and subadditivity of square roots on the right
give $\sum_{J\subset S}|\det E_J|\le 2^r{\cal N}_S$.
For a gauge invariant version first sum the $p_I$ at each site
multiset, then take roots. This costs a fixed factor at most $3^r$
by Cauchy, and the grouped sums are invariant by the same weighted
Gram formula with site variables. With all but mass $\eta$ on $M_0$
such multisets the grouped quantity is at most
$2 M_0+2\binom{3N^4}{r}\eta$. This can improve a row norm estimate
for tightly localized kernels.

For another test use the map $H$ from six Weyl copies given
pointwise by $P$ as in W §1. Express $A=H^\dagger E$ in the paired
AP Fourier basis, with first vector
$N^{-2} e^{ip\cdot ax} e_1$ per copy and momentum, partner of
opposite momentum and orthogonal spin. The momenta are in
$(2\pi/d)(\mathbb Z+1/2)^4$ in the first zone. For $r$ paired
indices $I$ put $q_I=\det_{\mathbb C}A_I$ and
$\omega_I=\prod_{i\in I}(1+|p_i|^2)^{-1}$.
Here $\sum_I q_I=1$ almost everywhere. In the finite-cover geometry
$$
 c_d a^r\max_I\omega_I R_\chi(q_I)\ \le\ b_\chi\ \le\
 C_d a^r\sum_I\omega_I R_\chi(q_I).                                  \tag{V4}
$$
For the upper bound write $TE=FA$ in this basis. With $\Omega$
diagonal of entries $(1+|p|^2)^{-1}$ repeated on partners,
$\|F\Omega^{-1/2}\|\le C_d$ by Parseval and the AP first difference
bound $2|\sin(ap_i/2)|/a\ge 2|p_i|/\pi$ for sampled unit $C^1$
profiles including $a^2$. Compare Gram determinants and expand
$\sqrt{\det(A^\dagger\Omega A)}=\sum_I q_I\omega_I$.
This works also for unpaired rows and smaller supports.

For the lower bound the weighted dual wave uses profile
$d^{-2}(1+|p|^2)^{-1/2} e^{-ip\cdot X}e_1^T$, uniformly bounded in
$C^1$. Split it by a fixed real smooth partition of unity on the
cover and rescale pieces by a common constant into physical tests.
Keep the AP signs on overlaps. If $U$ stacks the restricted weighted
wave rows and $V$ all the paired piece rows on the kernel, then
$U^\dagger U\le C_d V^\dagger V$ by row addition. Taking square
roots of determinants and expanding the paired Gram on the right
bounds $\omega_I q_I$ by a fixed constant times a fixed finite sum
of admissible paired responses before the $a^r$ factor. Integrate
and take the largest. No assumption diagonalizing a multi-row
response by independent translations is needed.

For clovers the same Fourier proof uses $Y$ in place of $P$, with
$\sum_I q_I\le C_r\beta^r$ instead. The spatial upper bound costs
an extra $C_r\beta^r$ by the uniform clover bound. One can minimize
the two pointwise upper estimates with L/projection (2) on its
good event before integration. For instance each tuple with at
least $k$ frequencies of magnitude $\ge\Lambda$ pays
$(1+\Lambda^2)^{-k}$ in (V4). Neither localization nor a bound on
the low frequency tuple weights is assumed or proved here.
The $a^{7r}$ lower scale does not imply the desired bound at
$(a\rho^2)^r$. No uniform estimate on $R_\chi(1)$, comparison
between inequivalent fluxes or volume limit follows.

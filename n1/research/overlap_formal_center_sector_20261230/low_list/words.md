# Low physical rows and positive unfiltered tests

Use the following files at main 2132234d97c878a75827fbc268fe8642d228f42d.
Here A = n1/research/overlap_adjoint_20261205 and
F = n1/research/overlap_d11_nonexact_center_flux_20261226.
Take the equal even sides, four AP signs, adjoint half-overlap
$D=(1+\Gamma\,\mathrm{sign} H)/2$, $C=J_{\rm spin}^{-1}\Gamma$,
one Majorana Pfaffian and the unnormalized gauge measure $\mu_B$
of A/overlap_spin_regulator_dec25.md 19–60, 93–112,
F/anchors.md 3–52. Write $z_h=\int [m^h]\mathrm{Pf}(C[D+m(1-D)])d\mu_B$
with $h$ the mod-two Pfaffian of the six periods. Require $z_h>0$
where used (eventual positivity in F/anchors.md 109–227). For $h=1$
the massless vacuum vanishes. No fieldwise normalization will be used.

Take the corrected clovers and polar columns of F/sources.md 44–53,
91–105, with the polar column zero at rank loss. The row before source
dilation is $f_i=v_i^T$, from a unit $C^1$ spinor profile and a column
among twelve, including $a^2$ in $v_i$. Each ordinary row has a further
$\sqrt a$ and the odd sources are on the left, in the convention of
F/sources.md 176–218, 307–333. Retain the mixed exponential there.
For ordinary marks, total variation sums absolute values *after*
grouping equal spectral lists. All bounds below tolerate a scalar
spectator of modulus at most one after taking absolute values.
Move link signs and the corrected insertion together. Spin seam moves
also transport the rows. All formulas use covariant contractions or
norms, with real orthogonal adjoint and spin-sign transports. There
is no comparison of different periods.

## 1. A finite reduction for every closed background

First remove the ordinary contact as in
A/overlap_occupied_words_dec24.md 92–148. This is a centered source
coefficient, with source-to-field sign $(-1)^r$ in degree $2r$.
Allow all zeros and any measurable set $W$ of strictly positive heights of $|D|$
(the low application uses $0<c\le w=a\beta^{-1/40}$). Ignore units
for the centered factor. Restore the contact exponential at the end
using precisely the allowed heights. This operation on marked lists
is exact by the individual block formulas, with concatenation of
lists under multiplication. An extra kernel contact wedges to zero
against the compulsory kernel top. Explicitly the contact factor is
$\exp[(a/2)\eta^T V_o(\sum_{c\in W}z_c P_c) C^{-1}V_o^T\eta]$
including unit height if allowed. Here $z_c$ is the formal variable
marking each pair at height $c$ and $P_c$ its full spectral projection.
This follows from $P_c^TC=CP_c$ and the block splitting of
A/overlap_clover_bands_dec23.md 33–87.

At a fixed field put $2s_\sigma=\dim_{\mathbb C}\ker D|_\sigma$ in
chirality $\sigma=\pm$, $s=s_++s_-$, and $p_*=\prod_i c_i^2$ over all
strictly mixed quartets, $0<c_i<1$, with multiplicity. This is the
leading coefficient in A/spectral_mass.md 19–119. Split a selected
list of $2r$ rows by chirality, expanding each row first if needed.
For the centered coefficient to survive the row counts must satisfy
$$
 n_\sigma=2s_\sigma+l,\qquad l\ge0,\qquad r=s+l.
$$
Indeed each mixed contraction uses one slot of each chirality. Kernel
lines must be filled and carry sign $\sigma$. In paired bases the
mixed block divided by its strictly positive empty coefficient has
cross matrix $\kappa_i J$ with $\kappa_i=\sqrt{1-c_i^2}/c_i$ and
$J_{12}=-J_{21}=1$. Its four-slot term is $-\kappa_i^2$. The use of
these ratios is confined to positive blocks.

For a fixed chirality form the paired stack $T_\sigma$ by including
$f_i$ and $f_i^\natural=\bar f_i J_{\rm spin}$ in that order for
each of the $n_\sigma$ rows. Let $E_0$ project onto its chiral kernel,
and $E_i$ onto the chiral line (two complex slots) of mixed quartet $i$.
For weights $b_i\ge0$ define
$$
 \begin{aligned}
 D_\sigma(b;y,t)&=\det_{\mathbb H}\left[I+
 T_\sigma\left(yE_0+t\sum_{c_i\in W} b_i E_i\right)T_\sigma^\dagger\right],\\
 C_{\sigma j}(b)&=[y^{s_\sigma}t^j]D_\sigma(b;y,t).
 \end{aligned}
$$
Here the Moore determinant is the polynomial square root of the
complex determinant with constant term one. Writing $Z_\sigma$ for
all kernel pairs, one has
$$
 C_{\sigma j}(b)=
 \sum_{\substack{|I|=s_\sigma+j,\ |J'|=j\\ c_i\in W\ (i\in J')}}
 \det_{\mathbb C}(T_{\sigma;I,Z_\sigma\cup J'})
                    \prod_{i\in J'} b_i .                                      \tag{R1}
$$
Submatrices take **pairs** on both sides. To see this, right multiply
the self-dual matrix by the direct sum of $J$ and take its Pfaffian.
Each paired column contributes the exterior product of its two
columns, by quaternionic reality. Expanding the identity pairs leaves
complete selected row pairs with positive shuffle sign. Expanding
the remaining exterior products yields exactly the determinants.
They are nonnegative by quaternionic singular value decomposition
(the unitary paired changes have determinant one by preservation of
the standard skew form). Squaring the Pfaffian proves the square
identity, also with rank loss. In particular
$C_{\sigma j}(\kappa)^2\le C_{\sigma j}(1)C_{\sigma j}(\kappa^2)$.

Write $L$ for the total variation of this selected centered coefficient,
including its ordinary dilations. Then
$$
 L\le a^r p_*\sqrt{X_+X_-},\qquad
 X_\sigma=[y^{2s_\sigma}t^l]D_\sigma(\kappa;y,t)^2
 =\sum_{j+j'=l}C_{\sigma j}(\kappa)C_{\sigma j'}(\kappa).              \tag{R2}
$$
In fact expand by the $l$ chosen individual complex positive slots on
the plus side. The opposite slots are uniquely matched by the $J$'s.
The absolute summand is $a^rp_*$ times the product of the two
absolute row minors on those slots and all their respective kernel
slots, weighted by the product of the chosen $\kappa_i$, once per
slot. This includes both slots on a line when both are chosen. The
triangle inequality before grouping and Cauchy–Schwarz give the two
weighted sums of squared minors. Complex Cauchy–Binet for the two
determinants in (R2) includes exactly these terms among nonnegative
ones, since selecting the original rows inside each paired stack is
allowed. Taking $y^{2s_\sigma}$ forces every kernel slot.

There is an **unfiltered positive word** for the entire inverse-weight
side of (R1). Use the centered source pair
$\sigma(fX)(f^\natural X)$ of A/overlap_division_square_dec24.md
19–61, with $X$ the centered column there. Let $M_\tau$ denote the
sum of these signed pairs over a complete site, spin, color quaternion
basis of chirality $\tau=-\sigma$. Define $U_{\sigma,k,q}$ as the sum
over $k$-subsets of the $n_\sigma$ labels of the undivided centered
word on their signed complete pairs and $M_\tau^q/q!$. These are source-order words, without the field-order phase. Use no
$\sqrt a$ factors here. $M_\tau$ is basis invariant by the skew form,
so it is a sum of local site bilinears in the original frame and its
power divided by $q!$ selects distinct lines in the spectral frame.
For $k=s_\sigma+j$, $q=s_\tau+j$,
$$
       0\le p_* C_{\sigma j}(\kappa^2)\le U_{\sigma,k,q}.              \tag{R3}
$$
Equality on the right holds for all positive mixed heights allowed.
Indeed every opposite kernel line must be taken and a matching unit
line cannot occur. The remaining $j$ complete opposite pairs require
exactly the corresponding $j$ mixed pairs among the physical rows.
Each such quartet contributes $-\kappa_i^2$ with the minus canceled
by $\sigma\tau=-1$. Each kernel sign cancels its line sign. Expanding
the selected rows now gives exactly (R1) over all heights. The word
vanishes unless $k-s_\sigma=q-s_\tau\ge0$, hence is nonnegative
on every stratum. No spectral indicator is required in its integral.

On any event in the specified stratum let deterministic constants $B_{\sigma j}$ majorize
$C_{\sigma j}(1)$ and set
$I_{\sigma,k,q}=z_h^{-1}\int U_{\sigma,k,q}d\mu_B$ on the **whole**
link space. With $k_j=s_\sigma+j$ and $q_j=s_{-\sigma}+j$, put
$$
 A_\sigma=\sum_{j+j'=l}
 \sqrt{B_{\sigma j}B_{\sigma j'}
       I_{\sigma,k_j,q_j}I_{\sigma,k_{j'},q_{j'}}}.
 \qquad
 \boxed{\frac{\int_{\rm event} L\,d\mu_B}{z_h}
       \le a^r\sqrt{A_+A_-}.}                                         \tag{R4}
$$
Apply Cauchy–Schwarz first to the two $p_* X_\sigma$ in (R2), then
use (R1), (R3) and Cauchy–Schwarz on the two positive words. This
replaces variation over all low lists by unmarked integrals of
particular local operators. No cancellation of spectral marks inside
an integral has been used. The validity of (R1)–(R4) requires no
limit or small coupling.

## 2. Application to the dictionary

For $W=(0,w]$ on $G$ apply (5) of [lists](lists.md) with $b=\rho$.
On all fields take instead $b=\sqrt\beta$ and allow all heights.
Indeed in the global version the proof of (5) uses the direct error
$C_d\sqrt\beta\|g\|_\infty$ on interpolation residuals, so there
is no oscillation term or rank condition. Use the mesh cube of each
site itself in this version. Chiral projections and partners remain
in the same profile class. A common further orthogonal projection
only shrinks exterior volumes.

For any allowed set of ordinary lists from (6) this gives the single
coefficient bound before the tag sum
$$
 a^r H_r(C_db)^{2r}/\sqrt{r!}.                                    \tag{R6}
$$
We also refer to the determinant estimate (5) as (R5) here.
The following estimate costs a different power.

* In (R4) one may use
  $$
          B_{\sigma j}=\binom{n_\sigma}{k_j}
                     (C_d b)^{2k_j}/\sqrt{k_j!}.                      \tag{R7}
  $$
  Indeed (R1) is bounded by dropping the compulsory-kernel
  restriction in the Moore Gram determinant of each $k_j$-subset
  of paired rows projected onto the allowed space, then applying
  (R5) to $2k_j$ rows. This is on just one side of a
  Cauchy–Schwarz inequality. The net power in (R4) is $b^r$ since
  $k_j+k_{j'}=n_\sigma$ when $j+j'=l$. The power $b^{2r}$ in
  (R6) should not be inserted into (R4).

## 3. A sufficient condition, still open for the external sectors

Here is a useful scale for the remaining positive moments. Suppose
for $p=2k$ and all the needed row choices, with a common polynomial
$Q=C(1+\beta)^C$ and constants independent of label counts, that
$$
 I_{\sigma,k,q}\le
 C_d\binom{n_\sigma}{k}(Qpa)^p (Qq/a^2)^q/q! .                        \tag{R8}
$$
Use $0^0=1$. Here (R8) is an **additional hypothesis** in each sector under consideration, for all label counts with $Q\ge1$. No such bound is imported from a fit or derived from pressure.

In (R4) use (R7) even with its factorial dropped, and $q^q/q!\le e^q$.
Every term in $A_\sigma$ has the same power
$a^{2(s_\sigma-s_{-\sigma})}$, since $k_j-q_j=s_\sigma-s_{-\sigma}$
and $k_j+k_{j'}=n_\sigma$, $q_j+q_{j'}=n_{-\sigma}$. These powers
cancel in the outer square root. Costs from the binomials, chirality
choices, $l+1$ terms and the at most $(r+1)^2$ strata with $s\le r$
are exponential in $r\ge1$ at worst. Consequently each selected
centered nonempty coefficient has integrated variation at most
$C_d(C_d a b Q^2 r)^r$. Summing with total radius $R$ gives a further
$R^{2r}/(2r)!$ and hence $O_{d,R}(a b Q^2)$ in norm as $a\to0$.
Use $b=\sqrt\beta$ globally. The ordinary contact exponential on
the allowed bands has nonconstant norm $O_R(a\beta)$ since summing
each projected entry in absolute value costs at most the product
of the full row norms by spectral orthogonality. For the mixed
exponential the $k$ by $k$ determinant costs $(C_d\beta)^k$ by
the Gram bound, and the two choices of labels cost at most
$R^{2k}/(k!)^2$. This gives $\exp(C_dR\sqrt\beta)$, which is
$a^{-o(1)}$ here. The centered vacuum has normalized integral at
most one. Thus, under (R8), the integrated variation divided by
$z_h$ of the allowed polynomial minus $p(0)e^{\xi^TM\eta}$ is
$O_{d,R,\varepsilon}(a^{1-\varepsilon})$ for every $0<\varepsilon<1$.
This is an undivided mass-zero assertion. It does not replace the
odd-sector differentiated balanced reading in F/sources.md 209–218.

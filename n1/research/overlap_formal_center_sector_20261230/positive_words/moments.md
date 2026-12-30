# Undivided positive words at arbitrary order

Take the notation in [README](README.md). The local integral here uses
**unfiltered** centered coefficients, with no spectral mask.

## 1. Which coefficient is estimated?

Let $P_\pm=(1\pm\Gamma)/2$, $\Pi=(1+\mathrm{sign}H)/2$, and
$\Omega_+,\Psi$ the paired wedges for $P_+,\Pi$ in occupied_words
(1)–(2), respectively. Read that paper with
A/overlap_occupied_words_erratum_dec28.md, so $X_i\Omega_+=0$.
In terms of creation and removal columns,
$$
 X=P_+J_{\rm spin}a^\dagger_{\rm op}+P_-a_{\rm op},\qquad
 \int e^{\lambda^TCD\lambda/2+\eta^T\lambda}\,d\lambda
  =e^{\eta^TC^{-1}\eta/2}\Phi(\Psi;\eta).
$$
The ordered coefficient in $\Phi$ is the plus pairing of
the corresponding product of $X$'s on $\Psi$. This separates the
ordinary contact with **positive** sign. Keep the field-order phase
$(-1)^r$ separate in degree $2r$.

For a physical row $f$ of chirality $\sigma$, before its ordinary
$\sqrt a$ dilation, put
$$
 L_\sigma(f)=\sigma(fX)(\bar f J_{\rm spin}X),\qquad
 M_\tau=\sum_{x,c} L_\tau(e_{x,c,\tau}),\qquad \tau=-\sigma .
$$
Here $e_{x,c,\tau}$ takes the first spin in the standard Weyl pair.
There are $3V$ site lines of either chirality. For a list of
$n_\sigma$ rows define
$$
 U_{\sigma,k,q}=\sum_{|S|=k}
 \left\langle\Omega_+,\prod_{j\in S}L_\sigma(f_j)\,
                      \frac{M_\tau^q}{q!}\Psi\right\rangle,\qquad
 I_{\sigma,k,q}=\frac1{z_h}\int U_{\sigma,k,q}\,d\mu_B .             \tag{W1}
$$
This uses source order with the displayed pair signs. It agrees
with L/words (R3) because $M_\tau$ is unchanged by a paired basis
change. Put $2s_\pm$ for the respective chiral kernel dimensions,
$s=s_++s_-$, $p_*=\prod_i t_i^2$ over the mixed quartets of heights
$0<t_i<1$, and $\kappa_i^2=(1-t_i^2)/t_i^2$. Use $Z_\sigma$ for
all $\sigma$ kernel lines and $T$ for the stack of the row pairs.
Each subset contributes zero unless $j=k-s_\sigma=q-s_\tau\ge0$.
Otherwise its exact value is
$$
 p_*\sum_{|A'|=j}
    \det_{\mathbb C}T_{S,Z_\sigma\cup A'}\prod_{i\in A'}\kappa_i^2. \tag{W2}
$$
Both indices select **whole pairs**. The independent opposite lines
in the power divided by $q!$ must include every opposite kernel
line. Each other line forces the matching mixed line. No unit line
can be selected. The mixed four-slot sign $-\kappa_i^2$ is canceled
by $\sigma\tau=-1$. Kernel signs cancel the indicated line signs.
The paired minor is nonnegative by quaternionic singular value
decomposition, including rank loss. This proves positivity for every
subset and the index filter
$\dim\ker D|_+-\dim\ker D|_-=2\sigma(k-q)$. In particular
$k+q\equiv h\bmod 2$ is necessary. On $s>h$ the vacuum tilt
$c_h\,d\mu_B/z_h$ has zero density while (W2) may be nonzero.

## 2. Marked inputs of H2

Assume H0–H1 of [transfer](transfer.md), $h=0$, and the following
local estimates of **H2** in the transported charts, on the unmarked
domain of (T1). Keep the exact ket-valued expansion with the same
unmarked parameters and fixed predicates. Use the anchored sums
of division_connected (1), including absolute extracted scalar
contributions and the prescribed support reserve.

1. Use A/overlap_spectrum_local_dec25.md (1) at microscopic birth.
   A per-anchor sum $D_{\rm in}$ of stencil coefficients with their
   radii, excluding the polynomially bounded local functions and
   slots, gives at order $m\ge1$ the bound
   $(P D_{\rm in})^m$, $P=C(1+x_J)^C$. This includes equivariant
   Borel functions of a fixed finite stencil, without differentiating
   the polar map at rank loss. After lifting the whole clover test
   its corrected value is the required local one. Its two column
   types have bounds $C\sqrt\beta$ and one. Their partners have the
   same bounds and equivariance.
2. Use division_linear (1) first line and division_connected (2)–(3).
   Per prescribed occurrence the linear costs are $C L^{-7/2}$
   for odd directions and $C L^{-3}$ for even ones including new
   scalar extractions. Count up to $L^4$ child anchors. With unchanged
   radii the nonlinear cost from an incoming sum $D'$ is at most
   $p_s (D')^2$ for $p_sD'\le1/2$, $p_s\le C_{L,h_*}(1+x_J)^C$.
   These estimates are for **absolute coefficient sums** over arbitrary
   marks. Only the additional marked scalar values are extracted.
   The leading linear constant is fixed before $L$ and the delay.
3. Keep external order, parity and charge mod four in the expansion.
   A plus slot adds one and a minus slot removes one. Unmarked
   differences of occupied ranks are zero mod four as in transfer §1.
   A newly extracted scalar is neutral. Use the absolute terminal
   packing estimate of division_scalar §4.

The short cancellations behind item 2 require local color covariance,
including on a lift meeting a cut. In the principal short sum move
masks to a common good ball and charge the difference to the failed
test, as in division_linear 117–155. The remaining scalar after
constant removal has no color-invariant linear term. Two retained
ends give $L^{-3}$, a single adjoint end has no invariant flat
coefficient and its curl response costs $L^{-2}$ in addition to
$L^{-3/2}$. More ends and long inputs use the absolute estimates
there. The arbitrary local rotation in transfer §3 is needed even
when the torus has no continuous group of constant rotations
commuting with the transitions. The higher-order connected estimate
counts the full marked occurrence supports with their tests. A
fixed-label comparison carrying an uncontrolled power of $L^J$
does not imply this. The following induction adapts
A/overlap_spectrum_exterior_dec25.md §2 without importing its
normalized untwisted conclusion for a twisted sector.

## 3. Coefficient estimate without a vacuum divisor

Fix just one subset $S$ in (W1). Give each of its $2k$ distinct odd
label slots radius $\alpha$, and the sum of site bilinears of
opposite chirality the coefficient $\gamma^2$, where
$$
 \alpha=\frac1{a Q(1+k)},\qquad \gamma=\frac aQ,\qquad
 \rho_r=a^{-1}L^{-3r/5},\quad 1\le r\le J .
$$
Here $Q=C(1+\beta)^C\ge1$ is chosen after smaller polynomial budgets.
Use independent odd variables and restore the permutation moving
them all to the left when extracting the selected coefficient.
Explicitly $2k$ odd labels in the marked product give a factor
$(-1)^{k(2k-1)}=(-1)^k$ by division_connected 30–42. Multiply
the raw coefficient by $(-1)^k\sigma^k$ for (W1). The even copies
already contain the $\tau$ sign.
For the commuting exponential take $m$ independent commuting
square-zero copies per site, each with weight $\gamma^2/m$ on the
local signed color sum. For fixed lattice their product tends
coefficientwise to $\exp(\gamma^2 M_\tau)$. Indeed selecting $l$
copies at a site costs $\binom ml m^{-l}\to1/l!$ and no power
above three survives. Use the absolute coefficient sum before
identifying variables. This bound is independent of $m$ and the
limit retains **exactly** $M_\tau^q/q!$ in order $q$.

Give an odd occurrence degree one and an even occurrence degree two.
For each nonempty increment or newly extracted scalar of total
degree $b$ after $r$ steps inflate its cost by $\rho_r^b$. These
factors respect multiplication, $\rho_J=n_0 L^{2J/5}\ge1$.
At birth the inflated coefficient sum per fine anchor is bounded by
$$
 C(2k a^2\alpha\rho_1+\gamma^2\rho_1^2)\le C'/Q .
$$
All site copies were added, while odd choices have only $2k$
possibilities there. The fixed stencil multiplicity is absorbed.
Choose $E=1/Q_0$ with $Q_0$ a polynomial large enough for
$p_s E\le1/2$ at every step. Choose $Q$ so the geometric series of
item 1 with this input sums to $\le E$. The comparability of
$x_J$ and $1+\beta$ at the real target is used here.

At each subsequent step the ratio of weights per degree is
$L^{-3/5}$. Thus the inflated linear multipliers are at most
$C L^{1/2-3/5}$ for odd and $C L^{1-6/5}$ for even, since their
minimum positive degrees are one and two respectively. Take $L$
large enough that their sum is $\le1/2$ to allow separate suprema. The nonlinear majorant applies
at the old inflated radii and only decreases on passing to the new
ones. Hence each of the active and new scalar costs stays $\le E$
by induction, since $D'/2+p_s(D')^2\le D'$ on this range.
Previously extracted scalars are kept outside this step.

A nonempty scalar contains $o$ odd occurrences of the **one** chosen
chirality and $f'$ opposite even occurrences. Neutrality gives
$o-2f'=0\bmod4$, whence $b=o+2f'\ge4$. Including odd directions of
both chiralities would allow a degree-two scalar. At the original
radii the sum over all newly extracted scalars at all roots is at most
$$
 E N^4\sum_{r=1}^J L^{-4r}\rho_r^{-4}
 = E d^4\sum_{r=1}^J L^{-8r/5}
 \le\frac{E d^4}{L^{8/5}-1}.                                      \tag{W3}
$$
At level zero the excess cost is bounded by $C E V_0$ by H2.
The sum over supports is bounded by the sum over hits, regular
products exponentiate by submultiplicativity of the coefficient
norm, and dropping incompatibilities in the gas bounds its sum
by the exponential of the exceptional hit sum. Marked scalars
contribute the exponential of (W3). Include the unmarked exponent
of (N1). Pairing and integrating the final density costs at most
the resulting bound.

For real $t$ this proves for **all** $k,q$ with a single $Q$,
uniform in label counts and profiles,
$$
 0\le e^{-u_0^A}\int U_{\sigma,k,q}\,d\mu_B
 \le e^{C V_0}\binom{n_\sigma}{k}
    (a Q(1+k))^{2k}(Q/a)^{2q}.                                      \tag{W4}
$$
Indeed each subset integral times $\alpha^{2k}\gamma^{2q}$ is
bounded by coefficient extraction. Its absolute value equals the
integral of the absolute word by (W2). This estimate includes all
35 rank-two classes under H0–H2, also when a flat reference has
zero modes.

## 4. R8 and the original physical sources

Divide (W4) by the **compensated** $D^B_{i,J}(t)$ from
[normalization](normalization.md), only when it is positive. On
$\mathcal G$ along the common selected subsequence this proves
$$
 I_{\sigma,k,q}\le C_{d,t}\binom{n_\sigma}{k}
       (Q'pa)^p (Q' q/a^2)^q/q!,\qquad p=2k .                       \tag{R8}
$$
Indeed $1+k\le 2k$ for positive $k$, $q!\le q^q$, and one can
take $Q'=Q^2$ with $0^0=1$. At almost every common target, (N4)
gives this also at **all sufficiently large depths** at each fixed
$d$ with a side-dependent polynomial $Q'$ by absorbing
$J^{(1+\delta)m_d}$ once when $k+q>0$. At $k=q=0$ the normalized
value is one for $h=0$. The side-dependent exponent is unnecessary
on the selected subsequence. The seven resonant classes would
likewise follow from a polynomial inverse compensation at the
chosen target, still open here. No step divides an odd vacuum.

For these conditional R8 cases, L/words (R1)–(R7) applies without
any local projection of a spectral list. In brief one side of each
paired minor Cauchy–Schwarz costs $(C_d\sqrt\beta)^{2k}$ before
taking roots, and (W1) pays the inverse-square side. In the two
chirality sums $k-q=s_\sigma-s_{-\sigma}$ has opposite signs, so
the powers $a^{2(k-q)}$ in (R8) cancel after the outer root.
The ordinary dilations still supply $a^r$ at $2r$ rows. The
resulting bound per selected nonempty centered coefficient is
$C_{d,t}(C_d a\sqrt\beta (Q')^2 r)^r$ in integrated list variation
divided by $z_0$. The tag sum contributes $R^{2r}/(2r)!$. Restore
the ordinary contact on allowed heights and the equation mixed
factor of F (16)–(21) as in L/words §3. They cost respectively
$O_R(a\beta)$ in nonconstant norm and at most
$\exp(C_d R\sqrt\beta)=a^{-o(1)}$ in total norm. Hence for every
fixed $R$ and $0<\epsilon<1$, the full or low variation after
subtracting the empty-ordinary polynomial $p(0)e^{\xi^TM\eta}$
is $O_{d,t,R,\epsilon}(a^{1-\epsilon})$. This is cutoff first.
No volume bound or new twisted fit enters.

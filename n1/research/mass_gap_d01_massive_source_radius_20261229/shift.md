# The sea mass as a shift of the pair source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, adjoint overlap C14.2, C18, D01.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.

Inputs, with blobs at the main input of the [README](README.md):
[Ball §§1–4](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md)
**9b86433e4e8de9295209f37ab5a6b33fd5ca98b6**,
[Radius §§1, 4](../overlap_adjoint_20261205/overlap_antiperiodic_radius_dec25.md)
**beec1bf6bd27d0c2b27e03e934ffec729d394d18**,
[Common §3](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md)
**7b906167516995dad0b39bbe0d74309ae5ea4eb4**,
[Scalar subtractions §§1–3](../overlap_adjoint_20261205/overlap_division_scalar_dec24.md)
**ada8435b94c8e452577f8dfbb943ba1707e3d01c**,
[Density (1)](../overlap_adjoint_20261205/overlap_mixed_density_dec25.md)
**d9614d156fe8705e2ec60d5159c7d216ebeb1789**,
[AP radius (1)](../overlap_adjoint_20261205/overlap_ap_radius_dec25.md)
**4664985658aca8712cf32d9baab032935d62492a**,
[AP measured §2](../overlap_adjoint_20261205/overlap_ap_measured_dec25.md)
**edcd0db077deaa1947a6255c82d07dc87264198d**,
[Ward §2](../mass_gap_d01_vanishing_sea_mass_20261229/ward.md)
**11490115c5db31184384456ce78f8ee6f121457d**.

## 1. The functional

Use the original fixed-ratio prescription at depth $n$, with four
antiperiodic seams, a selected period $d$ and the **unchanged** bare
coupling. The mass is $m=a\rho$, and
$$
   U=\frac m{b_n},\qquad |U|\le C(1+n)\rho\longrightarrow0            \tag{1}
$$
by Ward §2. In the centered description of Ball §1 a constant mass
is an even label whose profile is one. It is the charge-two pair
with the matrix $m+(1-m)D$ of the true action. No approximation in $m$
is made, and no term of initial degree two or more contains a mass
label.

Let $\Lambda$ be a finite list of the 24 currents and six pairs with
the profiles, birth and shares $q_j$ of Radius §1. The arrays with
mass labels produce, at each step, scalars that contain at least one
label of $\Lambda$ and any number of mass labels. Subtract from them
the Taylor jet of total order at most three of Scalar subtractions
(3), as in Ball §3, and the scalars without mass labels as before.
Write $S_N(q,u)$ for the sum of everything subtracted, as a
polynomial in the labels of $\Lambda$ with coefficients analytic in $u$.
Then $S_N(0,u)=0$ and $S_N(q,0)$ is the recorded subtraction. With
$\langle\cdot\rangle_{m}$ the law of mass $m=b_nu$ divided by its
**own** vacuum, let $\Phi_I(u)$ be the coefficient of $\prod_{j\in I}$ in
$$
   \Phi(q,u)=e^{-S_N(q,u)}\,
      \big\langle \mathcal E_\Lambda(q)\big\rangle_{b_nu},\qquad
      F_{d,N}=\sum_I\eta_I\Phi_I(0),\quad
      F^{(m)}_{d,N}=\sum_I\eta_I\Phi_I(U).                             \tag{2}
$$
Here $\mathcal E_\Lambda$ is the generating insertion of the centered
labels with their inverse matrices and degree-two preimages. All of
these are the ones of zero mass. The scalar of the mass alone occurs
in numerator and vacuum and cancels (Ball §3). It is extensive and is
not estimated. The mixed scalars do not cancel. This is why they are
in $S_N$.

**Form of the subtraction.** Constant profiles have only their value
in a Taylor jet. So each term of $S_N$ is a sum over original sites
$z$ of products of derivatives, of total order at most three, of the
profiles in $I$ at the one point $z$. The coefficients are numbers.
They depend on the cutoff, the period, the fitted coupling and $u$,
and not on the gauge field or the profiles. The redefinition (2) is
triangular in the degree and is inverted by $e^{+S_N}$. For one label
the current has no scalar. The pair has charge two, so by the charge
rule modulo four only odd powers of $u$ occur. Thus
$$
   \Phi_{\{j\}}(u)=\langle O_j\rangle_{b_nu}-s_j(u),\qquad
      s_j(-u)=-s_j(u),                                                 \tag{3}
$$
and $s_j$ is linear in the profile $f_j$ and its first three
derivatives. The physical slots carry an additional factor $1-m$ per
pair of letters by Action (3) of the packet cited in Ball. It is at
most one on each coefficient and tends to one.

## 2. The estimate

**Theorem.** *Let $K$ be a closed cube, and $\rho_K,C_K$ as in Radius
(2). Let $r$ be the smaller of the fixed radii of Ball (2) and Density
(1), and $\varrho=\min(\rho_K,r/16)>0$. At each selected
$d$ there are $C_d$ and an onset beyond which*
$$
 \boxed{\displaystyle
   \sum_{I\subset\Lambda}\Big(\prod_{j\in I}\varrho q_j\Big)
      |\Phi_I(U)-\Phi_I(0)|\le C_d|U| }               \tag{4}
$$
*for all lists and shares. Consequently there are onsets $N'_K(d)$ with*
$$
   \sup_{d\ge d_K}\ \sup_{N\ge N'_K(d)}\|F^{(m)}_{d,N}\|_{\varrho}
                       \le C_K+1 .                                      \tag{5}
$$

*Proof.* Fix $d$. In Ball §§1–2 use the list $\Lambda$ for the other
labels, with radii $rq_jL^{2s/5}$, and one constant mass with
$rL^{7s/10}$. Its (2) bounds all terms with a mass label, for any
number of labels, any depth and any period. The character enters as in
Common §3. The scalar remainder after (3) there costs
$C r^2L^{-37s/50}$ at step $s$, which is summable. Ball (4) gives a
disk $|u|\le r_d$ on which the compensated vacuum is at least half its
lower bound at zero. The compensated numerator is bounded on the same
disk by absolute sums. Hence for all $|u|\le r_d$, beyond the onset,
$$
   \sum_{I\subset\Lambda}\Big(\prod_{j\in I}\frac{rq_j}{8}\Big)
          |\Phi_I(u)|\le\Lambda_d ,                                     \tag{6}
$$
with $\Lambda_d$ independent of the list, the shares and $N$. At $u=0$
this is the first line of Density (1). Both $r_d$ and $\Lambda_d$ depend on
the period.

Since $\varrho\le r/16$, (6) holds with weights
$w_I=\prod_{j\in I}\varrho q_j$. At finite cutoff each $\Phi_I$ is
holomorphic on the disk. Choose numbers $\epsilon_I$ of modulus one with
$\epsilon_I(\Phi_I(U)-\Phi_I(0))\ge0$. The function
$g(u)=\sum_Iw_I\epsilon_I\Phi_I(u)$ is holomorphic with
$|g|\le\Lambda_d$. Schwarz's lemma for $g-g(0)$ gives
$$
   \sum_Iw_I|\Phi_I(U)-\Phi_I(0)|=g(U)-g(0)
           \le\frac{2\Lambda_d}{r_d}\,|U| .
$$
This is (4). By (1) its right side tends to zero. For (5) add Radius (2),
whose norm decreases with the radius, and enlarge the onset at
each $d$ until the right side of (4) is at most one. $\square$

The volume dependence of $r_d$ and $\Lambda_d$ does no harm, because
$U\to0$ at each fixed $d$ and Radius (2) already permits a separate
onset for each period. The theorem gives no radius in $u$ that is
uniform in $d$, and no onset uniform in $d$.

**Birth at a lower level.** Let the labels of $\Lambda$ be born at
$t$, with the mass at the fine end as before. In Ball (2) the part
with only other labels is zero above $t$, and below $t$ it obeys the
bound for that birth. So (6) and (4) hold for $F_t$, with the
mass-dependent jets of the scalars produced below $t$. The scalars
produced above $t$ contain mass labels only and cancel. From
AP radius (1),
$$
   \|F^{(m)}_N-F^{(m)}_t\|_{\eta}
        \le \|F_N-F_t\|_{\eta}+C_d|U|\longrightarrow0                   \tag{7}
$$
at a common smaller radius $\eta$ and fixed $d$.

## 3. The divergence of the unchanged subtraction

The audit cited in the README proves for the unscaled pairs
$\partial_m\log Z_m\ge3mV/169$ at the regulator. It follows that the
one-pair reading in physical units is at least $c_d\,\rho/(a^2x_N)$ if
the subtraction of zero mass is kept. That subtraction vanishes for
one pair, by charge.

By (3) and (4), for a pair with profile in $K$,
$$
   \langle O_j\rangle_{m}=s_j(U)+O\big(C_d|U|\big).                    \tag{8}
$$
A finite partition of the constant profile at fixed $d$ carries (8) to
the aggregate used in the audit. So the whole divergence is in the
local number $s_j$. It is the mixing of a dimension-three operator with
the identity, with a coefficient of size $m/a^2$ up to logarithms in
these units. At a mass which vanishes only like $a\rho$ it has to be
subtracted. The audit names a separate mass-dependent subtraction as a
possible repair. Here it is written down and its remainder is bounded.

In the free theory the same thing is elementary. With heights $c(p)$
and $d_c^2=c^2+m^2(1-c^2)$,
$$
   \frac{1-c^2}{c^2}\,m-\frac{1-c^2}{d_c^2}\,m
       =\frac{m^3(1-c^2)^2}{c^2d_c^2}.                                  \tag{9}
$$
The momentum average of the first term is of order $m$ at the
regulator, that is $\rho/a^2$ in physical units. The right side is of
order $\rho^3\log(1/a)$. [The checker](check_free_subtraction.py)
evaluates both.

## 4. What is not covered

**The measured elementary rows.** The norm of the continuation also
sums the ordinary and equation rows over all degrees. In the original
argument the currents and pairs act on the ket at the level $t$. Above
$t$ the ket carries the elementary rows and no renormalized label. Its
input is the bound $[Ca^\varepsilon(1+b)^{9/10}]^b$ on the integrated
norm of $b$ centered ordinary rows (AP measured §2, item 3).

The sea mass acts at **every** level above $t$, together with these
rows. Adding a mass label to $\Lambda$ at the level $t$ gives a
different law. Hence neither (4) nor (7) applies, and the
bound for $b$ rows has to be proved on the massive law. The packet of the
vanishing sea mass does so for each fixed degree, with a cost
$\rho^{-K(b)}$. That cost is not summable against $R^b/b!$ uniformly
in the cutoff by the estimates given there. The audit identifies the
same gap. It is not closed by the present note.

**Other limits of the statement.**

* The coupling is the one of zero mass. For a coupling refitted at
  mass $m$ one also needs a disk in the displacement of the target, and
  the dependence of the inverse matrices on it.
* The local jets at mass $m$ are a prescription for the source. The
  separated correlations of labels with disjoint supports are not changed
  by the jets of the joint label sets. Every product containing a
  single pair is changed by (3).
* Nothing is said about sharp projections, about the exact-zero-mass
  comparison, or about the Ward defects of E07 and E08.

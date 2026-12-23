# Absolute mass of all selected overlap singular values, including saturation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18, D01, D02 and D04.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the actual fields](overlap_clover_target_dec23.md)
and [projection (1)–(3)](overlap_clover_projection_dec23.md)
through **43b94edd0e660cfd7903755e6007796f4dbbad18**.
We use the column inequality of [paired minors (3)](../november_majorana_transfer_20261201/wilson_clover_bands_dec23.md),
blob **d11cd1025b18b61fc83243847462bb6d11fa8656**,
only as a finite matrix inequality. The Pfaffian,
charge convention, probability and signs below belong
to the overlap route.

## 1. Coefficients before division

Let $\xi,\eta$ denote the left equation and ordinary
sources in this order. Write $Z$ for the **undivided**
polynomial of the corrected fields at the links. By
[the true equation identity (1)](overlap_massless_contacts_dec23.md),
$$
               Z=e^{\xi^T M\eta} Z_{\rm ord} .                       \tag{1}
$$
Here $Z_{\rm ord}$ is the ordinary polynomial alone.
At positive mass its exponent after division by $p_m$
has skew matrix $a V D_m^{-1} C^{-1} V^T$ on ordinary
tags, with rows $v_i^T$ of $V$. At zero (1) follows
by continuity of the undivided polynomial.

Use all the distinct singular values of the **massless**
$D$ as labels, including zero. Writing $P_s$ for their
orthogonal projections, $P_s^T C=C P_s$ by [ray spectrum
§2](overlap_radial_spectrum_dec23.md),
blob **07d59fd9abfe1890673525bc1d5f7b013abed28c**.
Also $D_m$ commutes with these projections and has
singular value $s(m)=\sqrt{m^2+(1-m^2)s^2}$ on $P_s$.
Therefore $CD_m$ has no bilinear entries across
different subspaces of this splitting. Take its skew
normal form separately in each, giving
$$
 CD_m=Q\left(\bigoplus_{j\ {\rm pairs}}s_j(m)J\right)Q^T,\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
Here $\overline Q$ is the unitary matrix of the chosen
basis vectors. The subspaces have even dimension since
the positive-mass restriction is nonsingular and skew.
In particular keep the splitting at $m=1$ too.

For a selected set of $2k$ ordinary labels use its rows
in $V$ in source order. For each $k$-subset $I$ of pairs
record at the unordered list of $s_j$ for $j\in I$
the following atom:
$$
 \boxed{\displaystyle
   (-a)^k\det Q
      \left(\prod_{\substack{j\notin I\\{\rm pairs}}}s_j(m)\right)
                         \det(V\overline Q_I) .}                    \tag{2}
$$
Indeed the inverse skew pair is $-J/s_j(m)$ in the
congruence for $D_m^{-1} C^{-1}$. Exterior expansion gives
the determinant on the $2k$ selected columns. Multiplying
by the actual $\operatorname{Pf}(CD_m)$ supplies the
complementary product. The empty list has coefficient
$p_m$. Odd orders vanish. At $m=0$ one can first lift
just the zero pairs by a positive scalar in this basis
and return it to zero in the bordered Pfaffian. One
must use every zero pair. On that subspace the whole
top exterior power cancels the basis change in $\det Q$.
On a positive space every grouped contribution is
determined by the corresponding power of its inverse
skew form. Thus grouping by equal lists gives basis
independence in all cases. The eigenspaces are measurable
on each multiplicity stratum, and one can use projected
coordinate vectors and their skew partners to choose
a measurable basis. The full ordinary coefficient is
the sum of these atoms. The signs in (2) use the
positive, unrescaled exponent.

Use total variation after grouping the lists, and sum
over exterior coefficients with the products of tag
radii of total sum at most $R$. Denote the resulting
norm by $\|\cdot\|_{r,\mathrm{var}}$. The mixed factor
has only the empty list. Products combine lists by
unordered union, so the norm is submultiplicative.
Any measurable grouping into spectral intervals is
contractive. This marking records the singular values
used by the ordinary **surplus** after (1).

## 2. Summability down to a common vanishing physical mass

For $m>0$ let $B^2$ bound the squared row norms after
multiplying each column of $V\overline Q$ by
$\sqrt{a/s_j(m)}$ in its pair. Let $B_v$ bound all
original row norms including the equation profiles.
At each field,
$$
 \begin{aligned}
 \|Z_{\rm ord}-p_m\|_{r,\mathrm{var}}&
      \le p_m\big[\cosh(\sqrt e\,R B)-1\big],\\
   \|\exp(\xi^T M\eta)\|_r&\le e^{2R B_v}.
 \end{aligned}                                                       \tag{3}
$$
Indeed for the weighted $2k$ by full array the sum of
the absolute paired determinants is at most
$(k B^2)^k/k!\le e^k B^{2k}$ by the cited column bound.
For clarity, each pair costs half the sum of its squared
column lengths by Hadamard, and the total of these
nonnegative costs is at most $k B^2$. The exterior
subset sum supplies $R^{2k}/(2k)!$. For the mixed
factor the Gram determinant bound gives $B_v^{2k}$
and the two subset sums give $R^{2k}/(k!)^2$.
Use $\binom{2k}{k}\le4^k$. The column estimate keeps
the order cost exponential even before summing
different spectral choices.

Off $\mathcal B$ in projection (1), (2) there applied
to the conjugate profiles gives
$$
 B_v\le C,\qquad
 B^2\le C\left(\frac{a}{m}\delta^2+\frac a t\right)
           \le C'\beta^{-1/120},
 \qquad a\beta^{-1/40}\le m\le1 .                                   \tag{4}
$$
In fact the norm is the sum of $a\|P_s\overline v_i\|^2/s(m)$
over all distinct singular values. Split at $t$ and use
$s(m)\ge\max(m,s)$. Everywhere $B_v\le C\sqrt\beta$,
$B^2\le C\beta^{1+1/40}$. Thus (3) on $\mathcal B$
costs at most $\exp(C_R\beta^{41/80})$ times $p_m$,
absorbed by $C a^{1/3}\beta^3$ in projection (1).
In particular these bounds control the sum of absolute
marked contributions even for the unbounded linear array.
A direct sum of entrywise products of pairs would have
cost an exponential in $\beta^{1+1/40}$.

Using $M^*$ from projection §3, uniformly in this whole
mass range and all ambient periods of the target,
$$
 \boxed{\displaystyle
 \frac1{Z_m}\int
      \|Z-p_m e^{\xi^T M^*\eta}\|_{r,\mathrm{var}}d\mu_\beta
                              \le C_R\beta^{-1/120}.}              \tag{5}
$$
The nonempty lists are bounded by (3)–(4). On the good
set telescope the mixed exponentials at cost
$C_R\sum_{i,j\ {\rm tag\ pairs}}r_i r_j|M_{ij}-M^*_{ij}|$
and use projection (3). On the rest use (3) and the
bounded limiting matrix. For balanced coefficients alone
this gives $C_R\beta^{-1/60}$ for **every** $0\le m\le1$
by (1), including when $p_0=0$. Odd excess and extra
equations give zero. The error estimate for the mixed
part uses a list fixed before integration. The nonempty
list estimate can take the supremum over unit profiles
before integration by its common event, using separability
of the finite sample arrays. Countable lists follow by
exhaustion. Tails beyond degree $b$ gain $2^{-b}$ from
the estimates at twice the radius.

## 3. Zero mass without discarding the first saturated term

At $m=0$ put $w=a\beta^{-1/40}$. Restrict the measure
in (2) to lists entirely in $[0,w]$, including the empty
list, and leave (1) unchanged on the mixed factor.
Write $Z_{\rm low}$ for the result. Equivalently
project the ordinary rows in $Z_{\rm ord}$ alone on
$\mathbf1_{[0,w]}(|D|)$. Write
$$
             \mathcal N(F)=Z_0^{-1}
                \int \|F\|_{r,\mathrm{var}}\,d\mu_\beta .
$$
For $aN\le\beta^{1/32}$ we have
$$
 \boxed{\displaystyle
  \mathcal N(Z-Z_{\rm low})
    \le C_R\beta^{-1/120}\mathcal N(Z_{\rm low})
                  +e^{-c n^4\beta^{-1/3}/\lceil\beta\ell^2\rceil}.} \tag{6}
$$
For the local columns without rays the range extends to
$aN\le\beta^{1/3}$, with the last term replaced by
$e^{-c n^4\delta^4}$. In these inequalities
$\mathcal N(Z)=\mathcal N(Z_{\rm low})+\mathcal N(Z-Z_{\rm low})$
by disjoint lists.

Indeed (2) or its skew expansion gives
$Z=Z_{\rm low}\exp(\eta^T B_{\rm high}\eta/2)$ with
the high exponent marked one value at a time. Its
atom at $s>w$ is $a V P_s D^+ C^{-1} V^T$ in the skew
matrix $B_{\rm high}$, where $D^+$ is the inverse off
the kernel extended by zero. The product identity
holds even with zero pairs since the high block has
no kernel. Off the failure set apply (3) to the high
exponential alone with vacuum factor one and (4) with
$w$ in place of $m$. This gives the first term of (6).

On $\mathcal B$ use (2) without dividing by $p_0$.
Each complementary product is at most
$p_{\beta^{-1}}\beta^k$, since the lifted singular
values increase and each omitted slot is restored
with at least $\beta^{-1}$. The same column inequality
with squared row bound $C\beta$ before the scale
$a\beta$ now gives
$$
 \|Z\|_{r,\mathrm{var}}
        \le p_{\beta^{-1}}e^{C_R\sqrt\beta}
                             \cosh(C_R\sqrt a\,\beta).
$$
Apply projection (1), using just the stronger local
version for the second domain. This proves (6).

For two excess tags the high coefficient has factor
$p_0$ before integration and its total variation is
bounded in original vacuum units by $C_R\beta^{-1/120}$
on **all** ambient periods. Use the same good-set bound
and on the failure event use $B^2\le C\beta a/w$
on the high space and (3) for the mixed factor.
If every surviving mixed choice leaves two tags of
one chirality, the entire two-excess variation instead
costs at most $C_R a$ on all periods. Indeed every
$P_s$ commutes with chirality by $\Gamma D\Gamma=D^\dagger$
and normality. On $s>0$, $D^{-1}-1$ reverses chirality by
[the chiral compression](surplus_chiral_equation_hierarchy.md),
so the same-chirality matrix entry at $s$ is just
$a v_i^T P_s C^{-1}v_j$. Sum absolute values by orthogonal
Cauchy–Schwarz at cost $a B_v^2$. The kernel at a vacuum
zero has at least four complex coordinates by the
untwisted index and the separate symplectic degeneracies
in that proof. Two excess tags cannot saturate it.
Use the mixed bound and projection (1) as before.

In particular (6) is a relative reduction even for
the saturated coefficients. The first possible kernel
quartet, and the low opposite-chirality pair on the
invertible sector, still need absolute bounds in the
original vacuum units. There is no uniform mass-continuity
conclusion from (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

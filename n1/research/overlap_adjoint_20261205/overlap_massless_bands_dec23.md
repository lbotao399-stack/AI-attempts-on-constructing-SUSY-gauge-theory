# Removing ordinary pairings above a shrinking physical energy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14 and C18 at D01, D02 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [boxes (1)–(7)](overlap_massless_boxes_dec23.md) and
[the common physical fields](overlap_massless_contacts_dec23.md)
through **0060e85d1dfc6a3491c86494cf029fe71588ac92**.
Keep the **massless action**, its vacuum $Z_0$ and the
undivided fine field integrals. [Terminal spectral sources (1)–(2)](terminal_spectral_sources.md),
blob **6d45e2a1e0914d8ba3cc248985fcf625f6018126**, controls
the error by the reciprocal of a large physical threshold.
Here the threshold in physical units tends **to zero**.
The paths at which this is possible matter.

## 1. Which columns can be projected

Take the four and six runs of [box rows §1](overlap_thermal_boxes_rows_dec23.md),
blob **1a571264b7e3b2d6ccd7e7d34156c7b0039cd612**, and the
rays of [ray spectrum §1](overlap_radial_spectrum_dec23.md),
blob **07d59fd9abfe1890673525bc1d5f7b013abed28c**,
on a fixed compact support. Use the same tile of side
$n=16\cdot3^{j+c_0}$ and the same margins, $i\ge j+c_0$.
Use either conjugation and allow $C^{-1}$ on a column.
For $t=\beta^{-1/10}$ and the full-lattice projection
$\Pi_t=\mathbf1_{[0,t]}(|D|)$, on an event common to
these columns,
$$
 \boxed{\displaystyle
    \sup_v\|\Pi_t v\|_2\le C\beta^{-3/50},\qquad
    \mathbb P_m(\text{failure})\le C a^{1/3}\beta^3
                        \quad(0\le m\le1).}                         \tag{1}
$$
The estimate applies to the source columns, not to arbitrary
unit columns or the descending ternary paths.

Indeed take the same two local tests of box rows §1 on
the tile, with the extra paths in ray spectrum §1. They
involve only internal gauge bonds. Under the open pure
probability their combined failure set $\mathcal B$ satisfies
$$
 \mathbb P_{{\rm g},{\rm box}}(\mathcal B)
             \le \exp(-c n^4\beta^{-1/3}/L),\qquad
                              L=\lceil\beta\ell^2\rceil .            \tag{2}
$$
The energy failure costs $e^{-c n^4\ell}$. In the other
test use the bounded-difference estimate of those proofs
on each time residue and offset pair, separately in the
two time orders. The exponent is $c n^4\beta^{-1/3}/L$
before the union bound. The origin, anchor, width, residue
and offset choices together cost $C\log n$ in the logarithm
apart from the test net, whose log size is at most
$C\ell(n^4/\beta^8+(an)^4\beta^{2/3})$. All are smaller
than half the exponent eventually. On the complement
the cutoff about large plaquettes and transverse average
of [projection §§1–2](overlap_thermal_rows_projection_dec23.md)
give $C(\ell^{1/2}\beta^{-1/10}+h t+h^{-3/2}+\beta^{-1/12})$
with $h=\lfloor\beta^{1/25}\rfloor$, proving the column
estimate. This deterministic part uses no probability
for the Dirac matrix outside the tile.

For any $N$ here, use the open comparison at
$v=\max(m,e^{-n^{1/3}})$. By Cauchy–Schwarz and boxes
(4) the open sea probability of $\mathcal B$ is at most
$e^{-n^4s}$ since $\beta^{-1/3}/(Ls)\to\infty$. Apply
the binary entropy inequality and boxes (5). The upper
bound is $C[(1+\log n)n^{-1/3}+n^{-4}]/s\le C'a^{1/3}\beta^3$.

There is a stronger **source-weighted** estimate in the range
$$
                       aN\le\beta^{1/32}.                           \tag{3}
$$
This includes tori with physical side tending to infinity.
Under the pure torus probability (2) still holds with
a smaller $c$. Indeed the density relative to independent
pure open tiles and seam Haar is at most $e^{CV(1+\beta)/n}$
by the seam estimate of boxes §1 at $q=\theta=0$, with no
matrix. This log cost is $o(n^4\beta^{-1/3}/L)$ by (3).
Also $Vs=o(n^4\beta^{-1/3}/L)$ since $V/n^4\le C\beta^{1/8}$
and $1/8-3/2+4/3=-1/24$. Using boxes (4) at $u=\beta^{-1}$
for the second moment and at zero for the partition ratio,
$$
           Z_0^{-1}\int_{\mathcal B}p_u\,d\mu_\beta
                       \le e^{-c n^4\beta^{-1/3}/L}.                \tag{4}
$$
The integrand on this set can therefore include saturation
on fields of zero vacuum weight.

## 2. An undivided identity with both chiralities

Write $Z$ for the full undivided source polynomial at the
links after the prescribed equation subtraction, with mixed
exponential as in contacts (1). Its remaining factor uses
only ordinary rows. This factorization holds coefficientwise
at singular fields by taking positive mass down to zero in
the full polynomial. There is no independent noise in these
fine insertions. Use all of the equation paths of contacts §1.
For ordinary paths choose either of the two rows of this table.
Here $w$ is a fine singular threshold, so its physical
energy is $w/a$.

| Ordinary paths | $w$ | $\epsilon$ |
|---|---|---|
| Four or six runs and rays only | $a\beta^{-1/10}$ | $\beta^{-1/50}$ |
| Also any number of descending ternary paths | $a\beta^{-1/20}$ | $\beta^{-1/100}$ |

In the ordinary factor only, replace each four-run, six-run
and ray covector $v_i^T$ by $v_i^T\Pi_w$ with
$\Pi_w=\mathbf1_{[0,w]}(|D|)$. Leave each ternary row
unchanged. Write $Z_{\rm low}$ for the resulting polynomial
with the **original** mixed exponential. With $D^+$ the
inverse on the complement of the kernel, extended by zero,
the identity is
$$
 \boxed{\displaystyle
       Z=\exp(\eta^T B\eta/2)Z_{\rm low},\qquad
       B_{ij'}=a v_i^T(1-\Pi_w)D^+ C^{-1}v_{j'} }                   \tag{5}
$$
except that $B_{ij'}=0$ for two ternary rows.
The column $\eta$ denotes the ordinary sources. To see this,
hold the projections fixed and use $D_\rho$ at $\rho>0$
in both ordinary factors. The projectors commute with the
inverse by normality, and $\Pi_w^T C=C\Pi_w$ by ray spectrum
§2. If either row is changed, the remaining pair has exactly
one $\Pi_w$ by idempotence. Subtract the skew exponentials,
then send $\rho$ down to zero. The high block has a finite
limit. The two undivided polynomials converge by finite
Berezin integration. This also proves that every coefficient
at the first possible saturated degree of the ordinary
factor agrees exactly on a given kernel stratum.

Off $\mathcal B$ split the high block at $t$.
For two changed ends the bound on its entry is
$C[(a/w)\beta^{-3/25}+a/t]$, and for just one changed
end it is $C[(a/w)\beta^{-3/50}+a/t]$. The first table
row has **two changed ends on every ordinary pair**,
giving exponent $1/10-3/25=-1/50$. The second row gives
$1/20-3/25=-7/100$ at two changed ends and
$1/20-3/50=-1/100$ at one. Two unchanged ends contribute
zero to $B$. An equation label is never an end of $B$. The same
estimates hold for the sum of the absolute entries
over any disjoint subdivision in singular value, by
orthogonality and Cauchy–Schwarz separately on both bands.
In particular with the exterior norm $\|\cdot\|_r$ of
[series §1](overlap_thermal_rows_series_dec23.md) at total
radius at most $R$,
$$
          \|\exp(\pm\eta^T B\eta/2)-1\|_r\le C_R\epsilon
                              \qquad\text{off }\mathcal B .          \tag{6}
$$

## 3. Full physical series including the fourth degree

For any polynomial $F$ at the links put
$\mathcal N(F)=Z_0^{-1}\int\|F\|_r\,d\mu_\beta$.
On (3), for either choice in the table,
$$
 \boxed{\displaystyle
 \mathcal N(Z-Z_{\rm low})\le
      C_R\epsilon\min\{\mathcal N(Z),\mathcal N(Z_{\rm low})\}
                        + C_R e^{-c n^4\beta^{-1/3}/L}.}          \tag{7}
$$
The constants are independent of the number of tags. In
fact off $\mathcal B$ use (6) in both directions. On
$\mathcal B$ a term with $2k$ ordinary tags after the
mixed factor has modulus bounded by
$$
             (Ca)^k
      \prod_{\substack{2k<l\le12V\\{\rm singular\ slots}}}
                        \sigma_l(D)^{1/2}\le (Ca/u)^k p_u,
                     \qquad u=\beta^{-1}.
$$
Use increasing singular values and [the exact extremum (5)](overlap_sewing_words_dec20.md),
blob **8da4906ed2e53a6d66131a3dcb44d4eb3b68f2a9**.
It applies also to projected rows by their counting norm,
with zero beyond dimension. The last inequality uses
$\sigma_l(D_u)\ge\max(u,\sigma_l(D))$ on every slot,
including the $2k$ restored slots. The sum of the weights
of size $2k$ subsets is at most $R^{2k}/(2k)!$.
The mixed exponential costs at most $e^{CR^2}$. Thus
both polynomial norms are bounded by $C_R p_u$ everywhere.
Use (4) to conclude. The bound survives taking the
pointwise supremum over test lists on both sides with
each norm integrated separately, by the same common-event
argument and finite-dimensional separability.

Consequently on (3) a uniform bound for either full series
is equivalent to one for the other in this norm. If such
a bound holds, (7) gives a vanishing **absolute** error also
with arbitrary bounded gauge spectators. Without such a
bound (7) is relative. In the four-ordinary coefficient,
the omitted pairings can multiply a two-row coefficient.
No uniform bound on the latter at opposite chiralities
is inferred here.

For just two ordinary rows after the mixed factor, the
error is absolute **without (3)**. Equation (5) at degree
two gives $p_0 B_{ij'}$. The bound off $\mathcal B$ is
$C\epsilon p_0$, while everywhere $|B_{ij'}|\le C a/w$.
Use (1) at zero. Thus for all $i\ge j+c_0$ of boxes (1),
$$
           Z_0^{-1}\int p_0 |B_{ij'}|\,d\mu_\beta
                           \le C\epsilon .                          \tag{8}
$$
The sum over subdivisions of this high block obeys the
same bound. Equations (5)–(8) preserve the unrestricted
ternary-to-ternary pairings and the kernel. The absolute
bound on the remaining ordinary integral is open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

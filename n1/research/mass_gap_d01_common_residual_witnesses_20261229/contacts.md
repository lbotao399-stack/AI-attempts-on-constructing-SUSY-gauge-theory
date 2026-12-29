# All contact degrees on the same positive-mass integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U03, U08–U09 and U12.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

## 1. Source order

Use [Stop](stop.md) and the elementary families and
norms of [AP Measured (1)–(3)](../overlap_adjoint_20261205/overlap_ap_measured_dec25.md).
The norm at $r$ sums absolute coefficient norms on
subsets with product radii having total at most $R$
per elementary kind. Output slots use the Hilbert norm.
Use $F=a^{-1/2}v^T$ on the stacked equation rows and
$\sqrt a\,V$ on the stacked ordinary rows. In this
notation $V$ is a matrix of rows before dilation and
$B=B_t$. Take the corrected equation sources $\xi$,
ordinary sources $\eta$ and output sources $\zeta$,
in that order. Keep the whole subtraction
$\exp(-\xi^T F D_m C^{-1} F^T\xi/2)$, including between
measurements made at different levels. Use
[Paths §2](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
Write $w=\sqrt a\,V^T\eta+B^T\zeta$ and use
$$
 Z_{\rm c}=\exp(\sqrt a\,\xi^T F C^{-1}V^T\eta+\eta^T N_b\eta/2),
 \qquad
 \mathcal Y^m_t=
 Z_{\rm c}\exp(a\eta^T V C^{-1}V^T\eta/2)
              \Phi(e^M\Psi;\sqrt{1-m}\,w).                         \tag{1}
$$
Here $M$ is the mass operator of [Chirality §1](chirality.md),
and $N_b$ is the actual birth matrix. The additional
factor for the raw version $\widetilde{\mathcal Y}^m_t$ is
$$
 \exp\{\xi^T F C^{-1}B^T\zeta+
        \sqrt a\,\eta^T V C^{-1}B^T\zeta+
           \zeta^T B C^{-1}B^T\zeta/2\}.                           \tag{2}
$$
Use the indicated parts for partial restoration.
These are exact finite identities. Completing the
massive Gaussian on an equation removes its $D_m$
against the inverse, while an equation pair leaves
$F D_m C^{-1} F^T$, canceled by the subtraction.
In particular the contacts in (2) have no
$\sqrt{1-m}$ factor. A pair of noisy widths $h,h'$
uses $a(\min(h,h')-1)/2$ on the common signed
connector, including when the arguments coincide.
There is no equation birth.

Let $T^{\rm ph}$ be $T_t^m$ with degree dilation by
$\sqrt{1-m}$, and $\widehat Z$ the same discrete
reference table as in AP Measured §2. We claim for
every fixed $C'$ after delay
$$
 \begin{aligned}
 e^{C'V_t}[\,\|\mathcal Y^m_t-Z_{\rm c}T^{\rm ph}\|_r\,]_m
       &\le C_R a^{\varepsilon/2},\\
 e^{C'V_t}[\,\|\mathcal Y^m_t-\widehat Z T^{\rm ph}\|_r\,]_m
       &\le C_R y^{-1/100},\\
 e^{C'V_t}[\,\|\widetilde{\mathcal Y}^m_t-\mathcal Y^m_t\|_r\,]_m
       &\le C_R(a^{\varepsilon/4}+\rho^{1/3}).                    \tag{3}
 \end{aligned}
$$
Only the third bound needs the slower mass error.
Here $\varepsilon=10^{-9}$ as in [Rows](rows.md).

## 2. Two local directions

We detail the use of
[Local (1)–(5)](../mass_gap_d01_vanishing_sea_mass_20261229/local.md)
on the original fixed-ratio history at the growing stop.
Use $j=n-r$, $R_j=l^r$ and the two per-anchor costs
$D_b(j),D_b^+(j)$ there for $b=1,2$ distinguished
directions, the second with positive mass degree.
For numerical site weights $w_0'$ on these directions,
$$
 D_b(j)\le Q^C(w_0')^b R_j^{\gamma b},\qquad
 D_b^+(j)\le Q^C\rho a R_j(w_0')^b R_j^{\gamma b} ,                \tag{4}
$$
where $\gamma=3/5$ for odd and $6/5$ for even directions.
For fixed stencils $Q=P$ in the notation of Stop.
For wider gauge stencils of width less than
$h_*=\lceil y(\log y)^{3/2}\rceil$, include the
factor of [Widths §2](../overlap_adjoint_20261205/overlap_division_widths_dec25.md)
in $Q$. The result still satisfies $Q=a^{-o(1)}$
since $b(y)=\lceil(\log y)^2\rceil$ and
$h_*/b(y)=o(\log(1/a))$. The additional width weight
$h^4$ is polynomial. These are single-use costs
for the at most two designated stencils.

Indeed the fixed-ratio inputs to Local §1 are
[Spectrum Local (1)](../overlap_adjoint_20261205/overlap_spectrum_local_dec25.md),
[Adjoints §§1–2](../overlap_adjoint_20261205/overlap_mixed_local_dec25.md)
and the same Linear and Connected of Sites §3.
Use separate lists for the at most two adjoints
**before** the raw $X$ list. This is the actual order
in the right multiplication identity of Adjoints (1).
Keep all canonical cross contractions. The distinct
coordinate estimate per list in Local §2 and its
marked support proof cover this order, including
at a failed seed. The long gauge stencil uses the
fixed paths of Widths and at most the indicated six
derivatives. At the first step a required mass
costs $P\rho a$ by Stop (2), with no long-stencil
price on that mass. For subsequent steps there
is a linear multiplier at most $l^{\gamma b}/2$
by Linear with preimage count. In particular
two odd inputs on one occurrence may be even and
use $C l\le l^{6/5}/2$. A further pure mass input
costs $P\rho aR_{j+1}$ and fits the spare quarter.
For two directions on distinct inputs use
$P D_1(j+1)^2$, with one positive-mass input or a
further mass hit when estimating $D_2^+$. Thus the
four recurrences of Local §1 hold with Stop (2).
Their normalized multipliers are at most $3/4$ and
$3/(4l)$ respectively. This proves (4) with fixed
powers and without an iteration of $Q$.

For a gauge average $Y$ with $w_0'=a^4$, write
$\mu_m=\mathbb E_m Y$ using the real sea vacuum.
Here $\mathbb E_0$ in (5) refers specifically to
the shifted massless law at the same bare coupling.
In a two-label coefficient subtract the two
corresponding means, with one direction conjugated.
Use Stop (3) and the complete-line evaluation.
The one-label numerical exponent differs from
the true mean by at most $K_t Q^C V_t a^{14/5}$.
The mixed scalar summed over steps costs at most
$C_d Q^C a^4\sum_{r\ge1}l^{-8r/5}$ by (4).
The two stopped directions, or products of two
differences of a mean from its extracted scalar,
cost at most $K_t Q^C(1+V_t)^2 a^{28/5}$.
The one-label scalar changes from mass zero by at
most $C_d Q^C\rho a\sum_{r\ge1}l^{-9r/5}$.
Thus, including the two stopped costs in the mean,
$$
  |\mu_m-\mathbb E_0Y|\le a^{4/5},\qquad
           \int|Y-\mu_m|^2\,d\nu_m\le a^{5/2}.                    \tag{5}
$$
All powers here allow the fixed products of $K_t,Q$
and the displayed volume factors after delay. For
the fixed local products this applies to the squared
norms as well as every mixed entry. In particular we
retain the AP zero-mass means of
[Moments §2](../overlap_adjoint_20261205/overlap_spectrum_moments_dec25.md)
and [Transfer §2](../overlap_adjoint_20261205/overlap_ap_transfer_dec25.md)
up to the indicated error **at that displacement**.
The resulting numerical limit matrix is the same as
at the reference. As in
[Refitted selection §2, item 3](../overlap_adjoint_20261205/KineticTransport/selection.md),
the ratio of the bare inverse coupling to the logarithm
of the side stays in the same enlarged compact positive
interval. This is the hypothesis of the local density
calculation for the shifted real law. Polar rank conventions
are retained also on the exceptional set. No derivative
of a polar decomposition at a rank loss is used. For
the short smooth gauge averages of Widths, comparison
with the **unshifted** zero-mass mean costs at most
$a^{4/5}+C_{d,\mathcal B}(1+n)^3|\lambda|$ by
[Response (3)](../overlap_adjoint_20261205/KineticTransport/response.md).
The test is held fixed in this comparison.

## 3. The mixed contact exponential

Put $d\gamma=d\nu_m/K_t$, increasing the constant
in (1) of Stop once for the complete-line evaluation.
These three estimates hold for the actual contacts,
with the norm of (1):
$$
 \begin{split}
    \|M_{ij}-\widehat M_{ij}\|_{L^2(\gamma)}
                        &\le C y^{-1/60},\\
    \big\|\,\|Z_{\rm c}\|_r\,\big\|_{L^2(\gamma)}
                        &\le C_R,\\
        \int\|Z_{\rm c}-\widehat Z\|_r\,d\gamma
                        &\le C_R y^{-1/60}.                        \tag{6}
 \end{split}
$$
Here $M_{ij}=v_i^T C^{-1}v_j$ is a mixed entry.
We check the transfer of
[Contacts §§1–3](../overlap_adjoint_20261205/overlap_spectrum_contacts_dec25.md)
and [AP Measured §2](../overlap_adjoint_20261205/overlap_ap_measured_dec25.md).

1. $\nu_m$ is invariant under simultaneous gauge rotations.
   The two endpoints of each chiral line transform together.
   In particular the sum over output line subsets is invariant
   since it expands the exponential of the signed pair summed
   over colors. Individual seam factors have modulus one
   and square to one on pairs. The cancellations at all
   intermediate roots use precisely the AP lifts. The long
   traversal estimate needed on the full history is
   Sites §4 on this **linear** evaluation. Thus the
   path and ray second-moment calculations of Contacts
   §§1–2 with the same widths and run counts apply in
   $\gamma$, including its small rotating-root estimate.
   Use (5) and the AP evaluation for the local products.
   This proves the first line with the identical table.
2. On an orbit under site rotations the growing tree
   counting norm has the $L^q$ bound $C\sqrt q$ of
   [Joint (4)–(6)](../overlap_adjoint_20261205/overlap_division_joint_dec24.md)
   for $q\ge2$. The common births have the pointwise
   bound there with the second square budget.
   In the direct-sum skew representation, a coefficient
   on $b$ tags has the product bound on the column norms
   by the determinant inequality. Use Hölder at $2b$
   or $4b$ for the rotation norms of that product.
   On the invariant event of bounded local square sums
   in Contacts §3 all local columns have fixed counting
   norm. Thus the resulting orbit bounds are at most
   $[C\sqrt{1+b}]^b$ there. On the complement they
   are at most $[C(\sqrt y+\sqrt{1+b})]^b$ by the
   pointwise local envelopes. Its $\nu_m$ measure
   is at most $C a^{5/2}$ by (5) on the finitely many
   local norms and the bounded reference means, taking
   a fixed sufficiently large threshold. Sum with
   $(2R)^b/b!$. The good bound sums to $C_R$ and
   the crude bound to $C_R e^{C_R\sqrt y}$, also
   at twice the radii. Since
   $a^{5/4}e^{C_R\sqrt y}\to0$, Minkowski proves
   the second line of (6). This bound retains the
   whole exponential, before taking its second moment.
3. For the difference on the good event split off the
   identical tree and birth block. Its absolute series
   has bounded rotation $L^4$ norm by the same argument.
   Every pair of each remaining exponent has at most
   one tree row. Its $L^q$ bound on an orbit is
   $C\sqrt q$. Thus the exponential of the sum of
   the two additional absolute exponent norms has
   bounded $L^4$ norm by the series
   $\sum_{b\ge0}(C_R\sqrt{1+b})^b/b!$. Interpolate
   between the two exponents, summing the changed
   entries by their pair radii. Apply Hölder with
   $4,4,2$ and the first line of (6). The bad event
   is covered by the crude bound for $Z_{\rm c}$
   and the same or better estimate for $\widehat Z$
   since its additional connectors are bounded.
   This proves the last line.

For the first line of (3) use [Rows (1)](rows.md)
on every nonempty centered list. At fixed background
remove the unitary output rotation before applying
Joint (5). Dependence on site rotations has degree
at most the number of path slots, because local
slots are singlets and the mass pairs are invariant.
Thus the $L^2$ orbit price relative to $L^1$ is at
most exponential in that degree. The dilation by
$\sqrt{1-m}$ only decreases each homogeneous norm.
Use Cauchy–Schwarz on the orbit with the crude
contact bound of item 2. A coefficient of the
ordinary contact difference gains $a$ by singling
out one $a V C^{-1}V^T$ pair, with its at most
$b^2$ choices absorbed in $C^b$. Apply the empty
bound of Stop (3) to that difference. The total
of the nonempty contributions before the crude
contact price is bounded by
$$
     \sum_{k\ge1}
       \frac{(C_R a^\varepsilon)^k(1+k)^{9k/10}}{k!}
                                  \le C_R a^\varepsilon.
$$
Indeed the series at $a=1$ converges by the factorial
bound. The prices $e^{C'V_t}K_t e^{C_R\sqrt y}$
are absorbed with $a^{\varepsilon/2}$ left.
Use $\|T^{\rm ph}\|\le P_{m,t}(\varnothing)$
and the last line of (6) for the second line of (3).
The total fixed volume price is at most $y^{1/1000}$
and $1/60-1/1000>1/100$.

## 4. An equation incident on the whole output

Let $e=FC^{-1}B^T$ for a single chiral row. We need
the following product estimate at arbitrary fixed
total radii:
$$
   [\,\|Z_{\rm c}\|_r\|(e\zeta)T^{\rm ph}\|\,]_m
                 \le K_t P(a^{9/10}+\sqrt\rho).                   \tag{7}
$$
For paths use [Mixed paths §§1–2](../overlap_adjoint_20261205/overlap_mixed_paths_dec25.md)
with $d\nu_m$ in place of the massless norm measure.
At a site the column of $B$ has absolute sum at most
$C_d a^{12/5}$ by Moving (1). The close part of
the integrated squared norm at a single root costs
$K_t C_d a^{-1+24/5}D_*^4$ by the counting weights.
For the far part the longer path has a single-use
stretch away from both column windows. These
windows are fixed under changes of its selected
links, since the later history is conditioned.
Use the complete-line evaluation with zero word
slots in the segment argument of Sites §4 and
$\lceil400\log(1/a)/\log y\rceil$ segments.
The result costs $K_t C_d a^{-1+24/5}a^8(d/a)^4$.
The root rotations and logarithmic width count
then give $\int\|e\|^2d\nu_m\le C_d a^{17/5}$.
Cauchy–Schwarz and (6) give (7) for these rows.

For local rows of chirality $\sigma$ put
$e'=\bar e J_{\rm spin}$ and
$$
 L_e=\langle\xi_t,\sigma(e\zeta)(e'\zeta)T^m_t\rangle .
$$
This is nonnegative by Source (6). The raw adjoints
of §2 occur in reverse order with the mass exponential
to their right, as in Local §2. Use (4) with
$w_0'=a^{3/2}$, $\gamma=3/5$. The stopped price
of two singles or a double is at most $K_t P a^{9/5}$.
One adjoint cannot give a scalar by parity and the
two at zero mass have charge two modulo four, so a
scalar uses $D_2^+$. Including the full volume at
every step its sum is bounded by
$$
       C_d P\sum_{r\ge1}(a l^r)^{-4}
                      \rho a l^r a^3 l^{6r/5}
          = C_d P\rho\sum_{r\ge1}l^{-9r/5}.
$$
This proves $[L_e]_m\le K_t P(a^{9/5}+\rho)$ with
the common vacuum division. Use Source (6) **before**
taking out any contact factor. It gives
$$
  [\,\|Z_{\rm c}\|_r\|(e\zeta)T^{\rm ph}\|\,]_m^2
       \le \left(\int\|Z_{\rm c}\|_r^2\,d\nu_m\right)[L_e]_m .
$$
Now (6) proves (7). This order of estimation matters.
The crude price $e^{C_R\sqrt y}$ times $\sqrt\rho$
need not vanish.

## 5. The full restoration

Use [AP Raw (3)–(6)](../overlap_adjoint_20261205/overlap_ap_raw_dec25.md).
Each equation form in (2), summed at its radii as
an exterior multiplication operator, costs at most
$E$. The other two forms together cost at most $aE$.
Every term uses an output slot. With $b=12V_t$
the whole exponential costs at most $(1+2E)^{b+1}$.
This is still a cost of type $E$ since
$b=O_d(\sqrt{\log y})$ and the defining bound on
$\log E$ holds with arbitrarily small positive powers
of the depth. The terms with either of the last two
forms cost at most $a E$ after this enlargement.

Apply the exponential minus one first to
$\mathcal Y^m_t-Z_{\rm c}T^{\rm ph}$. The first
line of (3) pays its full price. On $Z_{\rm c}T^{\rm ph}$
the terms with either of the last two forms cost
at most $a E K_t C_R$ by (6). In the remaining terms
move the last equation row next to $T^{\rm ph}$,
retaining all exterior signs. The cost of these
terms is at most $C_R E K_t P(a^{9/10}+\sqrt\rho)$
by (7). Selecting that equation uses
$1/k!\le1/(k-1)!$ and the total equation radius,
independently of external degree. At fixed plateau
$E K_t P \rho^{1/6}\to0$ and $E a^{\varepsilon/4}\to0$.
This proves the third line of (3), including the
allowance for $e^{C'V_t}$. The proof works on each
prescribed subset of restorations, and use at twice
the radii gives $2^{-k}$ tails on degrees at least
$k$. No mixed or birth coefficient has been discarded
because two sites or two observations coincide.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

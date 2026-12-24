# A quantitative physical step and its next input

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C15.
Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Input main
**0f9834ae9be77de7cd29a3cc454da17e435f664d**.
Use [the test and measure](overlap_full_activities_target_dec24.md)
and the proofs through **5ad1ace928eb67ccc6d2a6ecbe0249ce27bc95b0**.

## 1. One theorem

Take the original single adjoint Majorana field, all independent
left tags, probability Haar, full smooth collar and thermal spin
cut of target §2. Use its periods and coupling with the same
allowed $0<\xi<1$ of [the Ward prescription](fixed_distance_ward_volume.md).
Fix the real derivative order $k\ge4$. For all sufficiently
large refinement exponents $j$, every $i\ge j$ and $0\le m\le1$,
the following assertions hold simultaneously.

1. The exact image at spacing $3a$ has the form
   [domain (2)](overlap_full_activities_domain_dec24.md) on the
   entire product of compact links. It satisfies the hypotheses
   for the next exact integration, including at $m=0$.
   That integration on the image gives the actual density at
   $9a$ with the second line of bounds below. No inverses of
   these image densities are required.
2. Retain every coefficient in all the fields and original tags.
   Include additional marks obeying [sources (1)](overlap_full_activities_sources_dec24.md)
   at either input. In particular use the physical powers,
   current and subtraction in (2)–(3) there. The gauge and
   axial laws are (4)–(5) there, including all intermediate
   and coincident insertions.
3. Use the 68 actual parameter readings and the exact
   complementary interaction of
   [operators (1)](overlap_full_activities_operators_dec24.md)
   on each output. Their reassembled form, including the part
   outside the identity patch, has the next-input bounds
   below. The kinetic estimate [mass (1)](overlap_full_activities_mass_dec24.md)
   and every-degree estimate [jets (3)–(4)](overlap_full_activities_jets_dec24.md)
   hold at these same parameters. Set the additional marks
   of item 2 to zero for the expansion in $t=\beta^{-1/2}$.
   Keep all original fine tags in jets (3). Extract the
   68 source-free readings at zero tags. Extra marks require
   only the ordered gauge derivatives of sources (1), with
   no assumption of differentiability in $t$.
4. For the unintegrated physical marginal the absolute profile
   comparison is [profiles (1)–(3)](overlap_full_activities_profiles_dec24.md),
   including exact zero mass. Its denominator is the integral
   of the original scalar of that marginal. Keep the undivided
   density and this scalar together. The stated dual test after
   integration in final vacuum units has the mass and profile
   domains in profiles §3.

In detail, take $M=4096(1+240(4\cdot144)^2)$ from
[reserve (2)](overlap_full_activities_reserve_dec24.md).
Fix $J,P,\beta$ by [scales (1)–(5)](overlap_full_activities_scales_dec24.md),
first fixing $J$ by its terminating polynomial versus geometric
test with $P=P_*(J)$. Use the actual lower bounds on $\beta$
and periods, including for the fixed widths in profiles (1).
For the $t$ estimate alone apply the same construction at
$j_0=12$ in regular §1, with auxiliary order $\max(k,64)$.
Use the larger lower thresholds in both constructions and
decrease the radii and support weight of the jet estimate
to their common positive minima. The densities agree by
the exact integration identities. This requires no extra
derivatives of the additional marks. All the thresholds
hold on the entire tail since the periods are at least $1/a$. Use $P^{128}$ on the incoming field
and $P^{-240}$ per original tag at every stage.
For spacing $ab$ let $d_b$ be the permanent coefficient,
$R$ the face threshold in units of $\beta^{-1/2}$,
$r'$ the field radius and $\Delta'$ the deletion price.
$$
 \begin{array}{c|cccccc}
 b&d_b&R&r'&s_{\rm out}&u&\Delta'\\ \hline
 3&1/(40M)&P^{100}&P^{60}&P^{-4}&P^{-30}&P^{24}\\
 9&1/(800M^2)&P^8&2&P^{-8}&P^{-12}&0
 \end{array}
$$
At each line take $\rho'_0$ at equality in
[integral (6)](overlap_full_activities_integral_dec24.md),
with first input one and then the actual preceding
$\rho'_0$. The output labels satisfy
$$
 \sup_x\sum_{\substack{X\ni x\\\mathrm{labels}}}
  e^{(s_{\rm out}+u)|X|+\Delta'|D(X)|}
        \|z_X\|_{r',\,P^{-240},\,\rho'_0/\sqrt\beta}
                             \le u/4 .                              \tag{1}
$$
Use the extra marked radii in sources §1 when present.
At $9a$ this statement is before any optional additional
endpoint multiplication there.

## 2. Verification at the interface

Start with $v=6(\beta+\log w(1))$, $d=1/2$,
$W=0$, $A=D_m$ and the original $q$. The exact
first transformation at fixed outgoing links uses the
$80$ independent frames and $240$ hard links per cell.
In [center (1)–(5)](overlap_full_activities_center_dec24.md)
the flags separate the hard shift from large prescribed
faces. For each term of the partition keep the residual
of that very shift. Use the complete determinant and
Gaussian normalization of [weights (1)–(3)](overlap_full_activities_weights_dec24.md).
In particular with $p$ the one-three-vector probability,
at **each** line
$$
 \begin{aligned}
 v_{\rm out}&=81v-6\log3+
            240\log[(2\pi/\beta)^{3/2}J(0)p],\\
 W_{\rm out}&=\log\det T_J+W(R(V))
                         +\log\operatorname{Pf}(CL)(R(V)).
 \end{aligned}
$$
Here $J(0)$ is the Haar density in reserve (1) and $R(V)$
is the zero-hard reference in weights §1.
The determinants use their stated smooth extensions.
Their actual differences are included in the labels.
No extensive scalar is absorbed into a comparison inequality.

The new positive quadratic list consists of reserve (8)
and the additional half in center §1 on independent
imaginary face coordinates. Each coefficient is a
finite-range smooth function with all required derivatives.
The permanent term in the table uses the full chord.
Only listed positive terms can be removed.
For rough sites, [rough (2)](overlap_full_activities_rough_dec24.md)
and integral (2) bound the actual retained contributions,
with their finite incident interactions. Unions sharing
a dependence are integrated only once by
[join §§1–3](overlap_full_activities_join_dec24.md).
The scalar $W_{\rm out}$ and reference matrix have the
fixed radii of weights §1 and [lift §§2–4](overlap_full_activities_lift_dec24.md),
independently of the thresholds. Lift (6) adds a
diagonal correction to the kinetic reference on rough
arrays and cancels it in the same density. The first
lift on the original collar has real part at least
$1/156$. The next lift on all compact tuples has real
part at least $1/336$. Neither bound requires that the
original massless Pfaffian be nonzero.

The first line of (1) follows by the primitive sum
and the rooted tree majorant of scales §2. Its
positive-term price covers $P^{17}+P^3(1+2^2)$ per
incoming deletion at the second step. The full gauge
radii are the exact inputs of integral §4. The earlier
face threshold dominates $2P\cdot P^8$, and the
projected exponent is bounded by $P(P^{-8}+3P^{-12})<P^{-4}$.
The inherited label bound before derivative decoration
is at most $P^{-29}/4$. Wick means and contractions cost
at most $P(2P^{-60}+P^{-120})$ in rooted sum.
New marked primitives add at most $2P^{-109}$.
The second primitive sum gives the second line of (1)
with the very same joint variables and signs by exact
Fubini. The proof of [regular §§1–3](overlap_full_activities_regular_dec24.md)
then supplies the higher unscaled operator readings cited
in §1. Those readings are measured on the true logarithm
near identity. They are not substituted as a new bare
action on large fields.

The second estimate proves admission of the **first**
output by carrying out the next integration. Its much
smaller budgets give no arbitrary-step induction.
The raw source and translated equation norms have the
distinct costs of profiles §3. In particular (1) does
not estimate the unrestricted zero-mass ordinary surplus
after integrating every retained fermion in units $Z_0$,
or the full renormalized current hierarchy. The measured
quadratic at zero bare mass has a strictly positive scalar
term of order $\beta^{-1}$ in lattice units. Interpreting
that term as the physical soft mass would ignore the
remaining interactions. These distinctions are necessary
in applying the separate C14.2, C16–C18 and B08.5 tests.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

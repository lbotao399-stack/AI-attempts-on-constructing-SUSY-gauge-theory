# Raw and centered incident terms before arbitrary retained insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use November Proposition 118.6 and Lemma 118.7
on pp. 954–955 for the order of the substitutions
and sampling. The actual adjoint calculation below
uses the undivided polynomial of Words and the
selected history of Variation.

* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Passage (9)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Local (1)](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Ordinary (1)](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Table (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Joint (1)–(4)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Insertions (2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Combined (4)](overlap_division_combined_dec25.md)
  **6fbfd53078d21ae581c696f773d0260f59936f66**.
* [Equation (1)–(3)](overlap_mixed_equation_dec25.md)
  **4a83a8df65cebcd6310bcd956844edea0a6ed042**.
* [Raw (1)–(3)](overlap_mixed_raw_dec25.md)
  **1472d13a89cda7dab7835c9006bd6b5e504d0ebb**.
* [Saturation §1](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [Products §§2, 4–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Family §1](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.

## 1. Identity at fixed links and draws

Keep $d,t$ fixed as in Table, the spacing $a=a_N$,
coupling $y=x_N$ and vacuum $\mathcal Z$ of Variation.
Keep all spin, color and site rows of the actual
column $B_t$ on the common history. In the prescribed
source order let $\xi$ be the equation sources,
$\eta$ the ordinary sources and $\zeta$ the sources
of these output rows. Use the columns of Table.
The matrix $F$ stacks the rows $a^{-1/2}v_i^T$
before $D$, the massless overlap, and $V$ stacks
the ordinary rows $v_j^T$ before the extra factor
$\sqrt a$. Let $C$ be the charge matrix. Keep
$$
                    \exp(-\xi^T F D C^{-1}F^T\xi/2)
$$
on the **combined** equation list. The matrix $N$
in the next formula denotes the actual birth matrix,
with zero on noiseless slots. In the order of Joint,
$$
 \begin{aligned}
 Z_{\rm c}&=\exp\{\xi^T M\eta+\eta^T N\eta/2\},
       &M&=\sqrt a\,F C^{-1}V^T,\\
 \mathcal Y&=Z_{\rm c}
      \exp\{a\eta^T V C^{-1}V^T\eta/2\}
      \Phi(\Psi;\sqrt a\,V^T\eta+B_t^T\zeta),\\
 \widetilde{\mathcal Y}
    &=\exp\{\xi^T F C^{-1}B_t^T\zeta
         +\sqrt a\,\eta^T V C^{-1}B_t^T\zeta
          +\zeta^T B_t C^{-1}B_t^T\zeta/2\}\mathcal Y .
 \end{aligned}                                                       \tag{1}
$$
Here $\Phi$ represents the centered exterior
coefficients of the original occupied state $\Psi$.
In the last line the three new forms are exactly
the incident terms. Inserting the stacked ordinary
rows $(\sqrt a\,V,B_t)$ vertically in Insertions (2)
gives (1). In a mixed block the two orders of the
skew form are equal after moving the odd variables.
The equation correction cancels the equation
self-pair. Only the elementary ordinary rows see
the added noise. In particular between two noisy
widths $h=3^k$, $h'=3^{k'}$ each pair of width
components uses
$$
       \sum_{\substack{1\le l\le\min(k,k')\\\mathrm{common\ births}}}
                     a3^{l-1}=\frac{a}{2}\big(\min(h,h')-1\big)
$$
times the original ordered color-spin pairing.
Mixed entries have no extra power of $a$.

These are equalities before any gauge integration.
The compulsory top form in Saturation (1) uses
$\sqrt a\,V^T\eta+B_t^T\zeta$ on the mismatched
lines. Only the complementary coefficients can
be supplied by the exponential factors there.
For each choice of the restricted slots the
factor is the determinant with the original
line signs and permutation into those slots.
Additional letter extractions are linear, so
every saturation pattern is included. No equation
or noise can supply a missing kernel argument.
All normalizations below use the original common
vacuum. We do not divide by a Pfaffian on any
component.

## 2. Error before replacing the contact matrix

Let $T=\Phi(\Psi;B_t^T\zeta)$ be the whole
unmarked output ket in these coordinates. For
a fixed list $I$ of $b$ elementary labels form
the coefficient $[\,\cdot\,]_I$ with the full
Hilbert norm on the remaining output. With
the profile bounds of Table and any fixed
$C'>0$,
$$
 \begin{split}
 \mathcal Z^{-1}\int e^{C' V_t}
    \|[\mathcal Y-Z_{\rm c}T]_I\|\,d\mu
      &\le C_{b,t,d,C'} a^{1/3000},\\
 \mathcal Z^{-1}\int e^{C' V_t}
    \|[\widetilde{\mathcal Y}-\mathcal Y]_I\|\,d\mu
      &\le C_{b,t,d,C'} a^{1/4000}.
 \end{split}                                                        \tag{2}
$$
Here $V_t$ counts the sites at $t$. At fixed $d,t$
it is independent of $N$.

For the first inequality use Ordinary (1) on
every nonempty centered list. The case with
no centered rows left after subtracting
$Z_{\rm c}T$ contains at least one extra fine
contact with factor $a$. Use Variation (1)
there. At the level of **pointwise** estimates
each tree column has counting norm bounded
by the square root of $1+\log n/\log 3$
times its budget, with $n=d/a$. This is
Cauchy–Schwarz in widths and disjointness at
one width. The fixed extras and rays have
bounded norm. The local columns cost at most
$C_d\sqrt y$. The birth form is bounded
pointwise by Joint (4). Thus at fixed degree
the additional pair factors are at most a
fixed polynomial in $1+y$. The same is true
on every sublist of $I$. Absorb that polynomial
in the difference between the powers $1/2000$
and $1/3000$ to get the first inequality.

For each $\delta>0$ use Variation (7) with
$M_{t,N}=a_t/a$, first with a smaller exponent
loss to include the counting factors above.
The two kinds of rows and the output two-form
in (1) then have the bounds
$$
 \begin{aligned}
 \|F_i C^{-1}B_t^T\|&\le C_{\delta,t,d}a^{-\delta},\\
 \|\sqrt a\,v_j^T C^{-1}B_t^T\|
 +\sum_{\substack{k,l\\\mathrm{output\ slots}}}
                 |(B_t C^{-1}B_t^T)_{kl}|
                &\le C_{\delta,t,d}a^{1-\delta}.
 \end{aligned}                                                       \tag{3}
$$
For the last sum take $(12V_t)^2$ times the
matrix norm bound. Exterior multiplication
by one row costs at most its Euclidean norm,
by rotating to one coordinate. The exponential
of the last two-form minus one costs at most
$C_{\delta,t,d}a^{1-\delta}$ for $0<\delta<1$.
Permuting odd variables only gives signs.

Write $\mathcal Y=Z_{\rm c}T+
(\mathcal Y-Z_{\rm c}T)$ before applying the
last exponential of (1). Use
$\delta=1/[24000(b+2)]$. Terms of the
difference on the parenthesized part cost at
most $C a^{1/3000-b\delta}$ by (3) and the
first inequality in (2). On $Z_{\rm c}T$,
terms containing a new ordinary or output pair
cost at most $C a^{1-(b+2)\delta}$ by Variation (1)
and (3), including $a^{-\delta}$ for the fixed
polynomial from $Z_{\rm c}$. In every remaining
term of the difference some equation row
$e=F_i C^{-1}B_t^T$ occurs. Move this row up
to $T$ with its actual sign. Passage (9) for
a path and Local (1) for a local column give
$$
       \mathcal Z^{-1}\int\|(e\zeta)T\|\,d\mu
                                  \le C_{t,d} a^{4/5}.
$$
The other factors cost at most $C a^{-b\delta}$.
All three exponents exceed $1/4000$. This proves
(2), including the empty list. Crucially this
uses the alternating product on the **entire**
ket. An estimate on an individual summand of
that product would not follow.

## 3. Consequence for an observed word

Use (2) first, then Table (3) on the leading
term alone. Since $d|\rho_t|=\|T\|d\mu/\mathcal Z$,
we obtain
$$
 \boxed{\displaystyle
   \mathcal Z^{-1}\int e^{C' V_t}
       \|[\widetilde{\mathcal Y}-\widehat Z T]_I\|\,d\mu
                             \le C_{b,t,d,C'} y^{-1/60}.}          \tag{4}
$$
In particular the power of $y$ is never paired
with a loss $a^{-\delta}$. Both (2) and (4)
hold for the centered version and the whole
choices of Raw §1. One can omit the new ordinary
and output contacts and omit any specified full
equation rows of the mixed output exponent.
Only terms of the estimates have been removed.

At any fixed levels $l\le s<t$, substitute the
actual composed columns $B_{l,t}$ with the common
draws. By composition $B_{l,t}B_t=B_l$, also
on both ends of the output contact. For several
levels keep the selected slots in their order.
Their coefficient is an alternating evaluation
with norm bounded by the product of the row
norms by the Gram inequality. Unit counts are
bounded by Variation §5. Retain the fixed field
units $a_l^{-3/2}$ when required. One may also
keep the full exterior transfer to $s$, which
is a contraction. Bounded coefficients of the
measured and auxiliary gauge arguments can
act after these estimates.

Before this substitution one can apply the
coefficient operators of Products (3), (4),
(8) and (12) at $t$ with all their single and
multiple insertion terms, including the scalar
subtractions. Use the prescribed parity order
relative to $I$ and the unmeasured slots.
In particular $X$ letters in Words extract
ordered slots of the polynomial and reorder
the remaining ones by the exterior signs.
Applying the operator to the whole raw polynomial
retains all the indicated incident terms. Applying
it to the centered choice uses exactly those
deletions. The difference is bounded by (2)
by the operator norm of Products (12) at each
fixed order, taking $C'$ sufficiently large.
This does not discard any of the local
subtractions between physical insertions.
The change from source order to field order
uses $(-1)^{k(k-1)/2}$ once for the entire
ordered list of $k$ odd external labels, as
in Products §2.

The estimate is before taking a marginal on
gauge arguments. It gives no comparison at
birth level $N$ with a multiplier growing as
$\exp(C'V_N)$. The next operation on the leading
term is to retain all the measured graph data
and integrate at the common level $t$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

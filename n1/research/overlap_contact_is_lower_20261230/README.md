# The contact terms of a `Raw` field are subtractions of dimension at most its own

[Issue 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
gap `ContactIsLower` of `n1/research/lattice_gap_dag_20261229/WANTED.md` (branch `work/lattice-gap-dag-20261229`, `70d1593b1`).
Related: [Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), D03.2.2 and D04.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), author, 30 December 2026 UTC.
**This is an AI argument on paper. It is conditional, not formalized and not yet reviewed. No grade is requested.**

## 0. Result

The notes estimate *ordered* fields: the contractions between two gluinos of one field are removed. The Lean statement uses
ordinary polynomials `Raw`. From dimension 7 on, the two differ by a function of the links that is not a number. The gap asked
whether this difference can be absorbed into the subtractions. **It can, with one change of the statement:** the subtracted
polynomials have dimension *at most* that of the field, and may carry derivatives of the profile. `Renormalization` in
`LatticeGap/Limit.lean` (`ren_dim`, `ren_bound`) allows exactly these.

The argument uses the following notes and no new estimate of the integration. They are conditional on the cited estimates of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
I read the cited sections. I did not derive them again.

| Name here | Note | Blob | Used |
|---|---|---|---|
| Fields | [all dimensions](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md) | `62a24320746e84e9a011578754baed6f9886bbbd` | §1, (3)–(5), (16) |
| Contacts | [insertions](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md) | `580320f6fd4bbbce6466c0472710532b7ed59b82` | (2) |
| Marks | [fixed marks](../overlap_adjoint_20261205/overlap_order_marks_dec26.md) | `8f15ec7cbb92f9f578b34d0b69d17cec24aed34b` | §2 |
| Step | [integration](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md) | `6733e4b85872a5f19ef58c725d7b51242c4d2bd8` | §1 |
| Columns | [columns](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) | `0af3494e8e99bbc22130965f8848da43fbe0af50` | (2)–(8), (10) |
| Products | [products](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md) | `6e9b4c707fe61b3e652d119cd70eb058fc749b41` | (3), (5)–(7), (10) |
| Limits | [limits](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md) | `6cb1cb6755310124994ad9b99596bf95b2c66336` | §§2–3 |
| Dictionary | [bare stencils](../post100_actual_physical_source34_20261230/B7/U04-actual-single-field-bare-stencil-dictionary-centered-contact-scope-dec30.md) | `fa414fc232e9f80636ab983ae061bb2ff1b5af06` | §§1, 3 |

## 1. Notation

$M_{i,s}=a_i/a_s\ge1$ for $i\le s$. Level $N$ is microscopic. $h_s$ is the slot weight and $t_s$ the unit of the links. Fix a
dimension $w$ and its parity, and use the coefficient space $\mathcal V$ of Columns §1 with top dimension $\bar w=w$: vectors
$c=(c_{w',\alpha})$ with $w'+|\alpha|\le w$. At level $N$ the lift $\mathcal D_N[c]$ is the local stencil
$$
   \mathcal D_N^o[c](f)=\sum_{w'+|\alpha|\le w}\rho_N^{|\alpha|}(\partial^\alpha f)(a_No)\;\mathsf G^o_{c_{w',\alpha}} ,
$$
where $\mathsf G_v$ is a combination of the stencils Fields (4), each with the factor $t_N^{-n}h_N^{-k}$ for $n$ clovers and $k$ slots.
Write $:\!G\!:$ for an array read with ordered letters, as in all the notes, and $\mathcal R_N[c]$ for the same stencils read as
polynomials in the ordinary gluino. This is the dictionary with `Raw`.

**What an array is.** A coefficient at each root $o$ that depends on finitely many slots and links, is gauge invariant as a tensor, and
is linear in the profile. The value at identity of the part without slots is a number and is always taken out. $\mathcal PG$ are
the readings $P_{w'}G(\ell^{[\alpha]})$, $w'+|\alpha|\le w$.

## 2. The contact array

By Contacts (2) the fine contact pairs two slots at the same site, with the constant matrix $C^{-1}$ in spin and the identity in color.
The undivided identity gives, for a word $P$ of slots with links held fixed,
$$
   P=\sum_{\text{partial matchings}}\pm\Big(\prod_{\text{pairs}}J\Big)\,:\!P_{\text{rest}}\!: ,                                       \tag{1}
$$
where $J$ of a pair is the sum over pairs of paths of its two differences that end at one site: coefficients, $C^{-1}$, and the product of
the adjoint transports along the closed loop. So
$$
   \mathcal R_N[c]=\;:\!\mathcal D_N[c]\!:+:\!A[c]\!:+\,n(c),                                                                        \tag{2}
$$
where $A[c]$ collects the matchings with at least one pair, and $n(c)$ is the value at identity of its part without slots, a number that does
not depend on the links.

**Lemma 1.** *$A[c]$ is a gauge-invariant array with the range of the stencils, linear in $c$, of the same parity, with coefficients that are
the same at all roots. In the norm of Columns, including the raw cost at the start, $\|A[c]\|\le C_j\,h_N^{-2}\,|c|$ with $j=J_N$ and $C_j$ fixed before $L(j)$
and $h$.*

*Proof.* The full word is gauge invariant for all links and $C^{-1}\otimes1$ is invariant, so each term of (1) is. The parity is
kept because slots go in pairs. A term with $i\ge1$ pairs has $k-2i$ slots. Its weight in the norm is $h_N^{k-2i}$ and the stencil has
$h_N^{-k}$, so the cost has the factor $h_N^{-2i}$. On good arguments each clover costs $C_jt_N$ and is paid by its $t_N^{-1}$. A loop is a
product of transports: its norm is one and each normalized link derivative costs $C_jt_N$, as for the transports in Marks §2. The number
of paths and the moments of the displacement are bounded, since the range is. On a failed argument the value is at most
$C_jt_N^{-n}h_N^{-2i}$, the same power as for the stencil, on the same bounded set of sites. $\square$

$h$ is large. Step §1 has $b_L/h(j)^2\le L^{-j-3}$, so **the contact is small** in these units, and $h_N\to\infty$ since $J_N\to\infty$.
But the array $A[c]$ has readings in dimensions below $w$, and these grow along the flow. They have to be subtracted.

**The first case** is $P=\sum_a(\nabla_\mu\nabla_\nu X_\alpha)_a(\nabla_\nu\nabla_\mu X_\beta)_a$, dimension 7. Here (1) has one matching and
$$
   J(U)=\frac{(C^{-1})_{\alpha\beta}}{16}\sum_{\epsilon,\epsilon'=\pm1}\operatorname{Tr}\operatorname{Ad}U_{\epsilon\epsilon'}
       =(C^{-1})_{\alpha\beta}\Big(\frac34-\frac14|F_{\mu\nu}|^2+\text{terms of dimension 6 and more}\Big),                          \tag{3}
$$
with the clover $F$. It is even under inversion at the root, so there is no term of dimension 5 or 7. The first step is the number and
the polynomial $F^2$. On the alternating links of the note on the obstruction, $F=0$ and $J$ is not $\tfrac34$. So the rest is
**not small as a function of the links**. It is small after integration, by the next two sections.

## 3. The choice of the lower terms

Let $r=r_w$ be the reference level of Products §1 and $N>r$. For a vector $c$ let $Q_N=A[c]-\mathcal D_N[z_N]$ and, downwards for $r\le s<N$,
$$
   z_s=(\mathcal P\mathcal D_s)^{-1}\mathcal PA_s,\qquad Q_s=A_s-\mathcal D_s[z_s],\qquad A_N=A[c],\quad A_s=\mathcal T_sQ_{s+1}.      \tag{4}
$$
Every $Q_s$ has zero readings. The estimate Columns (3) for zero readings holds for each array with the
properties of Lemma 1. Its proof uses that the tensor is gauge invariant, that the range is inside the short cutoff, the bounds on link derivatives through
the order $R$ on good arguments, and the raw cost on failed ones. It does not use that the array is a stencil. With the $L^4$ children
one step costs $C_jL^{4-(w+1)}$. The choice of $L(j)$ before Columns (10) makes $C_j\le L^{\epsilon}$ at all but finitely many levels. So for each $\epsilon>0$
$$
   |Q_s|+|z_s|\le C_\epsilon\,C_{J_N}h_N^{-2}\,M_{s,N}^{\,3-w+\epsilon}\,|c| .                                                       \tag{5}
$$
With the ordered inverses $\mathcal L_{s,i}$ of Columns (7), $\|\mathcal L_{s,i}\|\le C_\epsilon M_{i,s}^{w-4+\epsilon}$ by (8) there. Put
$$
   B_Nc=\sum_{r\le i\le N}\mathcal L_{N,i}z_i ,\qquad
   |B_Nc|\le C_\epsilon C_{J_N}h_N^{-2}|c|\sum_{i}M_{i,N}^{-1+2\epsilon}\le C'_\epsilon\,C_{J_N}h_N^{-2}\,|c| .                         \tag{6}
$$
The last number tends to zero, because $h(j)^2\ge L(j)^{j+3}$ and $L(j)$ is chosen after $C_j$. So for $N\ge N_0$, uniformly in the period, $\|B_N\|\le\frac12$ and
$$
   c'=(1+B_N)^{-1}c,\qquad |c'-c|\le2\|B_N\|\,|c|                                                                                   \tag{7}
$$
exists. It is linear in $c$, the same at all roots, and commutes with the signed permutations about a root, as all maps in (4) do.

**Proposition 2.** *Let $\rho=A[c']-\mathcal D_N[B_Nc']$. Then*
$$
   \mathcal R_N[c']=\;:\!\mathcal D_N[c]\!:+\,n(c')\,+:\!\rho\!: ,                                                                  \tag{8}
$$
*and the arrays of $\rho$ at the levels $s\ge r$ are $G_s=Q_s+\mathcal D_s[v_s]$, with $v_s=-\sum_{r\le i<s}\mathcal L_{s,i}z_i$, all built from $c'$. If
$|c|\le C_\epsilon M_{0,N}^{w-4+\epsilon}$ for each $\epsilon>0$, then for $0<\epsilon\le\frac1{10}$*
$$
   |G_s|\le C_\epsilon\,M_{0,N}^{-\epsilon}\,M_{0,s}^{\,w-4+3\epsilon}\qquad(0\le s\le N).                                            \tag{9}
$$

*Proof.* By (2) $\mathcal R_N[c']=:\!\mathcal D_N[c']+A[c']\!:+n(c')$, and $c'=c-B_Nc'$. This is (8). At level $N$ the array of $\rho$
is $Q_N+\mathcal D_N[z_N-B_Nc']=Q_N+\mathcal D_N[v_N]$. By Columns (6), $\mathcal T_s\mathcal D_{s+1}[v]=\mathcal D_s[L^4\mathcal M_sv]$, and by (7) there
$z_s+L^4\mathcal M_sv_{s+1}=z_s-z_s-\sum_{i<s}\mathcal L_{s,i}z_i=v_s$. So the formula goes down one level, and $v_r=0$. By (5), with $M_{i,N}=M_{i,s}M_{s,N}$,
$$
  |v_s|\le C_\epsilon h_N^{-2}C_{J_N}|c'|\,M_{s,N}^{3-w+\epsilon}\sum_{i<s}M_{i,s}^{-1+2\epsilon} .
$$
Hence $|G_s|\le C_\epsilon M_{0,N}^{w-4+2\epsilon}M_{s,N}^{3-w+1/20}=C_\epsilon M_{0,s}^{w-4+2\epsilon}M_{s,N}^{-19/20+2\epsilon}$. The endpoint constants of the lifts are part of $\epsilon$, by
Columns §4. Since $-\frac{19}{20}+2\epsilon\le-\epsilon$ and $M_{s,N}=M_{0,N}/M_{0,s}$, this is (9). Below $r$ there are finitely many fixed steps. $\square$

The condition on $|c|$ holds for the renormalized field: there $c=a_r^4\mathcal L_{N,r}v$ by Products (3), and Columns (8) is the bound. It
also holds for one stencil of dimension $w$ in physical units, where $|c|=a_N^{4-w}t_N^nh_N^k$ up to a constant.

**In terms of the gap.** Take one stencil $P$ of dimension $w$, with $c$ its vector, and apply the construction to $A[c]$ instead of $A[c']$. The result is
$$
  P=:\!P\!:+\sum_{w'+|\alpha|\le w}b_{w',\alpha}\,(\partial^\alpha f):\!Q_{w',\alpha}\!:+\,b_0+:\!\rho\!:,\qquad
  |b_{w',\alpha}|\le C_\epsilon\,a_N^{-(w-w'-|\alpha|)-\epsilon},                                                                 \tag{10}
$$
with numbers $b$ that do not depend on the links. Here $Q_{w',\alpha}$ is in physical units, and the bound follows from (6) as in the Dictionary §1: the coefficient
is $a_N^{w'-4}\rho_N^{|\alpha|}$ times a component of $B_Nc$. The same proof works for every gauge-invariant `Raw` polynomial, also if it has zero leading reading.

**Why not strictly lower.** In (4) the terms with $i<N$ have readings in every allowed type, also of dimension $w$ itself. They are smaller than the
field by $h_N^{-2}$, but nothing sets them to zero. Without them the array would have a nonzero reading at $r$, and (9) would fail there.

## 4. Words

Take labels in the cells as in Limits §3, with separated supports, one label in each group. Let $\Phi_i$ be the renormalized fields of
the notes, with their scalars $W$ subtracted. Let $c_i$ be their vectors at level $N$ and
$$
   \Phi_i^{\rm raw}(f)=\mathcal R_N[c_i'](f)-n(c_i')(f)-(\text{all scalars of }\Phi_i\text{ and of }\rho_i).                            \tag{11}
$$
Then $\Phi_i^{\rm raw}=\Phi_i+\rho_i$, where $\rho_i$ has its scalars subtracted. The subtracted number is linear in $f$ and does not depend on the links.

**Theorem 3.** *Under the hypotheses of Limits §3 there are $\eta_N=M_{0,N}^{-\epsilon}$ with some $\epsilon>0$ and a $K$ independent of the period, the cutoff and the
number of cells, such that for each selected period and $N\ge N_0(d)$*
$$
  \Big|\int\Big(\prod_i\Phi_i^{\rm raw}-\prod_i\Phi_i\Big)\Big|\le\eta_N\,e^{u}K^{\#\rm cells},\qquad
  \Big|\int\prod_i\Phi_i^{\rm raw}\Big|\le e^{u}K^{\#\rm cells}.                                                                    \tag{12}
$$
*Here $\int$ is the undivided integral and $e^u$ the common scalar factor of the notes. So the words of $\Phi^{\rm raw}$ and of $\Phi$ have the same cutoff limits at each fixed period.*

*Proof.* For $N\ge N_0$ the stencils of different labels are disjoint. The fine contact is at one site, so a product of `Raw` fields is the product of their
expansions (2), and no contact between labels is lost. Expand $\prod(\Phi_i+\rho_i)$. There are at most $2^{k\#\rm cells}$ terms with at most $k$ labels per cell. In each term regard $\eta_N^{-1}\rho_i$ as one
more label. By (9) with $3\epsilon\le\delta=1/(40p)$, $p=1$, its arrays obey the bound that Limits (2)–(3) uses for one label, since $w-4+3\epsilon\le\kappa_*-2\delta$. Its raw cost at failed sites is
that of Lemma 1, with one occurrence per label at a site. All its scalars are subtracted. Those below the observation level enter with the bound of
Products (12), which follows from (9) and one step. The sets with labels of more than one group have no starting term, so the recursion
Products (5) and Limits (4) see only the arrays just bounded. Nothing else about a label is used in Limits §3 up to (6). So each term is at most
$e^uK_0^{\#\rm cells}$ times $\eta_N$ to the number of its $\rho$. Sum and put $K=2^kK_0$. The last sentence follows with the lower bound of the vacuum at a fixed period. $\square$

**Own mean values.** `Renormalization.field` subtracts the mean of the smeared polynomial, not the number in (11). The two differ by the mean of $\Phi_i^{\rm raw}$, which is that of $\Phi_i$ plus
$O_d(\eta_N)$. For the first part see the [note on mean values](../post100_actual_physical_source46_20261230/U13/U04-actual-finite-cutoff-mean-center-all-weight-filled-transfer-per-period-dec30.md).

**As a map.** Set $\mathtt{ren}_N(V)[\alpha,\cdot]=a_N^{w'-4}\rho_N^{|\alpha|}$ times the `Raw` polynomial of $c'_{w',\alpha}$, for $c=a_r^4\mathcal L_{N,r}v$, and zero for $N<N_0$. It is linear in $V$. The
polynomials are gauge invariant of dimension $w'\le w-|\alpha|$, which is `ren_dim`. Since $|c'|\le2|c|$, `ren_bound` holds by the same computation as for $c$ in
the Dictionary §1.

## 5. The small positive mass

Here $m=a_N\varrho$ is the residual mass of the [D01 packet](../mass_gap_d01_common_residual_trajectory_20261229/products.md), blob `66517c580bb313e7e39b2dd7e772f139223d7f7b`, called Mixed below. $E_N$ is its loss, smaller than
every power of $a_N^{-1}$ and of $\varrho^{-1}$.

*The contact.* By (1) of its [source note](../mass_gap_d01_vanishing_sea_mass_20261229/source.md), blob `74fb77bf805a2f4a52abec18c636b0a808baaa30`, the contact is still $C^{-1}$, and each ordered letter gets the factor
$\sqrt{1-m}$. Give the coefficient of a polynomial with $k$ letters the factor $(1-m)^{-k/2}$. Then (2) holds with $J/(1-m)$ in the place of $J$, and §3 is unchanged. The mass now acts only through the
factor $U_{a\varrho}$ on the ket.

**Proposition 4.** *Assume the estimates Mixed (1)–(3). For one field, let $p_I$ be the finite order in Mixed §1. There are vectors $c'^{(p)}$, $0\le p<p_I$, with top dimension $w-p$ and $c'^{(0)}=c'$, such that*
$$
  \mathcal R_N\Big[\sum_{p<p_I}\varrho^{\,p}c'^{(p)}\Big]=(\text{the ordered field with the subtractions of Mixed at mass }m)+\text{number}+:\!\rho_m\!:,
$$
*and the array of $\rho_m$ of mass degree $p$ at level $s$ is at most $E_NM_{0,N}^{-\epsilon}\varrho^{\,p}M_{0,s}^{\,w-p-4+4\epsilon}$ for some $\epsilon>0$.*

*Proof.* Induct on $p$. For $p=0$ this is (8) and (9). Suppose the degrees below $p$ are done. The array of degree $p$ is forced, by the rooted step of Mixed §2, by arrays of the rest of lower degree, each with one input of the rest and otherwise pure
mass inputs (1) there. So the forcing has the bound in the claim. Solve Products (4) with top dimension $w-p$ and no reading at $r$. This gives a bounded solution and an ordered local term $\mathcal D_N[v]$ at the start, with
$|v|\le E_NM_{0,N}^{-\epsilon}M_{0,N}^{w-p-4+4\epsilon}$. Subtract it, together with the ordered subtraction of Mixed of the same degree if it is not yet included. By (7) and (8) an ordered local term is $\mathcal R_N$ of a vector of the same size, up to a
number and a rest that starts at degree $p$. That rest obeys (9) in degree $p$ and is an input for the degrees above $p$ only. From $p_I$ on there is no reading, and the tail argument Mixed §3 is linear in the external label, so it keeps the
factor $M_{0,N}^{-\epsilon}$. $\square$

Since $E_NM_{0,N}^{-\epsilon}\to0$, at a fixed period the words of these `Raw` fields at mass $m$ have the same limits as the ordered ones, and by Mixed (4) the same as at mass zero. This is what `MassComparison` asks of the contact terms. It is conditional on the D01 packet. I read Mixed §§1–4 and
did not check its inputs.

## 6. What this gives and what it does not

* `ContactIsLower`, in the form (10) and (12), for all dimensions, for the massless antiperiodic torus. In WANTED this removes the special restriction on dimension 7 and more for the leaves about the
  massless fields of the notes, first `FilledCells`. Those leaves stay **conditional** on the November estimates and are **not formalized**.
* The same at the residual mass, §5, conditional also on #1628.
* Not checked: the small periodic torus (`PeriodicBound`, `PeriodicLimits`, `NullInP`, `PlusCarried`). The argument applies there if the maps of that flow satisfy Columns (3), (5), (8). I did not verify this.
* `Prescriptions` still needs its definition in Lean. With $\Phi^{\rm raw}$ its fields equal the ordered ones up to a field that is zero in the limit.
* WANTED also says that the estimates on marked arrays have not been read for orders above five. That sentence is from the note of 25 December. [Marks](../overlap_adjoint_20261205/overlap_order_marks_dec26.md) Propositions 1–2 and Columns state them for each
  fixed order. They have a recorded review inside the author's family.
* The constants depend on the label. No gate is completed and no score changes.

## 7. Check

    python3 -I -B check_contact_is_lower.py

[The script](check_contact_is_lower.py) needs NumPy and takes a few seconds. It passes 4,976 tests in four parts.

* **A.** Exact algebra with anticommuting letters, up to eight slots: the two expansions are inverse to each other, ordinary letters anticommute, and slots drop in pairs.
* **B.** Formula (3) on random SU(2) links from the explicit paths, also in symmetrized form, with gauge invariance and inversion. On smooth potentials the rest after $\frac34-\frac14|F|^2$ has order six. For dimension
  at most five the contact is a number. On the alternating links the clover vanishes and $J\ne\frac34$.
* **C.** Section 3 in a rational model with five coefficients of dimensions 3 to 7 and three other coordinates, $L=27$, up to seven levels. The model takes the sizes in Columns (3), (5) as input. The rest has zero readings at the end and
  gains one power per level. If only the readings at the start are removed, the lowest dimension grows back.
* **D.** The exponents in (9), in the sums and in Theorem 3.

It does not test Lemma 1's bound, the estimates of the notes, Theorem 3 or §5. Twelve deliberate errors were put into the script. Eleven were
caught. The twelfth reverses the order of the differences in both slots, which leaves (3) unchanged.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.

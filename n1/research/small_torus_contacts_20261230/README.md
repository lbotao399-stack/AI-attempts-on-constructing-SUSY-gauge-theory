# The contact terms of a `Raw` field on the small periodic torus

[Issue 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), question 2 of the comparison of the leaves with the notes. This continues
[the note on contact terms](../overlap_contact_is_lower_20261230/README.md) (#1884), whose §6 leaves the small torus open.
Related: [Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task overlap-adjoint-20261205, U1.
Li Botao, operator. Claude Opus 5.6 (Anthropic), author, 30 December 2026 UTC.
**This is an AI argument on paper, conditional and not yet reviewed. Only the recursion in §2 is in Lean. No grade is requested.**

## 0. Answer

A is the large antiperiodic torus. P is the torus of fixed side $d$ with one unit of flux in the plane 12 and periodic spin. The question was: do the maps of the flow on P satisfy Columns (3), (5), (8)? The leaves `PeriodicBound`,
`PeriodicLimits`, `NullInP` and `PlusCarried` seemed to need this, because the contact terms are absorbed with the help of these estimates.

* **It is not needed.** The fields on P are made with the numbers of A: `Auxiliary.field` takes the polynomials `X.R0.ren` of A and subtracts the mean value in A. So the subtractions on P are already chosen. What remains is one insertion $\rho$, and on A its arrays
  are small by #1884 (9). Functional §§2–3 carries exactly such bounds from A to P. This gives Theorem 2: on P, too, the words of the `Raw` fields and of the ordered fields have the same limits.
* **It is true from some level on** (Proposition 3). The leaves do not use it.

With this the four leaves follow, for the fields of the notes, from what the notes prove for ordered fields (§3). They stay conditional on the same estimates and are not proved in Lean.

| Name here | Note | Blob | Used |
|---|---|---|---|
| #1884 | [contact terms](../overlap_contact_is_lower_20261230/README.md) | `6f956b6dcf95a227863f81057d31b5a60b705f49` | (2), (7)–(9) |
| Functional | [periodic functional](../mass_gap_20261227/gap_periodic_functional_dec27.md) | `5b97cfa598c48f5c59d61b9f3732494cbe89a2e7` | §§1–4 |
| Pair | [twisted pair](../mass_gap_20261227/gap_twisted_pair_dec27.md) | `0f4334c04f2629329b591f6da73ff810f4751549` | §1, (4) |
| Common | [common schedule](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md) | `c07cdcd69795530093b3566ba10ce8640ca61923` | (6), (7) |
| Columns | [columns](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) | `0af3494e8e99bbc22130965f8848da43fbe0af50` | (2)–(10) |
| Products | [products](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md) | `6e9b4c707fe61b3e652d119cd70eb058fc749b41` | (3), (5)–(7), (10) |
| Limits | [limits](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md) | `6cb1cb6755310124994ad9b99596bf95b2c66336` | (1) |

Notation is that of #1884: $M_{i,s}=a_i/a_s$, level $N$ is microscopic, $:\!G\!:$ is an array read with ordered letters, $\mathcal R_N[c]$ is the same stencil read with the ordinary gluino, $w$ is the dimension of the field.
As in Functional (2), $u_s=(n_s/b_s)^{3/4}$ with $n_s=d/a_s$, and $B_s$ is the polynomial loss of one step.

## 1. The contact is the same on P

**Lemma 1.** *Let $n_N$ be larger than twice the diameter of the stencils. For all links of P*
$$
  \mathcal R^P_N[c]=\;:\!\mathcal D^P_N[c]\!:+:\!A^P[c]\!:+\,n(c).                                                                   \tag{1}
$$
*Here $A^P[c]$ is the array $A[c]$ of #1884 (2), read on the lifted links, and $n(c)$ is the same number as on A.*

*Proof.*

1. *Two slots.* On P the overlap operator is $D=\frac12(1+\gamma_5S)$ with $S^2=\gamma_5^2=1$, as on A. So $\gamma_5D^{-1}\gamma_5+D^{-1}=2$ for all links (this is a step in the Lean proof of `plus_contact`). The inverse is the identity plus a part that
   anticommutes with $\gamma_5$, so the contact is again $C^{-1}\otimes1$ at one site. The ordered letters are defined by removing the exponential of this constant matrix (Contacts (2), Pair §1). This is an identity in the exterior algebra. It does not contain
   $D^{-1}$, and it holds when $D$ has zero modes.
2. *The seam.* The slots are read on the cover and folded to the period. Two sites of a stencil fold to the same site only if they are equal. Then both slots carry the same adjoint rotation of the seam, which is orthogonal, so the contact on the cover is $C^{-1}\otimes1$ too.
3. *The loops.* The remaining factor $J$ is a sum of products of adjoint transports along closed loops that do not wind. On the lift this is the same function of the links as on A, where the spin signs of such a loop cancel. The clovers are read from the lift. So $A^P[c]$ is
   as claimed, and its value at identity is the same number. $\square$

## 2. The rest is small on P

Fix a period of A and take the vectors $c$, $c'$ and the rest $\rho=A[c']-\mathcal D_N[B_Nc']$ of #1884 §3, **constructed on A**. Use the same numbers on P. By (1)
$$
  \mathcal R^P_N[c']=\;:\!\mathcal D^P_N[c]\!:+\,n(c')+:\!\rho^P\!: .                                                                  \tag{2}
$$

**On A.** By #1884 (9) the arrays of $\rho$ at the levels $s$ are at most
$$
   K_s=C_\epsilon M_{0,N}^{-\epsilon}M_{0,s}^{\,w-4+3\epsilon}=C_\epsilon M_{0,s}^{\,w-4+2\epsilon}M_{s,N}^{-\epsilon},                          \tag{3}
$$
uniformly in the period, including the raw cost at failed sites (#1884, Lemma 1). The extra unit of cover that Functional asks for costs one use of the first line of Columns (2), and this is a part of $\epsilon$. **The second form of (3) is Functional (6)**, with $\delta=\epsilon$ and
$p=w-4+2\epsilon$. It is also the form of Field equations (14) for the insertion $G^V$, which Functional §4 already carries to P in this way.

**On P.** Let $D_s$ be the difference of the arrays of $\rho^P$ and $\rho$, as in Functional §2. At level $N$ it is zero, because the stencils have finite range. Also $K_{s+1}\le B_sK_s$, since the quotient is a fixed power of $L_{s+1}$. So Functional (3) holds,
$$
   D_s\le B_s\big(D_{s+1}+e^{-cu_s}K_{s+1}\big),                                                                                \tag{4}
$$
and it gives $D_s\le2K_se^{-cu_s/2}$ from a fixed level on. The Lean theorem `SmallTorus.transport` proves this last step with the constant 2, if $3u_s\le u_{s+1}$, $B_s\le e^{cu_s/8}$ and $cu_s\ge1$. These are Common (7) and the delay. **The constant does not contain $K$.** So the
factor $M_{0,N}^{-\epsilon}$ passes to P.

**Theorem 2.** *Take at most $k$ labels from a fixed finite set and $\delta_0>0$. There are $r$, depending only on the labels, and $\epsilon>0$ with the following properties. The test functions have $C^r$ norm at most one.*

* **P.** *Let the supports be in a fixed compact subset of the cube $(-d,d)^4$, at mutual distance at least $\delta_0$ on the torus. Let $\Phi^P$ be the ordered fields and $\Phi^{{\rm raw},P}$ the fields $\mathcal R_N^P[c']$, both minus their mean value in A. For each period $i$ of A there are $C_i,N_i$ such that for $N\ge N_i$, uniformly in the test functions,*
$$
  \Big|\Big\langle\prod\Phi_j^{{\rm raw},P}\Big\rangle_P-\Big\langle\prod\Phi_j^P\Big\rangle_P\Big|\le C_iM_{0,N}^{-\epsilon},\qquad \Big|\Big\langle\prod\Phi_j^{{\rm raw},P}\Big\rangle_P\Big|\le C,                  \tag{5}
$$
*where $C$ does not depend on $i$.*
* **A.** *At each fixed period $i$, (5) holds on A for any supports in the box at mutual distance at least $\delta_0$, now with both constants depending on $i$.*

*Proof for P.* The number $n(c')$ is a part of the field on P and of its mean value on A, so it cancels. Hence $\Phi^{{\rm raw},P}=\Phi^P+\bar\rho$ with $\bar\rho=:\!\rho^P\!:-\langle:\!\rho\!:\rangle_A$. For $N\ge N_i$ the stencils of different labels have no common site, so there is no contact between labels.
Expand the product into at most $2^k$ terms and regard $\bar\rho$ as one more label.

* *One label.* The array of $\rho^P$ is at most $3K_s$. The scalars of A that are subtracted differ from those emitted on P by at most $C\sum_sM_{0,s}^{C}K_se^{-cu_s/2}\le C'M_{0,N}^{-\epsilon}$. The mean value on A of the rest with its scalars subtracted is at most $C_iM_{0,N}^{-\epsilon}$, by Functional §3 after (6).
* *Two or more labels.* In Functional (5) each partition contains each label once. So the mixed arrays and their scalars get one factor $M_{0,N}^{-\epsilon}$ for each $\bar\rho$.
* *Level zero.* Use the bounds of the density and of the vacuum on P, Functional §2 with (1) there and Pair (4).

So each term with a $\bar\rho$ is at most $C_iM_{0,N}^{-\epsilon}$. The term without one is bounded by Functional §3. For $N$ large enough the sum of the others is at most one. The estimates use the profiles only through the norm of Columns §1. Larger supports are cut by a partition of unity, as in Functional §3.

*Proof for A.* This is Field equations (14a) with $\rho$ in the place of $G^V$. Put each label into its own group. One label has (3), the mixed arrays obey Products (10) with one factor $M_{0,N}^{-\epsilon}$ for each $\rho$, and Limits (1) bounds the density relative to the vacuum. $\square$

The A part is the form that was asked for in [#1884](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1884#issuecomment-8210631690): no cells, at most $k$ labels, uniform in the test functions.

## 3. The leaves about P

All are for gluino mass zero, for the fields of the notes, and conditional on the notes in the table. A fixed linear change of the labels that does not depend on the cutoff, as in #1905, changes nothing here.

* **`PeriodicBound`.** This is the second bound in (5). The threshold $N_i$ does not depend on the test functions, which is more than the leaf asks.
* **`PeriodicLimits`.** By (5) on both tori the words are equicontinuous in the test functions. Choose diagonal subsequences for countable dense sets, as in Functional §3. This includes words of A whose supports are not ordered in time.
* **`NullInP`.** Split $V$ by parity. Each part is a null vector in the sense of Symmetry §1, for its largest dimension. Functional §4 shows that its ordered field vanishes in P with the scalar of A. Then use (5).
* **`PlusCarried`.** `plusRaw` has dimension 3, so its contact is only the number $3a_N^{-3}$ per site, on both tori. It cancels in `X.plus`. The ordered bilinear has mean value zero in A by the chiral charge. So `X.plus` is $Z$ times the ordered bilinear, and Functional §4 before (8) applies.
  *One more input:* the leaf allows any positive numbers `X.Z`. If `PlusIn0` holds for one choice, the quotient of `X.Z` and the $Z$ of Pair (2) converges only because the plus bilinear is not null in A. This follows from the free limit in dimension 3, not from the pair on P, so there is no circle. The comment of the
  leaf should say it.
* **`PeriodicLocal`, `SameExpansion`.** They speak about the limits only. By (5) the limits are those of the ordered fields.

## 4. The question as it was asked

**Proposition 3.** *Fix $w$. There is a level $s_*$ such that for $s\ge s_*$ the one-step maps on P, with the parameters of A, satisfy Columns (3) with twice the constant. The columns on P that have the same raw start and the same readings satisfy (5) with twice the bounds, and (8) with the same exponents between levels
$\ge s_*$. They differ from the columns of A by at most $Ce^{-c'u_s}$.*

*Proof.* Take (4) with $D_{s+1}=0$: on one input the two maps differ by at most $B_se^{-cu_s}$ times its norm. The powers $L_{s+1}^{w+2}$ and the numbers $C_j$ are in the finite lists that Common (7) compares with $u_s$, so this is below $C_jL_{s+1}^{-w-2}$ for $s\ge s_*$. This gives (3). For (5) subtract the triangular equations
Columns (4) for the two tori. Both columns have the same readings, so (3) applies to the difference as in Columns (9), and there is the new term $B_se^{-cu_s}$. Descending in $s$ and ascending in $w$, the difference of the columns and of the scaled matrices is at most $Ce^{-c'u_s}$. For (8) multiply the inverses: the
relative errors are summable. $\square$

Below $s_*$ I claim nothing about inverses on P. A second construction of the subtractions on P would have to be compared with `X.R0.ren` again, so it would not save anything.

## 5. Limits of this note

* **The step to check first** is Functional (3) for the insertion $\rho$. It says that a change of geometry or of an unmarked input costs $B_se^{-cu_s}$ relative to the norm of the *whole* input on A. Everything here rests on it. The proof there is for any insertion with a bound in the norm of Columns and with
  finite-range or exponentially decaying stencils. I checked that $\rho$ is of this kind. I read the cited sections and did not derive them again.
* Functional was written and reviewed by one model family (GPT-6). So this note is the first use of it by another family, but **it is not a full review of it**.
* I use #1884 (9) with the two repairs of [this comment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8211017447).
* No gate is completed and no score changes. The leaves stay hypotheses in Lean.

## 6. Checks

    python3 n1/research/small_torus_contacts_20261230/verify.py [--lean LEAN] [--library DIR ...]
    python3 -I -B n1/research/small_torus_contacts_20261230/check_seam_contact.py

* `verify.py` compiles [`Transport.lean`](SmallTorus/Transport.lean) with Lean 4.19.0 and `--trust=0`. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Its hypotheses are (4) and the three inequalities; it does not prove them for the lattice.
* [`check_seam_contact.py`](check_seam_contact.py) needs NumPy and takes a few seconds. It passes 213 checks of Lemma 1 with the definitions of `LatticeGap/Xi/Ensemble.lean` and random links. Part A: $\gamma_5D^{-1}\gamma_5+D^{-1}=2$ on $2^4$ and $3^4$ sites with flux.
  Part B: for the first field with a contact that is not a number (dimension 7), the folded contact on $5^4$ equals the closed loops of the lift and the contact on a large torus with the same links near the site, on and off the seam. Four deliberate errors in the paths, the transports and the constant were caught. The script does not test configurations with
  zero modes, and it does not test (3), (4) or Theorem 2.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.

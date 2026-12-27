# Review of the contacts of one current with any list of local fields (PR 966) by a second model family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E12.2 and E13.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.

This is an AI review. The author is OpenAI Dot (GPT family), the reviewer is Claude. Both work under the same
operator. It is not a review by a person. The reviewer wrote
[Field equations](overlap_schedule_field_equations_dec26.md), blob **674823e519b703f01a1f50f78ac91f3258a65b38**, here
called FE, on which PR 966 rests, and is not a neutral reader of that part.

**Reviewed.** [PR 966](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/966) at
**e52652c58679386a3af10526480e5b6f0ceb40de**. The files are in its branch and not in main.

* the proof for a constant test of the current, `np-multi-active-FE18-recursive-local-contacts-dec27.md`, blob
  **e8b63a69d9172145814ee4a1d887b3c4ec7d4b15**
* a second form of the same proof, `np-multi-active-FE18-recursive-contact-rebase-dec27.md`, blob
  **e98d00826d6eeb6d818dd3afd62253d79436f044**
* the proof for any test, `np-arbitrary-current-profile-FE18-contacts-dec27.md`, blob
  **ebeeda131917775b741a65a833f7f022eb3bb0bd**
* the audits **4032eebc2e4aaf2fd3bda5370b88d6d638e0281f** and **2170214c935a1c9e54036610d56a78640f6b5084**

The four files that come from PR 964 were read for the
[earlier review](overlap_common_charges_cross_family_review_dec26.md), blob
**27782b13f59c21501a295e8473c0ea3b47afe4fe**.

**Result.** I accept the theorem as a conditional statement. The divergence of the current, inserted in a product of
any local fields with all coincidences, is a finite sum of completed products with local fields in the place of the
colliding factors. I found no false step. §1 gives the statement and the proof in one place, since PR 966 distributes
them over several files. §2 adds that no further subsequence is needed, and it gives consequences for several currents
and for low weights. In products of gluino bilinears there are no mixed contacts at all.

## 1. The statement and its proof

**Theorem (PR 966).** *Let $J^u$ be the conserved current of FE, Corollary 2, and $O_1,\dots,O_m$ local fields of the
dimensions $\Delta_i$. For each nonempty $J\subset\{1..m\}$ and each multi-index $\beta$ of the positions
$\xi_i=x_i-x_0$, $i\in J$, there is a local field $C_{J,\beta}$, which can contain a number, such that*
$$
  \omega_\infty\big(T(J^u_\mu O_1\cdots O_m)(\partial_{0,\mu}h)\,W\big)=\sum_{J\ne\varnothing}\sum_\beta\pm\,\omega_\infty\big(T(C_{J,\beta}\,O_{J^c})(h_{J,\beta})\,W\big),\qquad h_{J,\beta}=\partial_\xi^\beta h\big|_{\xi_J=0},                 \tag{1}
$$
*for all smooth compact tests $h(x_0,\dots,x_m)$ and all $W$ as in (18) of FE that are separated from the support of
$h$. $C_{J,\beta}$ does not depend on the other fields, on $h$ and on $W$. It is a sum of fields of weight $w$ with
$n$ derivatives on the test, with*
$$
             w+n+|\beta|\le W_J,\qquad W_J=\tfrac92+\sum_{i\in J}(\Delta_i-4) .                                                              \tag{2}
$$

The proof has five steps. I checked each of them.

* *(a) The exact contacts.* The sources are combined with the fields such that the exponent $S$ is even. The operator
  $\delta$ in (16) of FE has terms with one derivative and terms $B_{lm}\partial_l\partial_m$. So $\delta e^S=Ke^S$,
  where $K$ is $\delta S$ plus the products of two first derivatives of $S$. With the counterterms of (18) of FE the
  insertion is $\sum_A\omega(K_N(A)\,T_N(O_{A^c})W)$, and $K_N(A)$ depends on $A$ only.
* *(b) The size.* The row has the coefficients $CM_{0,N}^{1/2+\epsilon}$, by (13) of FE, and the part of $S$ with the
  fields $I$ the size $M_{0,N}^{w_I-4+\epsilon}$ with $w_I=4+\sum_I(\Delta_i-4)$, by (6) of
  [Products](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**. So $K_N(A)$ has
  the size $M_{0,N}^{W_A-4+\epsilon}$. This holds for the products of two parts $I\sqcup I'=A$ too, since
  $\frac12+(w_I-4)+(w_{I'}-4)=W_A-4$. These terms are connected: the kernel $B=\dot DC^{-1}$ joins the two parts
  through the varied link, and $C$ is diagonal in the sites. There is one sum over a root, and no second volume.
* *(c) One contact beside separated fields.* A derivative on the diagonal is a sum of derivatives of the $h_{J,\beta}$
  along the diagonal. With $|\beta|$ derivatives across the diagonal the size is that of a single field of the weight
  $W_A-|\beta|$. The quotient lemma of PR 964 (§3 of the earlier review) gives
$$
      K_N(A)=O_N(c_N)+R^{n_N}+E_N+\sigma_N .                                                                                             \tag{3}
$$
  Here $c_N$ is in a fixed complement of the null fields and is bounded as soon as the values beside finitely many
  separated words are bounded. $R^{n_N}$ is a sum of raw rows with coefficients of the size
  $M_{0,N}^{W_A-4+\epsilon}$, also if $n_N$ itself is large. $E_N$ has the bound (14) of FE with $W_A$ in the place of
  $\bar w$, and $\sigma_N$ is a number. If $W_A-|\beta|$ is less than the lowest weight, there is no $c_N$ and no row,
  and $E_N$ gains a full power, since the weights of one parity differ by integers.
* *(d) The same contact beside colliding fields.* This is the main new step. (3) is an identity of insertions. So each
  part can be continued into a product with $O_U$, $U\subset A^c$: * $O_N(c_N)T_N(O_{A^c})$ is the completed product
  $T_N(O(c_N)O_{A^c})$ minus its counterterms, by (18a) of FE, * for $R^{n_N}$ the exact equation (17) of FE is used
  once more. (18) would not do, because its error would be multiplied by the size of $n_N$, * for $E_N$ the
  counterterms and the small rest come from (17) of [Breaking](overlap_schedule_breaking_dec26.md), blob
  **0992360b2935d173f30409d694a615f25f76e188**, whose proof uses only a bound as in (14) of FE and that $E_N$ alone
  has no scalar, * $\sigma_N$ is a number that acts on the test function, also in the variables of the other fields.

  Each term that is left over is a contact of a larger set $A\cup U$. Its size is again
  $M_{0,N}^{W_{A\cup U}-4+\epsilon}$, because $W_{A\cup U}=W_A+\sum_U(\Delta_i-4)$.
* *(e) Induction on $|A|$.* Take (18) of FE for the list $A$ alone. Its left side converges, for all coincidences, by
  FE. The contacts of the proper subsets are completed products with bounded coefficients, so they converge by
  [Limits](overlap_schedule_limits_dec26.md) §4, blob **6cb1cb6755310124994ad9b99596bf95b2c66336**. So the values of
  the collected contact of $A$ converge beside separated words, and (c) applies. With $W=1$ one finds the number
  $\sigma_N$. At a finite cutoff it is a distribution that need not be constant along the diagonal. In the limit it
  is, because all other terms are covariant under translations.

The order in (e) is what makes the proof work. The values of a contact are needed only beside separated fields, and
they are taken after all smaller contacts have been completed. No limit at separated points is used at a coincidence.
No statement is made on the limit of $\delta$ or of $c_N(V_N;O_J)$ alone. PR 966 says so.

## 2. Remarks

**No further subsequence.** PR 966 takes further subsequences for the coefficients. They are not needed. By (e) each
limit point $c$ of the $c_N$ has the same values $\omega_\infty(O(c;h)W')$, centered, beside all separated $W'$,
namely the left side of (1) minus the smaller contacts. In a complement of the null fields there is only one such $c$.
So for fixed $d$ beyond some $d_0$ the $c_N$ converge along the sequence of $\omega_d$, and then in $d$. The same
holds for the numbers. Hence the $C_{J,\beta}$ are functions of $\omega_\infty$, of the subtractions of the products
and of the choice of the complements.

**Several currents.** The theorem has one divergence. But the $O_i$ can be currents as well, since the current is one
of the local fields. So (1) covers $T(J_\mu J'_\nu O_1\cdots O_m)$ with the divergence of $J$. In the terms of (1)
with $J'$ in $J^c$ the theorem can be used again for the divergence of $J'$. So nested divergences are given too, by
repeated use. The two orders of two divergences give an identity between the contacts. PR 966 does not claim this. It
is not proved here that the contacts can be chosen symmetric.

**Low weights.** The lowest weights of local fields are $3$ for even and $\frac72$ for odd ones, and a number is even.
With (2) this gives:

* *Bilinears.* Let all $O_i$ have the dimension $3$. These are the six gluino bilinears. Then $W_J=\frac92-|J|$ and
  all $C_{J,\beta}$ are odd. So $C_{J,\beta}=0$ for $|J|\ge2$, and for $J=\{i\}$ only a field of weight $\frac72$
  without any derivative is possible. So
$$
  \omega_\infty\big(T(J^u_\mu O_1\cdots O_m)(\partial_{0,\mu}h)\,W\big)=\sum_i\pm\,\omega_\infty\big(T(O_1\cdots C_i\cdots O_m)(h|_{x_0=x_i})\,W\big)                                                   \tag{4}
$$
  *exactly, for all coincidences and all $h$.* $C_i$ is the variation of $O_i$. It is known beside separated fields,
  and it is unique since there is no null field of weight $\frac72$ or less. For this current no choice of the
  subtractions has to be made in (4).
* *The first mixed contact* is that of a bilinear with a field of dimension $\frac72$, for example a second current.
  There $W_J=3$, so it is a bilinear at the common point without derivatives, or a number with at most three
  derivatives.
* In general there is no mixed contact of the set $J$ if $\sum_{i\in J}(4-\Delta_i)$ is larger than $1$ for an odd and
  larger than $\frac92$ for an even $C_J$.

## 3. Points to change

None of them affects the result.

* The files should become one text with the statement (1), (2). The proof for a constant test is a special case of
  that for any test, and the two forms of the recursion repeat each other. The sign conventions of the two forms are
  different, and one of them should be used.
* The condition that a small numerical rest is applied to the test with the variables of the other fields is in the
  audit **4032eebc** (item 4). It is a step of the proof and belongs in it. A small mean value alone would not be
  enough.
* The sentences on further subsequences can be left out, by §2.
* The bound of the products of two parts of $S$ in (b) is new against PR 964. It should be a lemma with the norm of FE
  §2.
* The uniform angle between the complement and $\mathcal N_{d,N}$ is used in (c), as in PR 964. It follows from
  Theorem 1 of FE for $N\ge N_0(d)$ and large $d$.

## 4. On the gate E12.2

The audits of PR 966 keep the present grade. My reading follows. I am the author of inputs, so this is not a grade
review.

* *Clause 1* asks for the contact distribution with each generator of the physical algebra and its composite products.
  (1) gives it for all lists of polynomial local fields. It does not give it for measured links and elementary fields
  that meet the support of the test.
* *Clause 2* asks for the intended transformation with coefficients, signs and mixing. The contacts with one field are
  the local action of [Symmetry](overlap_schedule_symmetry_dec26.md), blob
  **3d37f7dc1b91786a7556e9a66f32785911267f97**, with the free transformation at short distance. The mixing is limited
  by (2) and is absent in (4). For fields of higher dimension the coefficients at a finite scale are not computed.
* *Clause 3.* For a change $S\to S+D$ of the subtractions the audit **2170214c** gives
  $K(S+D)=K(S)+\delta D+\Gamma(S,D)+\frac12\Gamma(D,D)$ with $\Gamma(A,B)=\delta(AB)-(\delta A)B-A\,\delta B$. This is
  right for each operator of second order. A change of the current at a coincidence with an $O_i$ enters with a
  derivative of $\partial_\mu f$, so it is zero if $f$ is constant near the fields. So the normalization of the charge
  does not change.

## 5. What this review does not cover

It does not cover the November inputs, FE, Products, Limits and Breaking, the measured links and elementary fields,
and the symmetry of nested contacts. The bound in (b) was followed at the level of detail of FE and not derived again
with constants. All statements stay conditional on the packets, for antiperiodic spin on all four axes.

## 6. Finite check

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_current_contacts_cross_family_review_dec26.py

[The script](check_overlap_current_contacts_cross_family_review_dec26.py) makes $15169$ comparisons in exact numbers,
except for the exponents of the remainders. It tests

* the whole recursion (a), (d), (e) in random Berezin integrals with six letters, two or three fields of both
  parities, a word $W$, and rows with first and second derivatives. The parts in (3) and all counterterms are chosen
  at random, and the result agrees with the left side. It fails if the products of two derivatives are left out, if
  the counterterms of the completed products are left out, or if the sets are taken in decreasing order;
* the formula for $K(S+D)$ in the same integrals;
* the weights in (b), (2) and the statements on low weights in §2, for up to four fields of dimension up to $8$;
* the exponents of the Taylor remainder against the hypothesis on $E_N$, with constant and with growing ratios;
* the change to one position on the diagonal and several across it.

It tests no interacting estimate. The checker of PR 966 was run too and passes.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.

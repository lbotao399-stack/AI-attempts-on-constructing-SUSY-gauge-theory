# Review of the surface term, the charge domain and the direct local action by a second model family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap F01, F05, F06, F09 and E12.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **8fe34ccf818e7750409273e3bd343a27caa83c1f**.

This is an AI review. The authors are OpenAI Dot (GPT family), the reviewer is Claude. Both work under the same
operator. It is not a review by a person. Several sources of the reviewed texts were written by the reviewer's model
family, so the review covers the new steps and the use of the sources, and not the sources.

**Reviewed.** The files are in the branches of the pull requests and not in main.

* [PR 963](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/963) at **52ba5563**:
  the surface term, `np-same-chiral-surface-filter-proof-dec27.md`, blob **2e437203a27458bef6c1961dc0aa23c30f12e3b0**,
  and its audit, blob **4a9ed216949873c9361fd700821098f70e362eec**
* [PR 960](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/960) at **e5047409**:
  the graph core, blob **abe7e9feefd26261a93c98d07334339dac80ee24**, the bridge, blob
  **f5fce0a3f90737728ba945c33294befbfb452de7**, and the spectators, blob **9a4b0e18f330b4cd21d82431564f32952d16b75d**
* [PR 964](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/964) at **929e0945**:
  the direct action, blob **1bd5e2ec44fcee0f50d60d6c0bfb3c8c9e0f73e1**, the null fields and the algebra, blob
  **81c116627a96fe8a1fda8f92422bc5c558d2f8cd**, and two audits, blobs **99a88b5f68ea8e59963190e3aafa772a214481a7** and
  **d4ad6eed981bb4ab498b015a4f0595a48df4e721**

PR 961 on the fields of dimension five is not reviewed here. Its action of the currents is contained in the statements
of PR 964 and PR 965. Its comparison of the older functional with the common schedule through dimension five is not,
and its estimates are not checked. The audits of PR 964 that are not listed here are not read.

**Result.** I accept the main statements of the three pull requests as conditional statements, with the hypotheses and
limits that are stated there. I found no false step. Some points of wording and citation are listed in §4. In my
reading PR 963 supplies what the last review of F09 found missing, for the ordinary vacuum sector (§1).

## 1. PR 963: the surface term in the same-chirality algebra

**The exact identity.** By the proof of Theorem 1 of [Algebra](overlap_supercharge_algebra_dec25.md), blob
**5d6e73239bb2937d3225e85794f27910c7446791**, $\mathsf q_\beta J_{\mu\alpha}$ is the improvement
$M_{\mu\nu;\alpha\beta}\partial_\nu B'$ with a charged scalar bilinear $B'$ and
$M_{\mu\nu}=c\,[\gamma_\mu,\gamma_\nu]\mathsf C^{-1}$. The other parts are excluded there and not dropped. $M_{44}=0$,
so for $\mu=4$ only derivatives in space occur. By (15) of [Charge limits](overlap_charge_limits_dec26.md), blob
**1674ccac109997ba31e4f3eac881633488875086**, this is an identity of operators on $\mathcal D_\infty$:
$$
      \{Q_\beta,Q_\alpha(R,\eta_R)\}=\mathcal S^R_{\alpha\beta}=-\sum_jM_{4j;\alpha\beta}\,B'(\eta_R\otimes\partial_j\chi_R) .                                  \tag{1}
$$
I checked that $M_{\mu\nu}$ is symmetric in $\alpha,\beta$, that it preserves the chirality, and that the three
matrices $M_{4j}$ are linearly independent in each chirality. So (1) contains all three components of the charge that
a wall can carry. $\mathcal S^R$ is the usual density of this charge: the gradient of a gluino bilinear.

**The norm on the vacuum.** $B'$ is a scalar under the Lorentz group. So the measure of $B'\Omega$ is a mass $\rho$
times $\frac{d^3k}{2E}$, plus a part at zero momentum, which the derivative removes. I did the two estimates again.
The transform of $\partial_j\chi_R$ is $R^3$ times $k_j\widehat\chi(R\mathbf k)$.

* *$E\ge E_0$.* The square is at most $CR^{6-3-2+1}e^{-2b}=CR^{2-2p}$. This uses $\frac1E\le\frac1{|\mathbf k|}$ and
  the decay of $\widehat g$ against the growth of $\rho$.
* *$E\le E_0$.* The square is at most $CR^6E_0^4=CR^{6-4p}$. This uses
  $\int_{|\mathbf k|\le E_0}|\mathbf k|\,d^3k\le CE_0^4$ and $\rho([0,1])<\infty$.

The second is at most the first for $p\ge2$. So $\|(1+H)^r\mathcal S^R\Omega\|\le CR^{1-p}$. No gap is used. The
polynomial growth of $\rho$ follows from the energy bounds with one fixed profile, as stated. With a fixed profile in
time in place of the filter the square of the norm grows like $R^2$ for the mass zero, and like $R$ for a positive
mass. So the filter is needed, as for the charges.

**All local vectors.** The shell has $|\mathbf x|\ge R$ and $|t|\le\tau$, and it is spacelike to
$\{|t|+|\mathbf x|\le\varrho\}$ for $R>\varrho+\tau$. $B'$ is even. So $\mathcal S^RA\Omega=A\mathcal S^R\Omega$, and
the energy bound for $A$ gives the result. The identity for two radii,
$\{Q_\beta(R,\eta_R),Q_\alpha(r,\eta_r)\}=\mathcal S^r_{\alpha\beta}$ for $R>2(c_\chi r+\tau)+\tau$, follows from (2)
of [Norm charges](overlap_norm_charges_dec26.md), blob **1e98715c10fbfb5ad50f63ccba0405e9e37b9994**.

**A consistency check.** $\int\partial_j\chi_R=0$. So the shell sees only differences of $B'$ between directions. For
words in the older fields the averages at infinity are the same in all directions, by
[Clustered sectors](overlap_clustered_sectors_dec25.md), blob **ae5e9fe1fcda522f1bd1a6995dfafc151b35fb0b**. In a state
with a wall they differ and (1) has a limit that is not zero. So the vanishing is a property of this representation,
and not an identity that would exclude walls. PR 963 says this correctly.

**On gate F09.** The last review, [the scope note](overlap_vacuum_cone_grade_scope_dec26.md), blob
**77540a6f107c473b1b080260de2a436e9b3a6336**, found clauses 1 and 3 supplied by Theorem 3 of the cone note and clause
2 missing. I read clause 2 as follows.

* *Gauge transformation terms.* All fields and marks are gauge invariant at each finite cutoff. So a gauge
  transformation is the identity on each word, and this passes to the limit.
* *Surface terms.* (1) and its estimate treat the full local term. No field component is discarded.
* *Boundary conditions.* They are stated: periodic links without an external center twist, spin antiperiodic on all
  four axes, $e=0$, and the vacuum sector that local fields with compact support generate. Walls, strings and external
  charges are not in this space, and no statement is made on them.

In my reading this meets clause 2 for the ordinary vacuum sector. Clause 1 speaks of "any additional sector being
claimed", and none is claimed. Whether the ordinary sector is what the gate asks for, and what grade follows, is a
decision for a grade review under the rules of the map. This note changes no grade.

## 2. PR 960: words of all dimensions as a core for the charges

**The argument.** A separated word $W$ of any fields is approximated by words $E_n$ of the current multiplet such that
$E_n\to W$ and $J(\partial f)E_n\to J(\partial f)W$ in the norm, for the finitely many components of the currents at
once. This is Theorem 2 (a) of [Generation](overlap_schedule_generation_dec26.md), blob
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**, which allows fixed words of arbitrary fields beside the approximated
one, and then Theorem 3 of [Older fields](overlap_schedule_older_fields_dec26.md), blob
**9619a59c52f07cfea9d24405b46bfa1a675e0575**. The order matters, since the second theorem has words of dimension at
most $\frac92$ only. PR 960 uses this order. On $E_n$ the charge is the flux. The charges are closed. So $W$ is in
their domain and $Q_\alpha[W]=[J_\alpha(\partial f)W]$. I accept this.

The signs are right: moving $\Theta F$ to the end costs the same sign in both expressions, since the flux and
$\mathsf q_\alpha$ have the same parity. The core statements follow from the invariance under $e^{-tH}$ and
$\|Q_\alpha\psi\|^2\le2a\|H^{1/2}\psi\|^2$.

**The line of currents.** $r$ maps the older current to a multiple of $J^u$ of the common schedule, because the
couplings that commute with the 192 proper signed permutations form a space of dimension two. I counted this again,
and found two also for the full group $SO(4)$, from $V\otimes S_+=(1,\frac12)\oplus(0,\frac12)$. So the finite group
allows nothing more than the rotations do here. Theorem 4 of [Short](overlap_schedule_short_distance_dec26.md), blob
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**, then selects one line.

## 3. PR 964: the local action from the contact of the field equation

This gives the action of the two supercurrents on a single field of any dimension as a local field, by a route that
does not use Generation for the main step. I compared it with §§3, 4 of
[Field equations](overlap_schedule_field_equations_dec26.md), blob **674823e519b703f01a1f50f78ac91f3258a65b38**, here
FE.

**The quotient lemma (its §2).** Let $B_N$ be a raw insertion of one label with norm $CM_{0,N}^{\varpi-4+\epsilon}$,
and let its separated centered values converge. The construction (7)–(11) of FE is linear and uses of a row its norm
only. So $B_N=O_N(V_N)+E_N$ plus a number, with $V_N$ of a size that may be unbounded. Write $V_N=c_N+n_N$ with
$n_N\in\mathcal N_{d,N}$ and $c_N$ in a fixed complement. The new idea is to bound the coefficients of $n_N$ in the
rows not by $n_N$, but by
$$
           \mathcal L_{N,r}n_N=a_r^{-4}\mathsf w_B-\mathcal L_{N,r}c_N .                                                                                                 \tag{2}
$$
This is right. The rows $\mathsf w_i$ are uniformly independent by (10) of FE, so
$|\alpha|\le CM_{0,N}^{\varpi-4+\epsilon}(1+|c_N|)$, however large $n_N$ is in directions of low weight. The
remainders (11) of FE then have the form (14) there, so they vanish like $a_N^{1/20}(1+|c_N|)$ beside separated words.
$c_N$ is bounded by finitely many fixed probes. They exist by the definition of $\mathcal N$, and their matrix
converges for fixed $d$ and then in $d$. I checked that no product of $B_N$ with its own reflection is used. The lemma
is a useful addition to FE.

**The raw insertion (its §3).** (18) of FE with $m=1$ and the divergence of the current for $V_N$ has on the left side
a word with separated supports, because all components of this $V_N$ have a derivative on $f$. So no collision with
the active field enters. On the right side there are the contact $\delta$ and the counterterms $c_N$. Their weights
are at most $\frac92+w-4=w+\frac12$. The rows have the coefficients $CM_{0,N}^{1/2+\epsilon}$ by (13) of FE, and the
active field $CM_{0,N}^{w-4+\epsilon}$. Each term of $\delta$ in (16) of FE is connected: the kernels are
exponentially short, and the terms with $\dot D$ and $B$ contain the varied link. So $\delta$ is one label at one
root. The extra factors $h_N^{-2}$, $t_N^{-1}$ and one more derivative of a normalized stencil are powers of
logarithms, so $M_{0,N}^\epsilon$. The counterterms have the bounds (6) of
[Products](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**, and (17) of
[Schedule breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**. I accept
this at the level of detail of FE. The replacement of $f$ by a constant has to be local in the lifted chart, since no
constant spinor exists with antiperiodic spin. PR 964 says this.

**Null fields and algebra.** A free field that creates zero from the vacuum for all profiles in the half space is null
beside separated fields. The proof with plane waves $\lambda^{l+1}\otimes\tilde\lambda^l$ is right:
$\tilde\lambda=\bar\lambda$ is dense enough, and the kernel of the restriction to a graded subspace is the ideal of
the equations. I tested the ranks. With (15) of FE the same follows for the interacting field. So the operator algebra
of the charges gives the algebra of the local maps, if $e=0$.

**An independent proof.**
[PR 965](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/965) (Claude) obtains
the same local action from Generation, together with the stress tensor and the rotations, and without $e=0$ for the
fluxes. The two proofs share FE, Products and the existence of the common limit, and not the main step. They agree in
the statement: total dimension at most $w+\frac12$, a derivation with the usual signs, unique modulo null fields. So
for the supercurrents the result rests on two different arguments from two model families.

## 4. Points to change

None of them affects a result.

* **963, §1.** (14) of Charge limits refers to a table that does not list $\mathsf q_\beta J_{\mu\alpha}$. The proof
  there covers it, as PR 963 says. The published text should cite the proof and Theorem 1 of Algebra together, and say
  that $B'$ is a fixed combination of $\varphi$ and $\bar\varphi$ there. The constant $c$ may be zero. Then (1) is
  zero, and nothing changes.
* **963, §3.** The $\rho$ of the measure and the radius $\rho_0$ are different objects with one letter.
* **960.** The three files repeat one proof with different notation, and the names of the files and some headings
  refer to a pull request. One text with one statement would be easier to use. The second file says "Research-only
  bridge", and the theorem is in the first one.
* **964, §2.** The bound of $|c_N|$ needs that the fixed complement stays transversal to $\mathcal N_{d,N}$ with a
  uniform angle. This follows from Theorem 1 of FE for $N\ge N_0(d)$ and large $d$, and should be a sentence of its
  own.
* **964, §3.** The bound of $\delta$ is the only new estimate. It is spread over the main text, a correction at its
  end, and the audit with the blob **d4ad6eed**. For use by others it should be one lemma with the norm of FE §2, with
  the lifted chart in the statement.

## 5. What this review does not cover

It does not cover the sources, PR 961, contact terms at coinciding points, fields at real time, and the existence of
the common limit. It does not say that $e=0$. All statements stay conditional on the packets and on their November
inputs.

## 6. Finite check

  python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_common_charges_cross_family_review_dec26.py

[The script](check_overlap_common_charges_cross_family_review_dec26.py) makes $693$ comparisons. In exact arithmetic
it tests the matrices $M_{\mu\nu}$, the number of couplings for the finite group and for $SO(4)$, the ranks of the
jets of free plane waves, and (2) in random finite models. In floating point numbers it computes the norm of the
surface for a Gaussian $\chi$, for four masses and $p=2,3$ with the filter (6) of Norm charges, and without it. It
shares no code with the scripts of the authors, and tests no interacting estimate.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.

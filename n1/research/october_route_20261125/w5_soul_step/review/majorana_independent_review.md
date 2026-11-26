# Independent review of the complete connected Majorana logarithm

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
Author of the reviewed proof and program: ChatGPT, GPT-6 Astra Pro,
mass agent. This is a distinct internal AI mathematical review,
not external refereeing or formal proof verification.

Task: W5 / Issue 119, Wilson–Majorana route.
Canonical scientific input: 82be13a88f2fc0b8f30fa39f2201da0fc538b63f.
I did not author or modify the three reviewed files.

## 1. Frozen evidence and decision

All paths in this table are relative to the W5 directory.

| Reviewed file | SHA-256 |
|---|---|
| fermion/connected_majorana_log.md | 9f2e4bc0e446621ded14bdb0c104daba9cfed36add88636a797a58912ec342c4 |
| fermion/verify_connected_majorana_log.py | 551d966df2dc91537a6add10bf4ec53a9a32f29b8f54ea9197477fcec84cb650 |
| fermion/connected_majorana_log_certificate.json | b1f5e29ef4da389faabb9b388219f64f8ade860894ace4b2635b5387e81dd75b |

Their Git blobs are respectively
af77280d8d0ade43317527efff910db81137d688,
8d0b27cd60a0919109a8b6b02a70d4ae95d25758, and
1b7147a1a353ce19d7bb32367eeb2a110186894c.

**Accept the analytic theorem and exact finite evidence at the stated
scope. No mathematical correction is requested.** The result supplies
a sufficient local condition for W1's nonvanishing condition (S'),
including the full source algebra, and an actual bare Wilson covariance
supplier. It does not prove that every generated physical interaction
satisfies that condition.

I read the entire final proof and verifier. I also independently fetched
the following original inputs and checked the cited definitions:

- [W1 README][w1], f01793f6d1f7635210d5a1b0de8629b5596e675c,
  Git blob f39236ae0ceb8008c12fcfa7235fa62fb7f955bc:
  Definition N, S.1–S.4, reality, and Appendix A.
- [October YM/Lattice/Support.lean][support],
  b379615f559643d30b49fb2e05e1efb83d755fc8,
  Git blob ece22c8bb6a0bcec62a91fdc99309a6c1613b696:
  halo, covers, coverNumber and the periodic connectedness convention.

## 2. Forest identity, Gram bound and derivative payments

The interpolation in equation (6) is an integral of component
all-ones matrices with diagonal one. It is positive semidefinite
and admits unit Gram vectors. Tensoring those vectors with the
original W1 representation
\(S_{ij}=\langle e_i,M^{-1}C^{-1}e_j\rangle\)
preserves the bound \(\Gamma^{2r}\) for a remaining Pfaffian with
\(2r\) entries. This includes repeated physical labels in different
occurrences and singular interpolated covariances; no interpolated
Pfaffian is used as a denominator.

The maximum-spanning-forest construction proves the polynomial
identity (9). For a monomial, a nonzero forest term must span every
component of its edge graph. Its derivative factors and all omitted
edge factors are exactly the probability density in (8). The sum
over all such forests is one. The full cross-contraction operator
has the order shown in (10), without an additional factor two.
Jointly even internal/source vertices ensure that disconnected
component expectations commute, including vertices with odd
internal degree and odd external degree.

I independently checked both degree estimates by taking the
appropriate nonnegative term in
\(h^p=[\Gamma+(h-\Gamma)]^p\), or in the same identity with
power \(p-1\). At a nonroot vertex the incoming index is already
fixed by the parent. Consequently its payment is exactly
\(h^{-1}(h-\Gamma)^{-c_v}c_v!\), rather than an extra choice
among all its internal fields.

There are \(n-1\) incoming endpoints and
\(\sum_v c_v=n-1\) outgoing derivative payments. The complete
factor is therefore
\[
\varepsilon^n
\left[\frac{\|S\|_{1,\alpha}}{h(h-\Gamma)}\right]^{n-1}
\prod_v c_v!.
\]
The sum in (14) uses every spinor and colour entry in the covariance
row. The original degree sums remain outside the root maximum;
no interchange with a weaker norm is required.

Ordering children of a labelled tree rooted at occurrence one
gives precisely
\[
\sum_T\prod_v c_v!
=(n-1)!\,\frac1n\binom{2n-2}{n-1}.
\]
The at-most-\(n\) choices of a root occurrence cancel the remaining
factor from \(n!\). Thus (18), and the geometric parameter
\(q=4\varepsilon\|S\|_{1,\alpha}/[h(h-\Gamma)]\), follow with
the displayed constants. The marked-vertex bounds (26)–(27)
are the exact derivatives of the geometric majorant with \(M\)
held fixed.

## 3. Nonvanishing, vacuum factors and complete sources

The logarithm is initially a formal identity at \(t=0\).
Its absolute convergence for \(|t|q<1\), and the analytic identity
for its exponential, prove nonvanishing throughout that disc.
In the complete source coefficient algebra the exponential is
invertible, so every retained coefficient is included. W1's
reality and the value one at \(t=0\) then give strict positivity
for \(0\le t\le1\).

The local bound is a rooted sum of **connected atoms with recorded
supports**, including vacuum atoms. The sum of their scalar
values remains extensive, exactly as in (23). It is not a
volume-independent bound on the empty coefficient in W1's global
polynomial norm. The complete-colour example (43) correctly
separates nonvanishing from closeness to one.

I independently completed the quadratic form in (29). With the
original odd-column transpose convention the shift is
\(\psi\mapsto\psi+S\xi\), while its contact is
\(-\xi^{\mathsf T}S\xi/2\). Substituting
\(\xi=aQ^{\mathsf T}C_c\chi\) recovers
\(D'=a-a^2QM^{-1}Q^{\mathsf T}\).
The full Pfaffian ratio, Gaussian contact and vacuum expectation
remain in (29)–(30).

Applying the theorem after this shift requires the **complete
shifted interaction** to meet (5) at the prescribed original
source radii. The unshifted bound does not prove that membership.
Source-only contacts and odd insertions paired with odd tags are
included; the program's twelve extra odd tags are tested one at
a time, as the final proof states. It makes no finite replay claim
for the entire joint twenty-four-tag algebra.

## 4. Literal supports and the actual bare covariance

For every connected cluster the union in (16) contains all
original support graphs and every interior contraction-path
site. Its site count is at most one plus the paid total length.
Choosing those sites as covering centres is allowed by the
original October definition; its full halo is connected.
Thus the covering-number estimate (31) is valid even for
wrapping paths.

For a root that lies only on a contraction path, (32) pays
\(e^\kappa\) and a distance convolution with exponent
\(\alpha-\kappa>0\). Each summand of that convolution is charged
to an original support root already counted by (21).
The four-dimensional product bound (33) then proves (34) with
no hidden volume factor and without omitting interior roots.

This is a numerical support-weight estimate. A covariance
coefficient can depend on gauge links outside its endpoint
path. The proof explicitly leaves gauge locality, all required
real gauge derivatives, forced eligibility, and the stronger
placement of gauge suprema in physical norms as separate
hypotheses. The graph union does not establish UsesFinal or
Activities.Valid by itself.

For the bare Wilson supplier I checked the actual original
ratio-three path-averaged block:

\[
B_3=\frac{3^3(3^2-1)}8=27,\qquad
\gamma=m+\min(a,1/54)>0.
\]

The eight Wilson hopping blocks each have norm at most one and
range one. The complete \(Q^{\mathsf T}Q\) has block row and
column norm sums at most one and range at most eight. Hence
weighted conjugation changes \(M\) by at most
\[
8(e^{2\alpha}-1)+a(e^{16\alpha}-1)\le\gamma/2
\]
under (36). The inverse bound is \(2/\gamma\), and all twelve
entries at each site give the full-index factor \(24/\gamma\)
in (39). The antiperiodic seam signs have modulus one throughout.

Finally \(h=2\gamma^{-1/2}\) gives
\(h(h-\Gamma)=2/\gamma\), so substitution of (39) and (40)
gives \(q\le1/2\) exactly. This is an actual statement for every
compact bare link field in the stated mass domain. The proof
does not reuse the bare finite range for later effective
operators without their own weighted estimates.

## 5. Independent exact replay

After the author froze the three files, I ran exactly:

    python3 -I -B n1/research/october_route_20261125/w5_soul_step/fermion/verify_connected_majorana_log.py --check

The process exited with code zero and reported:

    All exact checks passed; complete certificate is identical.

The replay reproduced the pinned certificate, including:

| Finite identity | Executed scope |
|---|---:|
| Gaussian moments, Gram minors and J squared | 4,096 labels each |
| Gaussian contacts, interacting source coefficients, full even shift, normalized log/exponential and source J-reality | 4,096 labels each |
| Full coefficients for the twelve additional odd probes | 49,152 |
| Labelled trees through eight occurrences | 280,393 |
| Root and fixed-incoming degree inequalities | 28,227 |
| Forest polynomial identities | 815 complete multigraph cases |
| Exact forest integration chambers | 69,293 |
| Repeated-label cumulant identities | 1,722 |
| Nonzero Wick pairings evaluated | 22,956 |
| Replicated Pfaffian checks | 480 |
| Interior-path root payments | 1,056 |
| Bare conjugation and threshold identities | 15 each |
| Connected scalar-log coefficients | Orders 1–64 |
| Negative controls | Eight |

The twelve-generator example has all three colours and all four
spinor entries. Its complete interaction includes degrees four,
six, eight, ten and twelve; all 4,096 source labels are checked,
including zero coefficients. The finite evidence is auxiliary
Majorana algebra and combinatorics. It is not an interacting
Wilson-lattice simulation or a test of every ultraviolet scale.

## 6. Acceptance boundary

The accepted result is a complete conditional connected-expansion
theorem, its actual bare covariance supplier, and the exact
finite evidence above. Application to the physical induction
still requires the full generated interaction and transported
source family, the common effective gap and weighted covariance
bounds, and the actual conditional October gauge average.

The interacting mass trajectory, physical infrared/source
normalization, all-step next-input closure and the level-zero
denominator remain open. No unchanged B08, C14, C15, C16, C17
or C18 acceptance criterion is completed by this theorem alone.
This review changes no milestone or score.

[w1]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f01793f6d1f7635210d5a1b0de8629b5596e675c/n1/research/october_route_20261125/w1_body_soul/README.md
[support]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Support.lean


# Independent review of the complete one-mark cluster bound

26 November 2026. Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked
`locality_review` agent. Human operator: Li Botao. This is an independent
AI review of the coordinating agent's contribution, not human peer review.

## Decision and exact reviewed inputs

**Accepted as a conditional extension of the imported W5 cluster theorem.**
The statement proves a complete one-mark bound and its exact tail, subject
to the specified common support, reference law, norm, and convergence
hypotheses. It proves neither the physical input budgets nor contraction
of the actual Wilson–Majorana renormalization group. It closes no frozen
physical construction milestone by itself.

Reviewed source identities (SHA-256):

| File | SHA-256 |
| --- | --- |
| `marked_cluster_bridge.md` | `6a7aea72d321cde0edbf6d0c827686f0a1d53522666788cbe46e91aba97d7ef8` |
| `verify_marked_clusters.py` | `b31179147418dd4ca7cbdccdc37620dbd65c83f16996e9f118f3adf7acddd89c` |
| `marked_cluster_verification.json` | `88dea79853919453fd4246fa72935d4b6b46035e67cf20b0dbb622abfbe98a30` |
| `vendor/verify_grassmann_clusters.py` | `ed16eda79f2218ed16aa53ffa2e9c54b6b254bce262438772c7a5be9380d87ba` |

The unchanged vendored W5 verifier has Git blob identity
`b4a3b176bf27687deb52b9a856b5b761947fc670`. The scientific input is
main `aac65b7e7e20d09d761487254c62fb962c06301c` and the complete W5 theorem
linked from the reviewed note. Later substantive edits require a renewed
review of the altered claims.

## 1. Root and mark count

The rooted W5 estimate is a positive tree majorant obtained only after
the signed connected-graph coefficient has been combined. A tuple with
`j+1` occurrences has `j+1` possible occurrences that can supply the
spatial root. Its connected-series denominator is `(j+1)!`. The tree
summation has the bound `j! 4^j`. This gives the ordinary fixed-order
factor `gamma q^j`.

Differentiation introduces `j+1` choices of a marked occurrence in that
same tuple. These choices remain even when several occurrences have the
same physical label. The root and mark can coincide, but are independent
choices. The count is therefore

\[
 \frac{(j+1)(j+1)j!}{(j+1)!}=j+1.
\]

There is only one remaining factor `j+1`. In particular there is no second
uncancelled factor from choosing the spatial root.

The tree summation treats a marked root by using the marked Hit budget at
the root and the ordinary Hit budget at every child. If the mark is a
nonroot vertex, its incoming child sum uses the marked budget in place
of one ordinary budget, while the root uses `gamma`. Both cases have
exactly one marked budget and `j` ordinary budgets, and the same support
payments and child factorials. Thus the reviewed equation (5) is valid:

\[
 (j+1)q^j
 \sup_x\sum_{i:x\in X_i}
 d_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}.
\]

This proof applies in the original complete even algebra. An odd physical
insertion has to be paired with its odd source before using this version
of the proof. It does not authorize replacing the original insertion or
source family by a smaller one. Every support and conflict relation used
here must describe the actual factorized activity representation; they
cannot be chosen to manufacture independence.

## 2. Tail, differentiation, and ordered derivatives

The exact series identity is

\[
 \sum_{j=m}^{\infty}(j+1)q^j
 =\frac{q^m((m+1)-mq)}{(1-q)^2},\qquad 0\le q<1.
\]

At `q=0` the sum is one for `m=0` and zero for positive `m`. At
`gamma=0`, only a single marked occurrence can remain. These degenerate
cases are consistent with the theorem.

During review I requested an explicit differentiation hypothesis for a
countable activity family. Coefficientwise differentiability at zero
alone would not permit differentiating the infinite sum. The author added
equation (2a): differentiability in the complete weighted Hit norm,
uniform support and gauge/source domains, and a common neighbourhood
whose branching bound remains strictly below one. This resolves the
issue. The finite formal first-order coefficient identity also remains
valid independently of an analytic source germ, but that formal identity
alone would not justify an actual physical parameter derivative.

The ordered gauge-jet statement correctly retains the original anchor
factor and pays its additional support reserve in both the marked and
ordinary input budgets. Its common-germ conditions remain hypotheses;
they are not consequences of finite algebraic identities.

## 3. Nonlinear normalization and physical variation

For the imported, convergent gas representation, differentiation of
`Gas = exp Log` gives the full algebra identity

\[
 \partial_t\operatorname{Log}
 =\operatorname{Gas}^{-1}\partial_t\operatorname{Gas}.
\]

The exponential representation supplies invertibility in the stated
algebra; it does not establish an independently needed signed physical
partition lower bound. The reviewed note keeps the derivative of the
actual scalar normalization and the reference quadratic/source factor.

The warning about supersymmetry is essential and correct. A field-mixing
variation need not commute with evaluating retained fields and sources
at zero. Therefore this source-parameter theorem applies to the actual
Ward insertion only after the reference variation, Jacobian, measure,
blocking-kernel mismatch, normalization response, and all source contacts
have been assembled and priced in the same activity representation. No
cancellation of those terms follows just from equation (5).

## 4. Independently replayed finite computation

I independently executed, from this directory,

```text
python3 -I -B verify_marked_clusters.py --check
```

It exited with status zero and reproduced the author certificate exactly.
Inspection of the program confirms that one side differentiates the
finite compatible-set gas and multiplies by its formal inverse; the other
side differentiates the signed connected-occurrence series, including
repeated labels and their occurrence factorials.

| Exact finite check | Replayed result |
| --- | --- |
| Conflict graphs on three activity labels | 8 |
| Occurrence orders tested | 0 through 6 |
| Internal Majorana generators | 12 |
| Additional source generators | 4 |
| Nonzero marked coefficients compared | 14,852 |
| Repeated-occurrence multisets contributing | 364 |
| Full twelve-generator internal saturation occurs | Yes |
| Source-contact omission detected | All 8 graphs |
| Repeated-label omission detected | All 8 graphs |
| Rational tail identities | 420 |

The canonical complete finite coefficient tables have SHA-256
`521a667da097f2b9791fc8c50e6a264a432a50c814a513c4d1146242af521f0d`.
All arithmetic in these checks is integer or rational arithmetic.

These finite controls test the stated algebra and detect the two specified
omissions. They do not prove the infinite tree theorem, the full physical
supersymmetry transformation, or an actual gauge-measure estimate. The
analytic bound follows from the imported W5 proof and the count above.

## 5. Joint induction significance and remaining scope

The exact factor `(1-q)^(-2)` makes complete defect propagation linear in
its supplied marked price. It is useful for a joint induction because
both ordinary and marked prices belong to the same representation and
conditional law. Symmetry cancellations have to be established before
taking that marked norm.

The numerical comparisons in the note are correct:

\[
 \frac{1}{3(1-1/2)^2}=\frac43>1,\qquad
 \frac{1}{3(1-1/4)^2}=\frac{16}{27}<1,
 \qquad
 \frac{1}{1-16/27}=\frac{27}{11}.
\]

The scale factor `1/3` is explicitly hypothetical. Establishing it for the
complete matched residual would still require all physical mass/current
responses, higher fermion degrees, thermal seam, source contacts, support
and radius conversions, and signed normalization to be controlled.
The acceptance here covers the conditional supplier interface and its
exact finite checks only.

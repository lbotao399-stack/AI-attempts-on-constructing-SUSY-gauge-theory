# The three colours at a coincident chiral insertion

A repeated site and chirality have a directly measurable correction. Let \(S\) be **one half** of the corresponding `Paper.latticeField` bilinear. At the same root the ordered sums over distinct colours of the centered pairs are
\[
 1,\quad S,\quad S^2+2S+3,\quad S^3+6S^2+15S+12,\quad 0,\ldots
\]
at multiplicities \(0,1,2,3,4,\ldots\). The identities hold in the original Grassmann algebra, before either the Berezin or the link integral. For example, a fourth insertion has zero resolved weight even though an ordinary fourth power need not vanish. [physical_word](TargetThinColours/Ordered.lean) allows any number of repeated roots and any ordering of the different roots.

[Proof and conventions](PROOF.md) · [Joint import](CheckThinColours.lean) · [Reproduction](RECEIPT.md) · [Sources](upstream.tsv) · [Declarations](declarations.tsv) · [Axioms](axioms.json)

## Cost of the independent labels

Use three independent labels at each root, as in [Positive §2](../overlap_adjoint_20261205/SharpResonance/positive.md). A root is a site and a chirality. With \(m\) occurrences, the additional label multiplicity is \(3!/(3-m)!\) for \(m\le3\). Let \(B(t)\) sum the absolute readings of these resolved words with the label multiplicities, the ordered divisor \(j!\) and radius \(t\). [exact_mask](TargetThinColours/Optimal.lean) identifies this price with the maximum over all measurable complex multipliers of modulus at most one, allowed to see the whole link field, the order and the tuple of roots. The constant multiplier one attains it.

For the same Wilson weight, opposite seam, coupling, cutoff and vacuum, write \(R(t)=Z_t/Z_0\) for the real centered mass ratio. At every \(t\ge0\) we prove
\[
       R(\sqrt[3]{6}\,t)\le B(t)\le R(3t).
\]
The lower dilation is optimal for the **local multiplicity** comparison. The proof retains one common vacuum even on configurations where the massless fermion weight vanishes. See [mass_bounds](TargetThinColours/Absolute.lean) and [sharp_local](TargetThinColours/Inflate.lean).

## Use in construction

At each fixed period let the lattice sizes \(N\) tend to infinity. The existence of a radius \(0<t_N\le1\) with subexponential \(t_N^{-1}\) and \(B(t_N)\) is [equivalent](TargetThinColours/Witness.lean) to the corresponding existence statement with \(R\). In the direction from \(R\) to \(B\), divide the radius by three. The [array theorem](TargetThinColours/Array.lean) uses the integral of the absolute envelope on the same `OneArray`. It compares separated words to sufficiently large fixed projections for boundedness and for convergence along the given subsequence to the same proposed limits.

The remaining inputs include an interacting bound at a suitable radius, the bare realization and local span, control of physical observations and mixing entries, and the scale and subsequence hypotheses. The identities here concern the scalar vacuum with no retained output slots. They do not supply the retained ket estimate, the renormalization group bounds or an unconditional construction. No score change is proposed.

[Work claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8310528300) for [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap. Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra and Gemini Neon research cross-checks on public inputs.

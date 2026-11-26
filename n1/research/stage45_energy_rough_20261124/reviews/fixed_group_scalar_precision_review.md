# Independent review of the fixed-group scalar precision

**24 November 2026, America/Los_Angeles. Human operator: Li Botao.**
**Reviewer: ChatGPT GPT-6 Astra Pro, independent scope/review agent.**
This is a separately attributed AI mathematical review, not human
acceptance. Task `stage45-energy-rough-20261124`,
[Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
bounded child of Issue 72. Immutable scientific input:
`8316bf4e302d1e3c734f433907e174c983628666`.

## 1. Verdict and relation to the earlier reviews

**Pass at the stated complete compact-cut and flat-terminal precision
scopes.** I independently read
[fixed_group_scalar_precision.md](../background/fixed_group_scalar_precision.md),
SHA256
`d109e15d0631cfb800dea7fdd0d5ca84cd60a7950536d9d76746e4e21f6d1d97`,
and the cited original normalized-kernel, positive-cut, positive-reference
and full free-Hessian proofs. I checked the new local transfer identity,
complete ancestor extraction, unequal coupling weights, full Hessian
upper bound, original support rank and positive forest moment.

This review is a separate addendum to the four earlier frozen reviews.
Their original scope excluded the scalar-history precision investigation,
which was then read-only. The new theorem now supplies a fixed-group
flat-terminal reference input. No earlier proof or review has been
silently expanded, and no complete milestone is established by this
addition.

## 2. The actual kernel, scalar factors and coupling weights

The proof uses the original arithmetic average of all 81 transports and
its exact Haar normalizer. The inequality

\[
4(t-q)\le V_{g_i}\le4(1-q)
\]

holds on the whole real compact domain, including a canceled average.
The full constants
\([e^{4/g_i^2}/Z(4/g_i^2)]^{4V_{i+1}}\) remain in the literal density
identity. No normalizer has been replaced by a local chord approximation.

Multiplication of the action by \(g_{\max}^2\) makes every original
positive-action coefficient at least one. The surplus coefficients are
retained positive terms. The physical lower Hessian bound is therefore
\(h_L/g_{\max}^2\); in starting-coupling units it is
\(h_Lg_0^2/g_{\max}^2\). The upper bound retains
\(g_{\max}^2/g_{\min}^2\). No bound on consecutive running-coupling
ratios is assumed.

The initial reserve \(\gamma S_W\), with \(\gamma=c/2\), is supplied
by the original positive-atom identity. It survives the original finite
localization. The entire omitted tail remains with its exact negative
sign in the interaction when that finite reference is used.

## 3. Noncommuting transfer and the exact positive identity

The old weighted filling column is 1134. Thus the new thin-link bound is

\[
\frac4{81}\,1134\sum_p s_p=56\sum_p s_p=28S_W(U).
\]

I checked the nine-face noncommuting filling with the explicit order
added during review: transverse rows \(0,1,2\), and horizontal positions
\(2,1,0\) inside each row. Each factor is conjugated by the path up
the left boundary and then across its row. Adjacent cancellation first
gives the three strip boundaries and then the complete side-three loop.
The aligned tiles use each fine plaquette at most once in the relevant
orientation. Periodic coincidences keep their original occurrences.

The four-edge triangle and the six plaquette incidences per coarse edge
give 96. Consequently

\[
4\frac92+96\cdot28=2706,
\qquad
36+\frac{384}{81}\,1134=5412.
\]

The second identity makes every remaining fine-plaquette coefficient in
equation (12) nonnegative. Expanding that equation cancels the thin
plaquettes, all thin-link discrepancies and all averaged-path
discrepancies exactly. It leaves
\(2706S_W(U)+96\sum_aV_{g,a}-S_W(U')\), with complete local supports.
This is stronger than a global energy inequality and supplies the
actual positive atoms required for cuts.

## 4. Complete history and absolute on-site extraction

The hierarchy identity (14) retains every intermediate Wilson action
and original potential with its exact coefficient. Its kernel remainder
is bounded below by

\[
1-\frac12-\frac{96}{5412}=\frac{435}{902}>0.
\]

The one-step positive decomposition gives the relative on-site
coefficient \(\gamma/(3408\,5412^i)\) at history level \(i\).
The passage to an absolute coherent staircase is an exact telescoping
of matrix differences in the nested root frames. It is not an identity
for logarithms or an assumption that an intermediate field is stationary.

Every chain has at most \(k\) relative differences. Every parent has
27 boundary children, so each relative difference belongs to at most
\(k27^{k-1}\) chains. Retaining the full chain bracket in (18) gives
the total column bound \(k^2 27^{k-1}\). The exact leftover coefficients
in (22) are nonnegative, and the resulting absolute on-site coefficient
is

\[
2h_L=\frac{\gamma}{3408\,k^2\,146124^{k-1}},
\qquad 146124=5412\cdot27.
\]

Every new atom retains the whole chain, all actual intermediate
variables and its terminal link. Since the equality is atomwise,
arbitrary permitted cuts retain this absolute on-site term. A summed
ancestor estimate alone would not have justified that conclusion.

## 5. Full cut Hessians and their upper bound

At a flat terminal field the coherent history is flat, including
arbitrary allowed holonomies. Every positive atom has zero value and
gradient. Its complete real Hessian is therefore positive semidefinite.
The Hessian of the retained term
\(2h_L\|1-\exp(iu^a\sigma^a/2)\|^2\) is exactly \(h_L I\), giving
the stated lower bound on all history coordinates after every cut.

For the upper bound, the cited full-field comparison gives
\(H_j\le16(2/\pi)^{-12}I\). The normalized-kernel upper inequality
may be differentiated at its common zero minimum. Its complete
quadratic form is bounded by the average squared difference between
the coarse field and the three transported fine increments. The exact
path count and the squared two-term triangle give

\[
2\|A_{i+1}\|^2+\frac29\|A_i\|^2.
\]

Summation over the retained history, with the terminal field fixed,
gives \(20/9\). This verifies the complete bound

\[
h_L I\le H_{\rm history}^{\rm cut}\le H_{\rm history}\le
\frac{g_{\max}^2}{g_{\min}^2}
\left[16(2/\pi)^{-12}+\frac{20}{9}\right]I.
\]

The lower bound is valid for each fixed chosen grouping, uniformly in
starting depth and compatible volume. Its explicit decrease as \(k\)
increases is consistent with the existing accumulated-history
small-eigenvalue witness. No gap uniform in arbitrary total history
length is asserted.

## 6. Original support ranks and the full forest moment

The exact number of real nonforest history coordinates per terminal
cell is

\[
732\sum_{i=0}^{k-1}81^i=\frac{732(81^k-1)}{80}.
\]

The positive removed matrix is supported on the actual union of
deleted scalar-atom footprints. Its rank is bounded by this number
times that union's cell count. A bounded collar requires the stated
finite initial localization; the unsplit reference has unbounded atom
ranges and is not assigned a finite collar by its gap alone. Later
Majorana and source attachments do not alter this original scalar rank.

Using the proof's complete upper constant \(B_L\), set
\(p=1+h_L/(2B_L)\). For the actual sum \(V\) of removed positive
Hessian atoms,

\[
H-pV\ge h_L I-(p-1)B_L I=\frac{h_L}{2}I.
\]

Connected overlap components of the original removed supports are
disjoint blocks on which \(V\) is block diagonal. Positive forest
block multiplication preserves
\(C\le(pV+h_LI/2)^{-1}\), where \(C=H^{-1}\), because the right
side is block diagonal on precisely that partition. Consequently

\[
C_T^{-1}-pV\ge\frac{h_L}{2}I,
\qquad
I-pC_T^{1/2}VC_T^{1/2}\ge\frac{h_L}{2B_L}I.
\]

The full determinant identity then gives

\[
\mathbb E_{C_T}e^{p\phi^TV\phi/2}
\le\left(\frac{2B_L}{h_L}\right)^{\operatorname{rank}V/2}.
\]

Only the exact unit eigenvalues outside the rank of the comparison
matrix cancel. All history integration coordinates remain. The estimate
pays the original scalar support and introduces no exterior-volume
factor.

## 7. Independent exact finite replay

I read and independently executed
[verify_fixed_group_scalar_precision.py](../background/verify_fixed_group_scalar_precision.py),
intercepting its certificate write in memory. The generated text was
byte-identical to
[fixed_group_scalar_precision_certificate.json](../background/fixed_group_scalar_precision_certificate.json).
No authored file was changed by the replay. The verifier SHA256 is
`236b97f1a5179cd63398e47ffc928b645c8c7ddf567d741ece4308dfaa9de50b`;
the certificate SHA256 is
`f029094dce4e5ea2728c48d5318cf734a72f9cb6b10e53b01ae5f4cb74cc9fd2`.

For coarse periods one, two and three, the program checked 588 formal
noncommuting rectangle identities, all 5,292 face occurrences and
95,256 actual straight-path edge occurrences. Its word reduction
cancels only adjacent inverse occurrences. It never commutes distinct
links. The checks retain the exact tile multiplicity one, plaquette
incidence six, fine path multiplicity three and 27 boundary children.

The complete ancestry cases are \((k,\text{terminal period})=(1,1),
(1,2),(2,1)\). They include every nonforest link at every retained
level: 24,156 starting links and 30,744 relative-chord occurrences.
The further rational checks cover the allocation identity for
\(k=1,\ldots,20\) and 210 nonnegative leftover coefficients.

These finite checks substantiate the explicit noncommuting words and
actual small-period geometry. The all-volume energy, positive-cut and
Gaussian conclusions rest on the analytic proof reviewed above. This
program does not verify a curved stationary map, generated-input
membership or the Majorana/source algebra.

## 8. Scope and unchanged gates

The compact action and cut identities hold on every real terminal
background. The Hessian and Gaussian statements require a flat
terminal field. At a curved coherent staircase, nonnegative atoms
need not have zero value or gradient, and positivity does not imply
positive Hessians after centering. The required whole-history relative
comparison, exact compensation and complete stationary composition
remain separate obligations.

The theorem supplies the stated fixed-group flat-terminal scalar
positive-cut precision input. It does not prove a normalized rough
physical insertion bound, the generated scalar coefficient-energy
conditions, complete output-to-next-input membership, or the physical
critical trajectory and source normalization. Those statements do not
follow from the reference gap.

I also checked the new scalar-precision paragraphs in the packet
[README](../README.md). They give the same exact transfer and gap,
the physical \(g_{\max}^{-2}\) normalization, the full width ratio,
the original history-coordinate count and the flat-terminal limitation.
The README explicitly treats this review as a separate addendum and
retains the unproved curved, rough-charge and generated-input conditions.

**The addition earns zero new milestone points; the accepted route
scores remain 25 / 26 / 40.**

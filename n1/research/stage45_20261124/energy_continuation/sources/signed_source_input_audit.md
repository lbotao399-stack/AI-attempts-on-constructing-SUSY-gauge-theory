# Pinned signed-source inputs and their normalization scope

24 November 2026, Pacific date. Human operator: Li Botao.
AI reviewer: ChatGPT, GPT-6 Astra Pro, source agent.
Parent: Issue 72. This audit imports no scoring changes.

The following are direct reads of the specified public source revisions.
They are separate from the new local good-compression and Berezin
attachment proofs. No concurrent task directory was edited.

## PR86: actual signed magnetic contacts

Read [the complete source at 374981d89e6b3d8f507ba6155529a9525410190b](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/374981d89e6b3d8f507ba6155529a9525410190b/n1/research/wilson_signed_magnetic_contact/README.md).

The domain is the original Wilson theory with \(N\ge3\),
\(0<g\le1\), and the entire real mass interval
\(|m|\le1/2592\), including both signs. Its same-slice spatial
gauge marginal is positive despite the signed spacetime Pfaffian.
The pressure comparison uses the exact constant
\[
 D=\log[9^6e^{18}(1-1/2592)^{-6}].
\]
For every spatial clover plane its stated two-sided bound is
\(c g^2\le\langle|F_{ij}|^2\rangle_m\le Cg^2\), with the explicit
upper estimate
\[
 \langle|F_{ij}|^2\rangle_m
 \le \frac{16}{\beta}(D+\tfrac32\log2),
 \qquad \beta=4/g^2.
\]
The normalized Dirac-equation contact of the full supercurrent
with its magnetic probe is the actual negative scalar
\(-\langle M_B\rangle_m I_4\). With both sources divided by \(g\),
its magnitude is bounded above and below independently of the
cutoff. Bounded spatial spectators are admitted for the traced contact.
The proof keeps the additional probe-variation term; it does not
claim its cancellation in the complete Ward identity.

Sections 6--7 also control the joint law of the three spatial clovers
divided by \(g\), and finitely many disjoint spatial points at the
same time, by a Gaussian relative-entropy bound. This yields
same-slice tightness and nondegeneracy, with the displayed dependence
on the number of marked points. It does not identify their continuum
connected correlations or transport arbitrary multitime gluino
insertions.

These results can be used at their actual mass and same-slice scope.
They supply neither a coefficientwise norm for an arbitrary rough
spacetime Berezin polynomial nor the missing physical multilevel
source dictionary.

## PR89: electric law and one signed temporal moment

Read [the complete source at c1d537708042d4b96cd1ae297a070bdf06e07c67](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c1d537708042d4b96cd1ae297a070bdf06e07c67/n1/research/wilson_signed_electric_flux/README.md).

On the same real domain, its actual electric representation
measurement has probability law \(Q\). Relative to
\[
 p_\beta(l)=(l+1)^2\frac{2e^{-\beta}I_{l+1}(\beta)}{\beta},
\]
the exact pressure/cube comparison gives
\[
 D_{\rm KL}(Q\Vert p_\beta)\le3(D+9\log11).
\]
For an elementary temporal plaquette, with
\(u_p=1-\operatorname{tr}_{\mathbf2}U_p/2\), the original oriented
spacetime expectation obeys
\[
 -(4+2D/\log2)\le\beta\langle u_p\rangle_m\le2.
\]
The second displayed quantity is signed. It cannot be used as a
Markov bound for a rough-event indicator in the signed spacetime
law. The positive electric measurement and the original signed
plaquette insertion have different proved uses.

The source explicitly leaves temporal clover-square and mixed
gluino insertions to further estimates. They are the active scope
of Issue90 and are not duplicated by this continuation.

## PR53: simultaneous critical-window cofactor comparison

Read [the complete cofactor note at 092c9c7f927597f95352c0433c7549a3b147bb6f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/092c9c7f927597f95352c0433c7549a3b147bb6f/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contractive_cofactors.md).

Its bordered-determinant argument bounds all original complementary
cofactors simultaneously, including singular fibers and full saturation.
After its auxiliary comparison it states
\[
 \frac{Z_{\max_k t^kF_k(m)}}{Z_m}
 \le\exp[Cnd(1+N^3d^{3/2})].
\]
For the stated logarithmic running, \(|m|\le M/\beta\),
\(d=(2M+2)/\beta\), and \(t=1/\beta\), the remaining loss is
\(\exp[C_MN^4/\beta^{5/2}]\). This is an actual signed-normalization
comparison on that mass window, but its displayed loss is extensive.
It is not a cutoff-uniform finite-physical-volume source bound.

The present proof does not use its auxiliary spatial spectral
construction or change any physical mode space. Its relevance here
is the exact all-cofactor scope and the still explicit extensive loss.

## Consequence for the current task

The positive transfer arguments do not authorize replacing a signed
source history by its absolute history weight. In particular the
generic transfer/CAR shortcut ruled out in PR87 is still unavailable.
The PR80 physical scalar/source norm obstruction is unchanged.

The new local result instead uses the complete rough Berezin
polynomial, including its zero empty coefficient and nonzero saturated
coefficients, and inverts only the separately proved good compression.
The actual scalar compact charge, original fine-current transport,
critical trajectory, and full signed terminal normalization must be
joined on the same physical measure before complete C14 acceptance.

## Refreshed PR80: fixed-terminal sign and exact final-kernel normalization

The earlier PR80 source-metric obstructions remain. A new continuation at
[ab7d5c1ea7550aa66f78f729cc6800caf2927723](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ab7d5c1ea7550aa66f78f729cc6800caf2927723/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/signed_reference_kernel_normalization.md)
uses the existing terminal reference normalizer to prove
\[
 1\le\frac{Z_{\rm abs,ref}}{Z_{\rm ref}}
 \le\frac{1+\tfrac12\sqrt{g/g_*}}
          {1-\tfrac12\sqrt{g/g_*}}\le3,\qquad 0<g\le g_*.
\]
This is a fixed incoming reference-volume theorem, uniform in
repeated-free depth. Every positive normalized gauge kernel preserves
the full joint scalar variation mass. The same bound therefore applies
to bounded scalar spectators of the complete gauge history at that scope.

For a full original source polynomial with its actual complete norm
bounded by \(B_{\rm source}\), the full-history event estimate is
\[
 \left\|Z_{\rm ref}^{-1}
      \int\mathbf1_E\,P\,d(\text{complete signed history})\right\|
 \le A_{\rm terminal}B_{\rm source}
                   \Pr_{\text{actual positive scalar history}}(E).
\]
It uses every complementary Pfaffian, including full saturation,
before the positive scalar integration. The scalar average-sign bound
alone is not substituted for those source minors. The actual
ultraviolet-transported polynomial must still meet its complete norm test.

The exact last normalized kernel has upper/lower ratio
\(\exp(32V_{\rm out}/g_{\rm last}^2)\).
Strict positivity of the completely fermion-integrated outgoing
gauge marginal is established on the narrower interval
\[
 0<g\le g_*\exp[-64V_{\rm out}/g_{\rm last}^2].
\]
That marginal is distinct from the empty coefficient of a density
with retained Majorana fields. Setting \(g_{\rm last}=g\) does not
make this condition follow by taking \(g\) small. The reference
volume and positive last width remain genuine parameters.

For the original Wilson member only, the note also proves the
static-charge comparison
\(Z_{\rm static}/Z_{\rm physical}\le3^{r+1}\), where \(r\) is
its actual external adjoint-charge count, on the fixed-volume source
interval. It requires the complete operator realization of each
insertion and does not invent one for an unverified coherent sum.

The same head's
[Ward-root certificate packet](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ab7d5c1ea7550aa66f78f729cc6800caf2927723/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/ward_mass/README.md)
and its
[independent scope review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ab7d5c1ea7550aa66f78f729cc6800caf2927723/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/ward_mass/independent_review.md)
distinguish the certificate method from its executed example.
The executed example has one complete SU(2) Haar variable and twelve
Majorana generators, with all 4096 source subsets checked.
The original four-dimensional Wilson channel compiler, its reality
justification, and a physical-period root certificate remain unexecuted.
Conditional finite-period search termination retains the strict leading
assumptions and volume-dependent source window. It is not B08 completion
or a cutoff-uniform renormalized trajectory.

The later PR71 head
\(9936bbf2469acf8295cfacbb925a3bef6c35e0a1\) is a separately
reported fixed-depth zero-width full-history continuation.
The finite-width canonical-input calculations in the present packet
retain their own proofs and hypotheses; they are not identified
with that different limit.

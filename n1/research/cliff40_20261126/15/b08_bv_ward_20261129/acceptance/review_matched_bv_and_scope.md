# Independent review of the matched BV coefficient and physical scope

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
Human operator: Li Botao. This is an internal AI analytic review, not
external human refereeing or formal proof-system certification.
The reviewer did not author the BV proof, the root trajectory note,
the legacy-domain audit, or the PR 220 contact cross-check reviewed here.
The reviewer authored the separate contraction-cost calculation; this
review is not counted as its independent review.

Scientific input: PR 219,
`cf04f3e55e27f4948e592b68417876e33a29ad59`, tree
`9a43dba02d745ee335ab9bdf45a4da23f3d2e754`.

## 1. BV convention and coefficient

I independently checked the local left-derivative convention against
the odd Hamiltonian derivation. The Majorana-antifield term must have
the relative minus sign in the displayed even Hamiltonian. With that
sign, its BV bracket acts as the original `Q_xi`, and its BV Laplacian
is the actual Haar/Berezin divergence. The bosonic link part of this
divergence vanishes by the adjoint color trace, and the Majorana part
vanishes because its variation is independent of the Majorana field.

The global operator is a density-induced divergence on the whole odd
cotangent bundle. The noncommuting link frame has
`[X_a,X_b]=-epsilon_(abc)X_c` for the repository's left multiplication
derivative. The displayed quadratic-antifield correction has the
corresponding sign. In particular it acts on the ordered product
of two odd link antifields with a minus structure-constant term.
Dropping this term would make the square of the operator nonzero;
the exact quaternion-polynomial countercheck detects that error.

The external ghost `xi` is commuting and antiperiodic. The independent
source `eta` is odd and stands on the left of the odd original probe,
so the exponent is even. Its first ghost/probe coefficient is exactly

\[
e^{-S_{\rm total}}
\bigl[(Q_\xi S_{\rm total})\chi_a(0)-Q_\xi\chi_a(0)\bigr].
\]

The first sign comes from moving the odd action variation past the
left odd source; the second comes from the graded variation of the
source itself. With two left odd sources the coefficient has the
additional ordered sink/probe minus sign. The full two-source formula
retains both insertion derivatives. It is not used to discard their
contacts merely because a subsequent Berezin integral may have odd
total field degree.

The original full action variation contains both its linear and
point-split cubic terms. The fermionic action variation has the
displayed minus sign before `lambda^T C(Q_xi D_W)lambda/2`; moving
the odd link variation to its prescribed position produces the
positive ordered cubic coefficient. Both orientations of each
hopping derivative remain. This exactly matches the original source
law, including its polynomial Pfaffian minors on kernel strata.

## 2. Haar/Berezin integration and the original cut

The zero-antifield integral of the BV Laplacian is a sum of full
Haar and Berezin total derivatives. Compactness and the complete
Berezin cycle therefore make the coefficient integral zero. This
step uses the original measure and no vacuum chart or alternative
quantum density.

For `xi` supported on the original slice `t=N/3`, all original probe
clover endpoints lie at times `N-1,0,1`. For `N>=36` its contact
vanishes by disjoint support. The calculation first retains the
entire contact and only then applies this support fact. The
antiperiodic summation-by-parts sign gives the original centered
difference. Both original spinor traces therefore produce

\[
s_i+b_i+m c_i=0,\qquad i=1,2.
\]

At period 36 the marked transfer representation retains unmarked
arc lengths 22 and 10, with four additional marked steps. Their
total is exactly 36. The two independent histories in products
of integrated amplitudes remain independent.

The complete mass and coupling responses are also correct:
the Pfaffian insertion, differentiated source coefficients, and
partition normalization all remain. In particular the original
cubic coefficient is `1/beta`, whose derivative is `-1/beta^2`.
The argument does not divide through a physical background
Pfaffian at a zero crossing.

I ran the exact BV checker independently in isolated, bytecode-free
mode. Its full deterministic output matches the supplied receipt.
It passes eleven scientific method groups and one separate
provenance group. This replay does not evaluate the original
physical gauge integral.

## 3. Root trajectory and legacy-domain audit

The root calculation correctly distinguishes the identically zero
integrated Stokes coefficient from the nonzero unintegrated Wilson
breaking. Algebraically the unchanged physical numerator is

\[
P=m\widehat\delta+\widehat b_1\widehat\tau_2
                       -\widehat b_2\widehat\tau_1.
\]

Thus the first-ghost coefficient alone is not a new mass-selection
condition. The exact BV pushforward preserves the physical
amplitudes; without an estimate for the retained center and error,
its identity cannot certify a small original quotient.

The audit of existing BV files is accurate at the stated scope:
`joint_bv.md` concerns a periodic vacuum germ with a Lie-algebra
potential; `finite_volume_quantum_bv.md` makes local quantum-density
choices based on that joint action and has volume-dependent
quantum estimates; `rigid_susy_qme.md` uses the native periodic
four-corner regulator. None supplies the missing global original
thermal Wilson quantum master data. The root correctly leaves
additional ghost-sector divergence coefficients as extra data to
construct and match, rather than claiming an impossibility theorem
for every enlarged BV theory.

## 4. Read-only PR 220 contact cross-check

I independently fetched the cross-check source at commit
`75d13e5d1a19dd5830762c0c648e2f8fa5a73e82`; its Git blob is
`0ad89eb4047e6af1365b79f8e38a4416ef30ed5a`.
The source is not a scientific parent of this packet.

The displayed spatial-block identity follows by separating the
two original temporal hopping terms from `D_W`. The separated
Berezin equation removes only its `D_W lambda` pairing, leaving
the original field minus the complete temporal neighbors. The
boundary row supplies the complementary neighbors. Their sum is
the original source, not zero. A subsequent Haar derivative must
retain the derivative of the linked coefficient and the full
four-gluino density response. The root cross-check states exactly
that limited conclusion and imports no mixed-sign bound or tuning
claim from PR 220.

## 5. Decision

The reviewed finite coefficient theorem, contact signs and scope
claims pass. They establish a matched finite-regulator method result
with the original physical data. They do not establish a vanishing
finite Wilson QME, an actual signed integrated center, determinant
exclusion at a candidate mass, or the required tuned family along
`beta_N=4 log N`. The separate acceptance decision must therefore
award zero new completion credit.

Frozen file identities and the independent replay are recorded
separately; later changes require renewed review of the changed
bytes.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.

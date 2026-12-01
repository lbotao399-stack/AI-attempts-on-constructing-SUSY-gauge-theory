# Independent review of the complete free W4 packet

Human operator: Li Botao. Reviewer: GPT-6 Astra Pro, `closure_audit`, separate from proof author `/root`. This is internal AI review, not a different model family or external human refereeing. The exact reviewed author-file hash and replay status are recorded in `review_receipt.json`.

**Mathematical disposition: pass at the stated flat-field, complete-operator scope.** The packet proves a useful free supplier and explicitly leaves the full W4 criterion and all construction milestone scores open. No score change is approved by this review.

## 1. Sources and checks

I read the complete `free_invariant_family.md`, independently checked equations (1)–(29), and read the relevant original note 15 formulas Q5, Q6 and Q6′ at PR124 pin `17afe8b9a789252b287ff4faab11af546ad16052`. Its exact Git blob is `e1a695158d0d8dc34b9537e7fa439afc77c68f79`. The canonical acceptance remains `82be13a88f2fc0b8f30fa39f2201da0fc538b63f`.

The established continuum-block family is correctly attributed to Bietenholz and Wiese, [hep-lat/9510026, equations (2.10)–(2.12)](https://arxiv.org/pdf/hep-lat/9510026). I opened and checked those equations. Their additive propagator parameter corresponds to this packet's `1/(2a)`; it is not the same numerical parameter as the route's Gaussian precision. The current proof rederives the present rescaling and does not import a nonperturbative interacting theorem from that paper.

| Part checked | Independent calculation and conclusion |
|---|---|
| Exact map, (1)–(3) | The retained-field rescaling multiplies the Dirac operator by three. The covariance contact is `1/(3a)`, and its full repeated sum is `(1−3^{−j})/(2a)`. All 81 aliases are necessary at each substep. The odd centred digits compose to the entire centred block of side `3^j`. |
| Invariant family, (4)–(7) | Parseval supplies positive weights summing to one. Multiplication of the discrete block filter with a continuum image filter gives the image indexed by `ell+3n`, and the continuum inverse contributes precisely the cancelling factor three. The output mass coordinate is `3 mu`, while the continuum kinetic parameter is fixed. |
| Lattice coordinates, (8)–(12) | The continuum mass coordinate and the literal lattice scalar coefficient are distinct. The scalar coefficient is `z mu/[1+z mu/(2a)]`; the literal kinetic coefficient is `z/[1+z mu/(2a)]²`. The stated repeated rational maps and exact nonlinear differences agree with the full alias formula. The actual thermal lattice has no zero-momentum mode; these are coordinates of the continuous symbol. |
| Complete remainder, (13)–(18) | Subtracting the whole covariances cancels the contact and leaves a convex sum, giving exact norm factor `3^{−j}`. The Wilson-to-continuum resolvent estimate, filtered-continuum estimate and contact sum give `1/2+(7 pi+pi²)/12`. Multiplying by the actual two Dirac operators gives the full bilinear bound with factor six. No operator term or spinor channel is discarded. |
| Signed reference gap, (19)–(24) | The massless covariance real part is exactly `1/2`. The full inverse identity gives the stated kinetic lower bound. The small-/large-momentum split gives real-mass derivative bounds below nine and at most 512, respectively. The stated negative-mass window leaves exactly half the massless fluctuation gap. |
| Exact Wilson-orbit gap, (25) | The covariance real part is at least `1/3` after one or more steps. Its norm is bounded by `1/2+pi/(2|p|)` because every fine alias has length at least `|p|/3^j`. The inverse real-part identity and the same block inequality yield `4/(729 pi²)`, independently of depth and volume. |
| Full axial defect, (26)–(29) | Every continuum inverse anticommutes with `gamma_5`; its contact produces the exact reference identity. For the actual Wilson input the complete scalar defect coefficient is between zero and one. Its full alias average is retained, giving the exact defect expression and norm bound `9·3^{−j}`. |

For the flat block inequality used in the gap, I also checked a direct finite-block argument. The three-site path Laplacian has eigenvalues `0,1,3`; the four-dimensional product block has first nonzero eigenvalue one. The constant mode is exactly measured by the coisometric block average. Thus the block variance is bounded by the internal-edge energy, which is already stronger than the factor 27 used in the packet. At a thermal seam the flat signs are removed inside each centred block by its local sign change; the same signs remain in the full gradient operator. This confirms the particular flat inequality needed here without asserting the unreviewed all-background or repeated effective-operator claims of note 15.

## 2. Exact constants and order of quantifiers

The two nontrivial rational inequalities in the real-mass proof are

\[
\frac{33}{128}\left(1+\frac1{576}\right)\frac{192}{191}
=\frac{6347}{24448}<\frac12,
\qquad
8\left(\frac{192}{191}\right)^2
=\frac{294912}{36481}<9.
\]

The massless reference fluctuation gap is `1/[54(2+pi)²]`. Multiplying the signed-mass window by the derivative constant gives

\[
512\frac1{55296(2+\pi)^2}
=\frac1{108(2+\pi)^2},
\]

exactly half that gap. The constants are fixed before the thermal volume and substep count. The mass window must hold at every current scale: the exact map multiplies the continuum mass by `3^j`, so a fixed nonzero negative initial mass cannot remain in the same bounded window for arbitrarily many steps. The critical free mass zero does remain there. The author states this restriction correctly.

The independent supplement `complex_mass_holomorphy.md` proves more than real Lipschitz dependence: on the complete complex-mass disk `|mu|≤1/256`, the full Dirac symbol is bounded by `126/47`, uniformly in real momentum and thermal volume, and is holomorphic in the interior. Its small-momentum proof cancels the principal covariance pole before inversion and retains matrix order. It makes no complex-momentum assertion.

## 3. Why the real covariance norm must not be renamed a locality norm

The warning in Section 4 of the author note is essential. In fact the actual critical Wilson input provides a sharper obstruction to a holomorphic covariance-remainder claim. Keep `a=z=1`, and subtract the reference covariance from the full Wilson covariance.

On a single coordinate axis, the entire one-dimensional image sum can be evaluated by differentiating the Parseval identity:

\[
4\sin^2(t/2)\sum_{n\in\mathbb Z}(t+2\pi n)^{-3}
=\frac12\cot(t/2).
\]

Both covariances on `p=(t,0,0,0)` are therefore exactly

\[
\frac12 I-\frac i2\gamma_0\cot(t/2).
\]

Their difference is zero on each coordinate axis. On `p=(t,t,0,0)`, the exact Wilson covariance instead is

\[
\frac{1}{2[1+\sin^2(t/2)]}I
-\frac{i(\gamma_0+\gamma_1)\cot(t/2)}{4[1+\sin^2(t/2)]}.
\]

The principal image of the reference covariance is

\[
\frac12 I
-\frac{i(\gamma_0+\gamma_1)}{2t}
\left[\frac{\sin(t/2)}{t/2}\right]^4.
\]

The norm of all its remaining images is at most `t²/(6 pi)`. Their contribution divided by `t` tends to zero. Evaluating the exact trigonometric limit gives

\[
\lim_{t\to0}\frac1t
\left\{
\frac{\cot(t/2)}{4[1+\sin^2(t/2)]}
-\frac1{2t}\left[\frac{\sin(t/2)}{t/2}\right]^4
\right\}
=-\frac1{12}.
\]

For example, putting `x=t/2`, this is the limit of

\[
\frac{x^5\cos x-\sin^5x(1+\sin^2x)}
{8x^6\sin x(1+\sin^2x)};
\]

the first nonzero derivatives at zero are the seventh: `7! (−2/3)` and `7! 8`, giving `−1/12`. Therefore

\[
\lim_{t\to0}\frac{
D_W(0;t,t,0,0)^{-1}-D_{0,1}(t,t,0,0)^{-1}}
{t}
=\frac i{12}(\gamma_0+\gamma_1).
\]

The covariance difference has zero derivative along each coordinate axis but a nonzero derivative along their diagonal. It is not differentiable at zero and cannot belong to a holomorphic momentum-strip space. This does not rule out spatial locality of the Dirac operators themselves, and it does not negate the proven complete real-momentum contraction. It identifies precisely why an interacting locality norm must be supplied separately.

## 4. Scope review against the frozen ledger

The free calculation is a genuine bounded supplier: an explicit reference family, exact coordinate response, an admitted negative-mass interval, complete inverse/Dirac remainder contraction, and a free axial compatibility calculation. The full W4 task also demands a covariant background extension and the norm suited to the actual interacting class. Those parts remain open.

Accordingly this packet does not close B08, C14, C15, C16, C17 or C18. In particular, the interacting soft-mass renormalization condition, physical critical source normalization, complete generated interaction bounds, common trajectory and final Berezin normalization are not consequences of these free identities. The exact Schur covariance calculation also does not erase the Pfaffian factors in the physical density.

Finite replay, when recorded in `review_receipt.json`, checks algebraic and full-matrix identities on its declared finite inputs. The analytic bounds and all-depth quantifiers are justified by the proofs above and in the author note, not by sampled finite lattices. The nine-file live-ledger provenance and arithmetic checks are separately frozen in `../ledger_audit/` and remain unchanged.

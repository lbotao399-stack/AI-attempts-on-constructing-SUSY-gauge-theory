# Joint conditional Haar reduction of the complete linked Ward pairing

29 November 2026, America/New_York. Human operator: Li Botao.
Integration author: ChatGPT, GPT-6 Astra Pro, `/root`.
Scientific authors: `/root/conditional_haar_block` and `/root/connected_current_estimate`.
Separately tasked nonauthor internal AI reviewer: `/root/conditional_block_acceptance`.
This is internal AI review, not external human refereeing or formal proof certification.

Task `cliff40-15`, [Issue 149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), original Wilson–Majorana B08.3.
Input [PR 220](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/220),
commit `75d13e5d1a19dd5830762c0c648e2f8fa5a73e82`,
tree `ba328d444276770825d98f8260fb210a4b04d7ca`.
The independent QME comparison and mass-response lanes are neither imported nor modified.

**Result.** A joint block containing both marked slice stars and both thermal arcs gives an exact connected representation of the ordered kernel/source errors and the entire linked source. Its bare charged factors have zero conditional gauge mean. Their full source contractions survive. A matched Haar identity relates the actual whole linked pairing to a complete force-current cancellation at the same physical denominator. These are exact signed reductions; no smallness estimate for the integrated remainder or new scored leaf is proved.

## 1. Original family and full current

Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\tag{1}
\]

All original gauge links, all `6N^3` canonical modes and all `2^(6N^3)` occupations remain analytically. The periodic gauge boundary, antiperiodic fermion seam, integrated temporal holonomy, both Majorana source orders and original half-average of conjugate source placements are retained. The actual denominator is

\[
\boxed{
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
}
\tag{2}
\]

Both arcs, both link orientations and electric–magnetic interference remain in every comparison. No restriction is inserted between charged factors. The exact contact recombination from PR 220 remains an input; it returns the original source and does not estimate it.

## 2. Joint block and exact charged centering

The block contains every link incident on the complete marked slices `0,t`, together with one complete temporal column around the circle. Each marked vertex is interior: all its incident links are integrated. The exact counts are

\[
\text{block links}=10N^3+N-4,
\qquad
\text{touching Wilson plaquettes}=18N^3+6N-24.
\tag{3}
\]

Every plaquette crossing the fixed exterior is retained. The positive conditional reference contains only the original Wilson gauge weight. The complete fermion exponential and both ordered sources stay inside its signed integrand. Division is only by the positive gauge conditional normalizer, at each fixed exterior and **inside** the final exterior integral.

The transported paths `U_l,W_l,V_l` use the original temporal links into the same central frame. An interior endpoint gauge rotation preserves the conditional gauge law and rotates their differences in the fundamental representation. Consequently

\[
\begin{aligned}
\int_{\mathrm{block}}dU_{\mathrm{block}}\,
e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}(W_l-U_l)&=0,\\
\int_{\mathrm{block}}dU_{\mathrm{block}}\,
e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
(W_l^{-1}-V_l^{-1})&=0.
\end{aligned}
\tag{4}
\]

The center element `-I` at one endpoint already proves (4). The traceless based linked coefficient, its complete covariant Wilson/divergence/curl coefficients and the magnetic clover likewise have zero conditional gauge mean by their adjoint transformation law. The source-bearing contraction is gauge invariant and is not forced to vanish.

The [conditional proof](conditional/joint_conditional_haar_identity.md), equation (11), applies the exact two-copy covariance identity to **both** ordered errors in PR 220. Its copies share the same exterior. The complete boundary-dependent source, opposite spatial current sum, full fermion density and source order occur in each copy. The two disconnected products vanish by (4), in their original matrix orders. No signed source expectation is used as a denominator.

The same block and copies are used for both orientations and source placements, and for the transported derivative and magnetic complement before taking an estimate. Equations (12)–(13) of that proof give the resulting connected representation of the entire linked source. The exact exterior response, equation (16), retains the conditional normalization covariance and the derivative of the full Wilson–Majorana density.

## 3. The actual native source and its Haar response

For the Ward identities in this section, the inherited source-polynomial notation `mathcal O` has the following explicit value: the **entire** linked source, not either individual kernel error. The outgoing bond is `e=(x,i)` and incoming bond is `b=(x-e_i,i)`; the contracted spinor index b is distinguished by its position.

\[
\begin{aligned}
\mathcal O_a={}&
\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
\sum_{x,i<l,j}(\gamma_i\gamma_l)_{ab}F_{il}^{,j}(x)\lambda_b^j(x)\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]
\lambda_b^j(x).
\end{aligned}
\tag{5}
\]

Every field in (5) is the original field at the original marked strip. The complete clover and four output spinors remain. The middle density is restored by the original full source map, with both of its Majorana orders.

The inherited [full-current completion](../b08_linked_native_20261129/orientation/complementary_orientation_current_completion.md), equations (9)–(12), identifies this mark as the native remainder plus `(1-I_2/I_1)` times the complete current. Thus the original signed native ratio equals the ratio for (5) minus `1-I_2/I_1`. At the prescribed coupling the already controlled scalar offset lies strictly between zero and `3/(8 log N)`. This exact offset does not bound the remaining linked ratio and earns no additional credit.

With the original `T_k=-i sigma_k/2`, the central spatial Haar derivatives give

\[
\begin{aligned}
\sum_k(L_{e,W}^k)^2[(U_e-W_e)(V_e^{-1}-W_e^{-1})]
&=\frac34(U_eW_e^{-1}+W_eV_e^{-1}),\\
\sum_k(L_{b,W}^k)^2[(U_b^{-1}-W_b^{-1})(V_b-W_b)]
&=\frac34(U_b^{-1}W_b+W_b^{-1}V_b).
\end{aligned}
\tag{6}
\]

Using the original electric normalization and all four magnetic leaves,

\[
\sum_{e\text{ central spatial},k}(L_{e,W}^k)^2\mathcal O_a
=-\frac34\sum_x\chi_a^E(x)
-3\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
\sum_x\chi_a^B(x).
\tag{7}
\]

This is a derivative of the bare source polynomial, holding the gluino fixed. It is not the derivative of its complete density-weighted source operator. Integration by parts against the full density therefore retains the complete gauge force and the quadratic fermion force. The latter, together with the two original linear sources, is the four-gluino term.

The full four-dimensional Haar derivative has a further exact identity. Each actual long rectangle contains six distinct original links and has eigenvalue `-9/2`; each adjacent or magnetic leaf contains four and has eigenvalue `-3`. The opposite current has disjoint gauge support and contributes another `-3`. Thus

\[
\begin{aligned}
\sum_{f,k}(L_f^k)^2
\left[\mathcal O_a\sum_y\chi(0,y)^T\right]
={}&-\frac{15}{2}\mathcal O_a\sum_y\chi(0,y)^T\\
&+\frac32\sum_x\left[
\chi_a^E(x)+\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
\chi_a^B(x)\right]\sum_y\chi(0,y)^T.
\end{aligned}
\tag{8}
\]

Here f runs over the original four-dimensional links. In particular (8) is not the Laplacian of the smaller conditional block: the spatial links on the neighboring slices also contribute. The proof follows their exterior response before the final integration. It does not identify the previously calculated unrelated insertion at `-6` with the native remainder.

The original action is

\[
S_{\mathrm{total}}=\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)
+\frac12\lambda^TC D_W(m)\lambda.
\tag{9}
\]

First integration by parts, applied to (8), gives the exact signed identity

\[
\begin{aligned}
&\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
\mathcal O_a\sum_y\chi(0,y)^T\\
={}&\frac15\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
\sum_x\left[\chi_a^E(x)+\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
\chi_a^B(x)\right]\sum_y\chi(0,y)^T\\
&-\frac2{15}\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
\sum_{f,k}L_f^k\left[\mathcal O_a\sum_y\chi(0,y)^T\right]
\left\{\beta L_f^k\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)
+\frac12\lambda^TC(L_f^kD_W(m))\lambda\right\}.
\end{aligned}
\tag{10}
\]

Both marked sources are differentiated where their gauge support occurs. Every forward and backward Wilson hop and the fermion seam remain. Equation (10) uses no inverse Dirac matrix, Pfaffian division or force-square replacement. It retains the original four-gluino contribution. Applying the original spinor readout and conjugate-placement half-average gives the same physical-cut pairing as (2).

## 4. What the connected comparison actually supplies

Interior gauge averaging centers each open factor in (4), but its complementary full source rotates in the dual representation. Averaging their **contracted** covariance therefore restores the same original color contraction. The fundamental cross-Casimir contributes `3/4`; its inverse contributes `4/3`:

\[
\frac43\,\frac34=1.
\tag{11}
\]

There is no beta-dependent suppression in (11). This is an exact gauge-orbit identity for the complete source pairing, not a counterexample to a possible physical relative bound. The adjoint whole-source contraction has the analogous exact cancellation of its Casimir factors. Gauge-invariant loop and source fluctuations remain to be estimated.

Equation (10) identifies a concrete alternative formulation of the missing estimate. Its force pairing, plus `3 I_2(beta)/(2 I_1(beta))` times the magnetic–complete-current pairing, must cancel `3 N^3 Z_N c_2(t)/2` with a quantitatively controlled residual. The whole linked ratio is exactly `-2/15` times that residual divided by (2). All three contributions must remain together; no bound on the magnetic or force term separately is assumed.

The [comparison manuscript](comparison/physical_orbit_covariance_and_residual.md), equation (10), gives this equality at the prescribed `beta_N=4 log N` and keeps the original two-copy/exterior response. It also distinguishes the completed-current norm in (2) from averaging the squared norm of an unsewn conditional source: those operations remove different interference terms and are not interchangeable.

No smallness bound for that force-current cancellation has been proved. Existing positive-cut current moments act on the already formed current column and do not automatically control the source-bearing expression in (10). The present reductions neither prove nor disprove the required physical estimate.

## 5. Original acceptance

The physical numerator signs, actual admissible mass sequence and sufficient original controlled residual remain open. The full interacting `N=36` integral was not executed. The ledger, criteria, weights and both assessments are unchanged:

\[
\boxed{\frac{1011}{25}+0=40.44},\qquad
40.45-40.44=\frac1{100}.
\tag{12}
\]

The requested hundredth is not an original scoring leaf. The separate review assesses only the stated exact results and the remaining full-current comparison. No new acceptance requirement is introduced.

## 6. Verification and review

Author executions passed **five plus two equals seven exact check groups**, using Python 3.12.14 and SymPy 1.14.0. Their declared receipts are [the conditional checks](conditional/joint_conditional_haar_checks.json) and [the comparison checks](comparison/physical_orbit_covariance_checks.json).

| Group | Exact executed scope |
|---|---|
| Original block and path geometry | At `N=36`, 466592 block links, 840000 touching plaquettes, both arcs of lengths 12 and 24, and 54 ordered path/support checks. |
| Ungauged frame and centering | Both fundamental/inverse orders, all three adjoint colors and all 24 plaquettes incident on an interior vertex. |
| Ordered two-copy identity | Both errors in the free noncommutative algebra, four complete payload positions, and the disconnected terms required without centering. |
| Exterior and Berezin response | Exact normalization covariance and a complete four-generator Grassmann fixture with all six antisymmetric quadratic entries and both odd source orders. |
| Actual native Haar response | Both bond orientations and all three generators, central and full-link coefficients, and the complete force residual; omission of the opposite-source response is detected. |
| Complete-payload orbit covariance | 96 original common-frame path equalities, eight ordered regroupings and 100 full-payload covariance equalities for both link orientations and both source orders. |
| Contracted Casimirs | Fundamental and adjoint orbit reconstruction, exact cross-Casimir constants and rejection of a false uncontracted scalar replacement. |

The comparison's symbolic payload entries represent the completed Berezin source; they are not a choice of fermion occupations. Its finite SU(2) average is used only for exactly matched fundamental/adjoint first moments and invariant contractions. The finite Grassmann fixture checks the complete response on its declared algebra; it is not substituted for the original full-volume fermion integral. The `N=36` calculation enumerates geometry only.

The [separate nonauthor AI review](reviews/distinct_acceptance_review.md) records independent read-only replays and freezes the seven scientific files it reviewed. Its additional independent geometric enumeration and all replays add no new primary groups. Finite checks do not execute the interacting lattice integral or prove cutoff-uniform smallness.

The [source registry](source_registry.json) pins 36 inherited scientific and acceptance inputs. The read-only packet runner verifies the immutable input bytes, frozen packet, review hashes, dedicated workflow and append-only discussion boundary, and captures the declared receipt writes during replay:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_joint_haar_block_20261129/verify_packet.py --replay
```

Hosted results, the exact submitted commit and checkout provenance are recorded in the pull request after execution. Bookkeeping regression tests remain separate from the finite mathematical checks and scientific acceptance.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.

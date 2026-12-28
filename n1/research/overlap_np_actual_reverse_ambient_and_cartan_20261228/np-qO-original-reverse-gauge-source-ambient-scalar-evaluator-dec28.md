# Finite exact ambient-scalar evaluator for the original reverse gauge-only marked source

This is a practical mathematical reduction for the particular already registered gauge-only forward terminal observation and its reverse-source numerator at fixed coarse argument. It uses the actual original auxiliary predictor law and canonical bra. It does not instantiate the selected physical parameters, calculate the full spinful marked columns, or replace the paired-reference fit with a different normalization.

## 1. The two predictor records must not be conflated

Primary exact inputs are November continuum-yang-mills-theory.pdf blob 693327be07b624cd7c98344da10f6c6bab533fbb, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, §7.1 pp.36–38 (selection probabilities, deterministic minimizing branch, shared local tags and normalized independent noise), and §8.7.2(8.35). Mixed Density overlap_mixed_density_dec25.md blob d9614d156fe8705e2ec60d5159c7d216ebeb1789 §2(3) gives the exact product likelihood; Integrand overlap_occupied_integrand_dec24.md blob 2d7533f6e81eb64d8a9b608248764072445d4367 §1 preserves the canonical bra on every fine ket. Birth overlap_division_birth_dec25.md blob 170603305e81144c98941902622042c53fb9ad61 §1 gives the exact finite pullback dependency/choice law.

The actual original conditional bond density in unit quaternion coordinates is
\[
 k_\tau(u,q)=c_\tau e^{\tau u\cdot q},\qquad
        c_\tau=e^{-\tau}/Z_\tau,\quad |u|=|q|=1,\quad
        \tau=\beta_{s+1}\kappa_{\rm noise}.
\]
At retained fine V, a full realized predictor record \(\xi\) has the original conditional law \(\pi(d\xi\mid V)\), including all normalized frame/bond choice likelihoods and their physical-site sharing. It is chosen before the bond innovations, as established in §7.1. Repair law for unused outputs is normalized and factors exactly as in the cited Birth theorem.

Recall the registered terminal observation A of a coarse gauge-only probe, pulled back to the fine scalar \(B_f(V)=E[A(U')\mid V]\). If this scalar is integrated again through the actual reverse marked step, at fixed newly drawn coarse U the source already averaged its own future predictor record \(\xi'\), while the reverse coarse likelihood uses another predictor record \(\xi\). At fixed V these are two independent draws of the **same original conditional predictor law**, with correct sharing inside each record. This is not a replacement law for any original measured U: it is the exact finite representation of the registered fine scalar multiplied by the original coarse likelihood. They are not necessarily equal on hard fallback branches. The deterministic minimizing branch ignores the tag with exact likelihood one; there they yield the same predictor on the observed bonds. A one-record shortcut is exact only for a source using the same held predictor record in its observation or on this deterministic region. This distinction is vital for exact cutoff formulas.

## 2. Canonical scalar generating function with ambient bond coordinates

Fix any finite admitted period and cutoff, level pair s+1→s, actual τ>0 and the actual prior fine history. Let \(d\nu_f(V)\) denote its unnormalized gauge marginal after the canonical fine empty bra; previous tags/links are integrated with their original weights and can instead be retained as conditioning/observation coordinates. In the original zero-mass unmarked state this is a finite nonnegative measure of strictly positive total mass, since the original microscopic p0≥0 and all previous auxiliary likelihoods are normalized. This is the canonical scalar marginal, **not** the paired reference wedge scalar used to fit a coupling at fixed output. The same algebra works undivided with a complete already-formed fine spectator W inserted, replacing \(d\nu_f\) by its signed/complex scalar coefficient measure; positivity-dependent estimates below then need its variation bound.

Let B be the actual finite set of positive coarse bonds on which a terminal gauge probe depends, including every guard plaquette edge and every output repair instruction window (unused unrelated bond densities integrate to one). For \(z=(z_b\in\mathbb R^4)_{b\in B}\), define a finite moment-generating scalar
\[
 {\cal G}_B(U,z)=
 \int d\nu_f(V)\int\pi(d\xi\mid V)\pi(d\xi'\mid V)
 \left[\prod_{\rm all\ coarse\ b} k_\tau(U_b,Q_b(V,\xi))\right]
           \exp\!\left(\sum_{b\in B} z_b\cdot Q_b(V,\xi')\right).
                                                                    \tag{1}
\]
The coarse U is the actual argument of its reverse marked density. The extra predictor draw is only for the already folded source; the physical fine prior and gauge measure are unchanged. Set \(F(U)={\cal G}_B(U,0)\), independent of B. It equals the actual original unmarked canonical scalar density at coarse U, because the unused second draw integrates to one and the canonical bra is unchanged on every input ket. At finite cutoff F(U)>0 for every U (positive kernel and nonzero prior). This assertion is about the scalar marginal, not pointwise division of the fine Pfaffian on a singular stratum.

The generator (1) is entire in z at fixed U, by the unit quaternion bound and finite prior integral. In particular every derivative is undivided and valid at all ranks of the original fine operator. For any polynomial \(P(q')\) in the quaternion coordinates of the observed predictor record,
\[
 {\cal N}_{P}(U)=
   P(\partial_z)\,{\cal G}_B(U,z)\big|_{z=0}                         \tag{2}
\]
is exactly the actual reverse scalar numerator of the registered fine source \(V\mapsto E_{\xi'|V}P(Q(V,\xi'))\). At U on the group, \({\cal N}_{P}/F\) is its actual conditional empty-bra expectation at fixed coarse U; division is only by the positive integrated coarse marginal. For signed fine spectator W, (2) still holds without division. The original unmasked conditional raw clover-square and its noise-minus-deterministic piece are polynomials of degree at most eight in these observed bond quaternions (at most two appearances of each shared edge), including deterministic inverse edges by linear quaternion conjugation. Use the exact signed clover sums and moment coefficients of the reviewed original noise calculation. The scalar at identity and all numerical stencil normalizations multiply (2) in their original form. This gives a finite exact route to the full raw two-curvature reverse numerator without a separately coded marked fine integration.

There is also a one-record ambient scalar extension, useful on the deterministic good branch or for an observation on the actual held predictor record. For \(u_b\in\mathbb R^4\) on B and ordinary group U on other bonds, put
\[
 {\cal F}_B(u;U_{B^c})=
 \int d\nu_f(V)\int\pi(d\xi\mid V)
    \prod_{b\in B}c_\tau e^{\tau u_b\cdot Q_b(V,\xi)}
    \prod_{b\notin B} k_\tau(U_b,Q_b(V,\xi)).
\]
The same normalization cτ is frozen, even when u is off the group. On the group this equals F(U); off the group it is a finite auxiliary source evaluation, not a new normalized probability law. A same-record polynomial numerator is \(P(\tau^{-1}\partial_u){\cal F}_B|_{u=U_B}\). For (1) on the deterministic original good branch in fine V, one has the exact shift
\[
 {\cal G}_B(U,z)={\cal F}_B(U_B+z/\tau;U_{B^c}).
\]
This equality on the fine good branch does not authorize deleting the two-record distinction on any hard branch. If one evaluates the whole expression over all fine histories, retain (1) or separately keep the exact bad-record difference. For example for a bounded monomial P with \(\|P\|_\infty\le1\), its conditional expectation numerator difference between same-record and two-record is bounded by \(2 F(U)\) times the actual posterior probability of any nondeterministic predictor choice on B; no bound for that fixed-U posterior probability is deduced merely from a global fine flag probability.

## 3. Deterministic central-source finite differences, with an explicit relative error

At fixed U use the actual positive unmarked law. For a monomial in (2) of degree k, let \(i_1,\ldots,i_k\) denote its (bond, quaternion-coordinate) positions; they may repeat. Let e_i be the associated unit ambient z direction and use dimensionless h>0. The product of central differences gives the exact finite response
\[
 {\cal D}_{h;i_1\ldots i_k}(U)=
 \frac1{(2h)^k}
 \sum_{\sigma\in\{-1,1\}^k}
       (\prod_j\sigma_j)\,
 {\cal G}_B\!\left(U,h\sum_{j=1}^k\sigma_j e_{i_j}\right).
                                                                    \tag{3}
\]
By substituting (1), including repeated coordinate positions, it equals the unnormalized actual expectation of \(\prod_j \sinh(h q'_{i_j})/h\) under the original reverse law. The normalized difference from the intended monomial numerator obeys the finite deterministic error
\[
 \frac{\big|{\cal D}_{h;i_1\ldots i_k}
       -\partial_{i_1}\cdots\partial_{i_k}{\cal G}_B(U,0)\big|}
      {F(U)}
 \le \left(\frac{\sinh h}{h}\right)^k-1 .                           \tag{4}
\]
Indeed for real a∈[-1,1], \(\sinh(ha)/h=a\,f_h(a)\) with \(1\le f_h(a)\le\sinh(h)/h\) and the continuous value one at a=0. Multiply these factors; the error is bounded uniformly before integrating the original positive conditional measure. This is valid for every actual τ, without a weak-coupling expansion or a nonzero local fine Pfaffian assumption. In the same-record one-variable extension use physical ambient steps h/τ in u, with derivative prefactor τ^-k, giving the same formula. If the source polynomial is \(P=\sum_\alpha c_\alpha q^\alpha\) of degree ≤k_max, sum the right side of (4) against \(|c_\alpha|\), with the individual degrees. Coefficients here include the exact physical source normalization factors and their signs; cancellation is optional for this upper bound.

If all scalar evaluations in (3) have certified absolute error ≤\(\epsilon F(U)\), their normalized contribution to the error is at most \(\epsilon h^{-k}\) by the absolute finite sum. In practice use ordinary interval arithmetic on G values and a positive denominator enclosure for F. Additional denominator error is bounded by that directed interval ratio. The analytic bound
\[
 e^{-\sum_b |z_b|} F(U)\le {\cal G}_B(U,z)
                  \le e^{\sum_b |z_b|}F(U)
\]
follows directly from unit q′, so absolute tolerances may also be expressed relative to each scalar evaluation. A finite choice of h makes (4) arbitrarily small, then sufficient certified scalar precision pays the amplification. The procedure may be expensive for degree eight, but it is a precise deterministic numerical reduction with no unknown marked inverse. In the presence of a signed fine spectator replace F in the absolute error bound by the corresponding actual total-variation scalar (or a rigorously supplied source norm). Do not transfer positivity automatically to a spinful marked coefficient.

## 4. The literal guard and output repair can also be supplied without a marked fine integrator

For a bounded coarse observation \(A(U'_B,\zeta')\) using only the actual finite bond set B and its own original output repair frames/instructions \(\zeta'\), the reverse numerator of its normalized forward pullback has the exact local formula
\[
 {\cal N}_A(U)=c_\tau^{|B|}
       \int_{\prod_{b\in B}SU(2)}\!
           \left[\int A(U'_B,\zeta')\,d\lambda_{\rm rep}(\zeta')\right]
             {\cal G}_B(U,\tau u'_B)\,dU'_B .                       \tag{5}
\]
If the original repair field reads additional incident bonds, enlarge B to the actual whole window. The normalized unused instruction restrictions are integrated once exactly as in Birth §1. The formula is just the original normalized bond kernel of the source predictor record \(\xi'\) multiplied into the numerator at the actual reverse U, and regrouped as the added ambient source in (1). It applies to the actual Borel output guard and raw/repaired clover function, not only a smooth approximation. No derivative of its flag indicators is needed. For a **same-record** scalar defined before the choice averaging, the analogous formula uses \({\cal F}_B(U_B+u'_B;U_{B^c})\) instead of \({\cal G}_B(U,\tau u'_B)\). Keep the correct record convention.

The positive normalized factor in the integral (5) is bounded by \(Z_\tau^{-|B|}\): from (1), \({\cal G}(U,\tau u'_B)\le e^{\tau|B|}F(U)\), canceling \(e^{-\tau|B|}\). Thus for bounded A the integral can be approximated at finite cutoff by averaging independent probability-Haar draws U′ and original repair instructions, assuming scalar evaluations \({\cal G}/F\) are supplied with certified errors. For example if \(|A|\le A_*\) is real, the range is bounded by \(A_* Z_\tau^{-|B|}\), and Hoeffding gives statistical halfwidth \(A_* Z_\tau^{-|B|}\sqrt{2\log(2/\delta)/n}\) at confidence \(1-\delta\); handle real/imaginary parts separately if complex. This bound is often impractically large, and is a statistical error bound, not a deterministic gauge-integration theorem. Polynomial cases should use (2)–(4) instead. No scalar evaluation of the actual selected F or G is supplied by (5) alone.

## 5. What is newly reduced, and what is still required

Equations (1)–(5) identify the finite actual reverse scalar numerator of this gauge-only registered source with a finite set of ambient-source evaluations of the unexpanded original canonical scalar (polynomial case), or a finite local coarse integral thereof for the original guard/repair. The extra directions are bounded linear functions of the original normalized predictor quaternion records in the same fine marginal. They do not require another source-specific exterior marked integration or a division by a local fine Pfaffian. They also avoid differentiating hard selection tests; selection stays in the finite normalized law. Only a complete registered source with a terminal canonical bra is covered. A spinful source producing retained slots, a paired reference wedge scalar read, or an overlapping coarse spectator uses its own original joint source and generally cannot be identified with this scalar evaluator.

The actual remaining finite numerical input is now precise: certified values of the original **canonical** coarse density and its finitely many ambient predictor-source extensions \({\cal G}_B(U,z)\) in the same actual fitted prior/period, with distinct predictor records on hard branches. The existing unexpanded scalar/wave fit uses paired reference ket quantities, not automatically F or G. No such selected-state array of scalar values has been found to run the evaluator; it would entail the actual fine gauge ensemble and verified dependence on the selected fit. The formulas do not make that ensemble effective by themselves, nor identify the original reverse Columns short numerical extraction from every fixed-U unexpanded scalar coefficient. They are an exact new finite integral reduction for the specific actual gauge-only observation. No numerical physical qO coefficient, uncentered finite part, or grade claim.


## Reproducibility and independent review

The portable check_np_reverse_ambient_scalar_finite_differences_dec28.js uses a finite positive rational-quaternion/tag fixture and directed binary64 exponential intervals to compare exact monomial moments with the product-sinh formula and the direct central shifts. Both degree eight and repeated coordinate positions are tested. It also explicitly distinguishes the two-record mean from the one-record mean at fixture τ=1 and τ=10. These are arithmetic fixtures, not values of the actual selected fine prior or stiffness. Independent 944math replay passed all 16 directed checks, including the distinct same-record and conditionally independent record regressions. Independently accepted §§1–5 with the exact two-record binding, positive undivided canonical scalar convention, central-difference relative bound, normalized local guard/repair integral, no posterior flag estimate from a global fine probability, and no paired-reference or selected-state numerical fit. Independent model-family review, not external refereeing.

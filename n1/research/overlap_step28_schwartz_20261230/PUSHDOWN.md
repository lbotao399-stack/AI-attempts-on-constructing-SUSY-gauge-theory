# A single conditional source for both link variations

[Exact Haar reduction](REDUCTION.md) · [Two equations](EQUATIONS.md) · [Wilson force](FORCE.md) · [Centered equations](CENTERED.md) · [Separated comparison](SEPARATED.md) · [Transport](TRANSPORT.md) · [Mixing](MIXING.md) · [Verification](VERIFY.md)

Fix a finite volume. Write $U$ for the fine gauge field, $V$ for
`Paper.fermionLinks` and $A$ for a Grassmann-valued external
observable. Here the retained variable is $V$ alone. Every fine
mark, including an external forward plaquette and any clover inside
the variation, is inserted **before** the conditional integral.

[The tree formula](TREEHAAR.md) realizes the same law by independent
free links and vertex matrices at every prescribed $V$. It removes
the vertex integral for marks invariant under anchored gauge changes.

## Two coordinate systems, one conditional law

On each disjoint pair of fine links write $V=U_1U_2$. Use either
$(U_1,U_2)=(VS^{-1},S)$ or $(T,T^{-1}V)$. All unused fine links
retain their Haar coordinates. These [charts](ChargeLimit/PushChart.lean)
give exactly the original joint integral upon integrating also over
$V$. [`commute`](ChargeLimit/PushFlow.lean) identifies the coarse
turn at fixed spectator with the appropriate fine turn. The first
chart holds the second link fixed for a left derivative. The second
holds the first link fixed for a right derivative.

For **each** fixed $V$, the substitution $T=VS^{-1}$ and independent
resampling of the redundant links give identical laws on the full
fine field [`one_law`](ChargeLimit/PushLaw.lean). This pointwise
result makes both derivatives applicable to the same function along
the entire group orbit. We denote the common integral by $E_V$.
Its definition uses normalized Haar before introducing the density.

[`coeff`](ChargeLimit/PushIntegral.lean) defines the integral in
the finite exterior algebra through a basis and proves commutation
with every complex linear functional. [`mean_coeff`](ChargeLimit/PushMean.lean)
and [`total`](ChargeLimit/PushTotal.lean) prove respectively the
two chart formulas and recovery of the entire polynomial upon
integrating over $V$.

## Undivided formulas

Let $w$ be the density of a `Paper.Weight` smooth in the sense of the
article. Use $D_e$ for either oriented derivative, as in the
[two equations](EQUATIONS.md). Write
\[
 \begin{aligned}
 G(V)&=\operatorname{gaussian}(C D_{\rm ov}(V)),&
 K_e(V)&=\operatorname{form}(C D_eD_{\rm ov}(V)),\\
 W_A(V)&=E_V[wA],&
 H_{e,A}(V)&=E_V[(D_e w) A],\\
 F_A(V)&=E_V[wG A],&
 P_{e,A}(V)&=E_V[wG A\,\operatorname{force}_e].
 \end{aligned}
\]
`force` here is the logarithmic derivative plus the even form,
before the overall minus of the response. For smooth $A$,
\[
 \begin{aligned}
 F_A &= G W_A,\\
 D_e W_A &= H_{e,A}+ W_{D_e A},\\
 P_{e,A} &= G(H_{e,A}+W_A K_e),\\
 D_e F_A &= G W_{D_e A}+P_{e,A}.
 \end{aligned}
\]
These equalities use the same cut as the corresponding microscopic
integral. [`derivative`](ChargeLimit/PushDerivative.lean) differentiates
under the integral by a finite-volume bound on each coefficient over
the full orbit. [`pushdown`](ChargeLimit/PushAction.lean) handles
the full Gaussian. [`product` and `differentiated_action`](ChargeLimit/PushWeight.lean)
separate the density derivative and the pair-form derivative.
No estimate uniform in volume is needed here.

The marginal $E_V[w]$ is positive precisely when at least one fine
realization over $V$ has positive density. In this case $V$ is
regular. At a zero marginal all four marked integrals above vanish
and the two displayed derivatives exist and vanish, by
[`mass_iff` and `flat`](ChargeLimit/PushZero.lean). There is no
ratio of conditional moments.

For a literal separated word $A$, [`separated`](ChargeLimit/PushPhysical.lean)
identifies $P_{e,A}$ with the **actual derivative** of $F_A$.
It also does so at coincidence for the incoming variation.
[`differentiate`](ChargeLimit/PushPhysical.lean) keeps the source
derivative at arbitrary contacts.

## What must be estimated

[The local force bound](FORCE.md) controls the density derivative
inside this action for every tame mark and every linear coefficient.
It includes explicit exponential costs for simultaneous bad coarse
plaquettes with two reduced-coupling conditional masses on the right.

[`gauge_row`](ChargeLimit/PushLink.lean) gives the weighted link response
as the signed half-sum of $-P_{e,A}Y_{i,a}$, with the spin factors
on the right. For the clover spin variation with coefficients $h_{sa}$,
[`spin_row`](ChargeLimit/PushSpin.lean) gives
\[
 -\sum_{s,a} G W_{h_{sa} A}\,
         \operatorname{slopeForm}(C D_{\rm ov})_{xsa}.
\]
The current column is $G W_{A J_i}$. [`breaking` and `equality`](ChargeLimit/PushBreaking.lean)
combine these three sources with the backward lattice difference,
then take Berezin and Haar integrals and divide by the common
[vacuum integral](ChargeLimit/PushWilson.lean), which is nonzero
for every legal Wilson cutoff. Equality to the original signed
readings holds for arbitrary profiles [`reading_eq`](ChargeLimit/PushReadings.lean).

[`Push.value`](ChargeLimit/PushFitted.lean) uses the fitted current
of [the two-column calculation](MIXING.md). With $q$ the transported
pivot ratio and $\lambda$ the same common rescaling as in that current,
it chooses the two equation coefficients $(-\lambda q/2,-4\lambda)$.
These implement $x-qy$ for $x=-4 E_H$, $y=E_L/2$.
The [response sign calculation](ADAPTER.md) includes both the generator
conversion and the minus on the force, with an exact identity retaining
the differentiated fermion form. The nonlinear estimates are separate.
[Ordered readings are independent of the two coefficients](ChargeLimit/PushReadings.lean)
after signed integration at each cutoff.
[`estimate_iff` and `orders`](ChargeLimit/PushFitted.lean) transfer the
relative smallness test of these coarse readings to the previous
fitted-current criterion, with the same hypotheses.

To conclude restoration for the physical sequence one still needs
the numerical marked estimates on this joint source, calibration
and signed limit control. The identities supply no independence
of marks after weighting and no bound on the full marked return.

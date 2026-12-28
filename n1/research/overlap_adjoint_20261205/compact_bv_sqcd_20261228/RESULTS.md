# From a compact lattice integral to supersymmetry identities

A short guide to the construction for [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). This is an author-side research proposal on the adjoint half-overlap route. The [full index](README.md) gives the individual proofs, counterexamples and replay commands.

**Three conclusions are useful at different scales.** A compact gauge integral and its full source algebra can be defined for every compact Lie group. For vectorlike matter, the limit of small scalar mass can be dominated by fields going to infinity along flat directions. A global supersymmetry ghost organizes the contact terms needed to test whether supersymmetry survives the continuum limit. The contact estimates are an additional analytic problem.

| Question | Answer in these notes | Scope |
|---|---|---|
| Can I write the integral for another group? | [Yes, including a quotient or disconnected group](regulator.md), with actual representations of the group. | Finite lattice |
| Can I normalize it? | The one-gluino sign-kernel vacuum is positive. With squarks there are several [different prescriptions](massless.md). | Read the mass and coupling conditions |
| What happens in massless SQCD? | [Escape exponent](higgs_limit.md), [meson and baryon laws](mesons.md), and [chiral responses](sqcd_pole.md) across [all flavor ranges](sqcd_two.md). | Squared scalar mass sent to zero first |
| Can I include the original fermion sources in BV? | [Yes](summed_bv.md), even over zero modes, with a nonzero SUSY master defect. | Exact weighted identities |
| Can I pass to four dimensions? | Free limits, and [conditional interacting pure-color and Higgs-sector results](phase_continuum.md). | No general interacting continuum SQCD theorem |

## 1. Build the model

Choose a compact Lie group $G$, a faithful unitary representation pricing its plaquettes, and a real orthogonal matter representation $W$ of dimension $n$. Take periodic links on an even four-torus and the four spin cuts of the reference construction. Use a smooth positive-type plaquette weight supported close enough to the identity in **all** relevant representations. The [shared collar and index](common_index.md) are particularly important when comparing anomalies of several fields.

For pure SYM take one adjoint Majorana. For SQCD add one Majorana in $W$ and a complex scalar $\phi\in W_{\mathbb C}$. Taking the underlying real space of $f$ defining columns of $SU(N)$ gives $n=2Nf$ and the two independent chiral multiplets $Q,\widetilde Q$ in defining and dual representations. The same operation works for a general unitary color representation. It gives vectorlike matter. A single defining quark does not descend to $PSU(N)$, while an adjoint does. For additional examples see [representations](representations.md) and [center backgrounds](center.md).

In the conventions of [Regulator (1)–(9)](regulator.md), the massless spin kernel and the scalar energy at zero superpotential are
$$
 \begin{split}
 D&=\tfrac12(1+\Gamma\,\operatorname{sign}H_{\rm Wilson}),\\
 S_s&=\sum_e\|W(U_e)\phi_y-\phi_x\|^2+
           \sum_x(t\|\phi_x\|^2+g^2|\mu(\phi_x)|^2/2),\qquad
 \mu_a=i\phi^\dagger T_a\phi .
 \end{split}
$$
Here $t$ is the soft scalar mass **squared**, in lattice units. For each principal spinor $\eta$ use the independent normalized algebraic field $X_\eta$ and the sum $L_\eta=\eta+X_\eta$. Use the positive exponent $\eta^T C D\eta/2-X_\eta^T C X_\eta/2$ and the chiral Yukawa interaction on the sums with $y=g/\sqrt2$. The full undivided odd integral is one oriented Pfaffian, including insertions by exterior multiplication. A superpotential adds both a positive scalar gradient energy and the corresponding summed spinor Hessian.

The compact gauge integration and $t>0$ make all fixed polynomial coefficients finite. Vacuum division requires a separate nonvanishing statement. In the original SQCD prescription with no superpotential this follows in particular for all sufficiently small positive $t$ at each fixed lattice and positive couplings by section 2. The [finite heat prescription](heat_action.md) gives a different route with [strict vacuum positivity and reflection positivity](heat_positive.md) under its stated hypotheses. It retains a gauge-dependent normalization and changes the spin kernel. Sending its heat length to infinity requires tracking that normalization.

## 2. What the soft mass regulates

Put
$$
    k=\max_{w\in W}\dim_{\mathbb R}G w,\qquad m=n-k,\qquad
                      R^2=\sum_x\|\phi_x\|^2 .
$$
In the original interacting vectorlike integral with $W\ne0$, zero superpotential and nonzero conjugate Yukawa couplings, the fixed-box result is
$$
       t^m Z(t)\longrightarrow C>0,\qquad
       t^m Z_{\rm abs}(t)\longrightarrow C,\qquad
       tR^2\ \Longrightarrow\ \operatorname{Gamma}(m,1).
$$
Here $Z_{\rm abs}$ uses the modulus after the **entire** odd integration. The last parameter is the rate. In particular the leading divergence survives the Pfaffian phase. The [proof](higgs_limit.md) compares three effects. Large nearly constant squarks restrict the gauge links, the moment potential restricts their normal fluctuations, and the Yukawa rows grow. The first two volume losses cancel the growth of the broken fermion directions. A separate estimate near every lower-rank stratum is needed to justify the resulting power. The surviving directions form the regular part of $\mu^{-1}(0)/G$.

| Matter | $m$ | Principal unbroken group |
|---|---:|---|
| $SU(N)$, $1\le f<N$ defining pairs | $f^2$ | $SU(N-f)$, with $SU(1)=1$ |
| $SU(N)$, $f\ge N$ defining pairs | $2Nf-N^2+1$ | Trivial |
| $SO(N)$, $1\le f<N$ complex fields in the real vector module | $f(f+1)/2$ | $SO(N-f)$ |
| One adjoint of a connected compact simple group | Rank of $G$ | Maximal torus |

For example in $SU(3)$ with a single pair, the limit of $t\widetilde Q_x Q_x$ has a uniform phase and exponential radius of rate $2V$ for $V$ sites. With two pairs the vacuum diverges as $t^{-4}$ and the leading gauge law concentrates on flat links. With three pairs it diverges as $t^{-10}$. The extra direction at equal flavor and color comes from the trace part of the color moment equation. The [explicit distributions](mesons.md) keep it.

There are other orders of limits. With an externally selected [large scalar background](higgs_reduction.md) one may retain charged fields of the stabilizer. In the [matched weak-coupling limit](sqcd_limits.md) the balance of the small coupling, mass and box size matters. A tilted [boundary condition](boundary.md), a [confining superpotential](massless.md) and a soft scalar mass impose different physics. They cannot be exchanged in a Ward equation without changing its force term.

## 3. Detect a sector that the vacuum misses

Write $N$ for the number of colors, $f$ for the number of defining pairs and $\kappa$ for the defining overlap index in the shared collar. Let
$$
    \mathcal D(c)=\det\nolimits_f\sum_x c_x\widetilde Q_x Q_x,\qquad
    \mathcal S_\pm(a)=\tfrac12\sum_{x,A} a_x
           (L_\lambda^A(x))^T C P_\pm L_\lambda^A(x).
$$
The determinant is taken **after** the sum. The bare mesons here have no factor of $t$. In the product of $\mathcal D(c)^j$ with $u$ positive and $v$ negative gluino bilinears, the two [axial rotations](sqcd_phase.md) force $\kappa=j$ and $u-v=(N-f)j$ after the scalar integral at fixed links. Take $j\ge1$ fixed, with only the required handedness of bilinears.

| Flavor range | Factor by which to multiply the normalized moment | Residual integral |
|---|---:|---|
| $1\le f\le N-2$ | $1$ | Pure $SU(N-f)$ with a reduced determinant |
| $f=N-1$ | $t^{-1}$ | $SU(2)$ with one pair |
| $f=N$ | $t^{-5}$ | $SU(2)$ with two pairs |
| $f>N$ | $t^{-[4(f-N)+5]}$ | $SU(2)$ with $f-N+2$ pairs |

For the first row use a single-site determinant at each of the $j$ occurrences. The [limit](sqcd_pole.md) is strictly positive on every sufficiently fine fixed even torus with the stated profiles, including the exact bare coupling. In $SU(3)$ with one pair this needs one meson and two positive gluino bilinears at $j=1$. A smooth seed requires a [separate argument at the fifteen complementary corners](complement_kernel.md).

For the last three rows use the nonnegative smeared profiles of [Positive scalar response](sqcd_response.md) and [Excess flavors](sqcd_excess.md). At each sufficiently fine fixed cutoff the limit is nonzero for generic positive $y$ at fixed $g$. An explicit **additional scalar energy polynomial** gives a strictly positive limit for every $y>0$, including $g/\sqrt2$. Positivity of the ordinary moment at that exact strength is open in general. In particular replacing the smeared determinant by a single-site power at $f=N$ makes this leading coefficient zero by the enhanced two-color flavor symmetry.

The [rank estimate](sqcd_rank.md) explains the threshold. At nonzero index, $N-1$ independent large parallel columns would force all holonomies close to the identity. The surviving large rank is at most $N-2$. The [reduction formula](sqcd_two.md) computes what is left there, including the charged fields, the exact measure of the large moduli, and the reduced complementary determinant. The [Yukawa pairing argument](yukawa_kernel.md) gives a common gauge background with nondegenerate couplings of the required zero modes. This calculation does not impose a quantum constraint on a four-dimensional moduli space.

## 4. Read the global ghost equation

The physical integral still uses compact Haar measure. The gauge ghosts $c_x$, commuting four-spinor $z$, odd translations $\tau^\mu$ and their antifields are formal source coordinates. No new ghost partition function is divided out. Assign all ghosts degree one and each antifield $q_i^*$ degree $-1-\operatorname{gh}(q^i)$ with opposite parity. For parity $p_i$ and reference density $\mu_{\rm ref}$ use
$$
      \Delta F=\mu_{\rm ref}^{-1}
            \sum_i(-1)^{p_i}\partial_i^L
                       (\mu_{\rm ref}\,\partial_{q_i^*}^L F),
       \qquad H_1=\sum_i(-1)^{p_i} q_i^* s q^i .
$$
Only the coordinate density, including Haar, is inverted. For the physical weight $\rho$, lift $H=H_1+H_2$ and insertion $A$, compute $\Delta(A\rho e^H)$. This prescription distinguishes a vanishing vacuum coefficient at a particular gauge field from a vanishing functional on all sources.

For the pure gauge multiplet write $h=\Gamma z$ and $v_\mu=z^TC\gamma_\mu z$. Use the signed spin continuation of the constant $z$ on the fundamental box. At the two endpoints of a link the spin signs cancel in $\ell_{x\mu}=(z_x^TC\gamma_\mu\lambda_x^A)T_A$. The first and second ghost degrees involve
$$
 \begin{split}
   Q_z U_{xy}&=\tfrac g2(\ell_{x\mu}U_{xy}+U_{xy}\ell_{y\mu}),
      \qquad Q_z\lambda^A=\tfrac2g\gamma(F^A) z,\\
   s\tau^\mu&=2v_\mu,\qquad
      H_2=\tfrac12\sum_{x,A}\lambda^{*T}_{x,A}
                             (4h_x h_x^T)\lambda^*_{x,A}.
 \end{split}
$$
The global spinor is commuting, so its quadratic coefficient tests the supercharge anticommutator. The last term is fixed by the first derivative of the full spin symbol. It contributes the gluino equation insertion that is needed for the on-shell algebra. The [matter table](matter_bv.md) adds the moment to the gluino shift and a separate Hessian $-8(z_+z_-^T+z_-z_+^T)$ for the matter spinor. The gauge part of the master identity is exact. For [the full lattice source](bv.md), the term linear in $z$ differentiates the actual collar, links and spin action. The quadratic coefficient tests the residual of the square after the translation and equation terms. Independent [local profiles](profiles_bv.md) have additional terms. These are finite breaking formulas. The identity $\Delta^2=0$ constrains the breaking and does not make it vanish.

**Example of a contact.** On a single doubled kinetic block integrate at fixed $L$ and call the resulting exterior polynomial $\mathcal B_D(L)$. For an odd principal source $\ell$ one gets exactly
$$
    \int d\eta\, e^{\eta^T C D\eta/2-(L-\eta)^T C(L-\eta)/2+\ell^T\eta}
      =e^{\ell^T L-\ell^T C^{-1}\ell/2}
                              \mathcal B_D(L-C^{-1}\ell).
$$
The derivative of the shifted polynomial contributes already on one row. On two rows the explicit quadratic contact survives even if the polynomial is constant. Both effects would be lost by simply replacing $\eta$ by $L$. The [unit norm and marked bounds](summed_density.md) hold even at the exceptional eigenvalues zero and one.

The [summed-field source](summed_bv.md) has an exact compact R rotation with $z\mapsto e^{i\alpha\Gamma}z$. Its mixed R and SUSY bracket vanishes. Recovering principal sources needs the explicit shift above and its commutator with $\Delta$. One can instead work directly on the full doubled fields with [the open flavor algebra](flavor_bv.md), or use a [compact lift](compact_flavor.md) on vectorlike matter. The two full-field lifts differ by a local BV canonical transformation. For one real irreducible adjoint there is an obstruction to a periodic, rotation-covariant, uniformly local linear lift on the full pair under the assumptions there. The action on measured fields remains compact.

## 5. Where an interacting continuum enters

For a simple simply connected color group, [Start](simple_start.md) lists the external proofs used from the November gauge construction and the repository's adjoint overlap analysis. The representation affects the small-field bounds, the allowed topologies, the normalization of the flow, and which local source columns can mix. The exact cyclic order is $2h^\vee$. In the trace convention of Start the adjoint constant is $\mathcal C=2(\dim L)h^\vee/\ell_L$ and the running coefficient is $3\mathcal C/(8\pi^2)$, with $L$ now the pricing representation. The [scale estimates](simple_flow.md), [vacuum selection](simple_vacuum.md) and [physical columns](simple_columns.md) are distinct steps before the [positive functional](simple_positive.md), the [supercharges](simple_charges.md) and [physical BV equations](simple_bv.md).

A compact connected group uses a finite central quotient of simple factors and a torus. The [sector sum](connected_groups.md) and the [disconnected construction](disconnected_limit.md) retain the extension and its action on the fields. All interacting factors require their stated prior inputs. These conditional arguments do not assume uniform estimates as the rank of a group grows.

For the unpinned scalar limit one must also inspect the determinant of the broken colors. In the original action it generally depends on the remaining links. The [unit-mass vertex](unit_mass.md) changes the large-field Yukawa coupling and adds a scalar normalization. It cancels this magnitude and leaves a phase. For the defining-pair example that phase is $(|\det M|/\det M)^\kappa$ with $M$ the large meson. The [ghost and antifield rotation](phase_bv.md) and [transported physical products](phase_continuum.md) handle the phase also in nonzero-index sectors. With the stated hypotheses the result for $SU(N)$, $f\le N-2$, is an interacting pure $SU(N-f)$ sector and $f^2$ free neutral chiral multiplets over the scalar modulus. This is a particular order of limits for that modified action.

## 6. Review targets

1. **For a new gauge group**, check the global form, the invariant metric, the cap on each representation, the anomaly congruences and the finite-sector normalization. The [Lie data](lie_data.py) and [operator counts](jets.md) give reproducible examples.
2. **For interacting light SQCD**, the main unsolved task is a common trajectory controlling the scalar potential, Yukawa vertex, vacuum, all physical sources and supersymmetry contacts as the cutoff and volume change. The [matching](sqcd_matching.md), [finite stability](sqcd_stability.md) and [weak-coupling laws](sqcd_limits.md) do not establish that trajectory.
3. **For the original SU(2) problem**, compare the [local Ward rows](local_ward.md) and the [passive spinor estimate](passive_rate.md) with the precise measurement and counterterm domains. The [holomorphic comparison](twist_physical.md) checks two signed leading coefficients on a subcomplex. It does not settle separately marked microscopic contacts at every source degree. The [physical source algebra](physical.md) and [finite BV actions](finite_source_bv.md) retain higher operations, including numerical outputs.
4. **For extended supersymmetry**, the [sixteen-component construction](extended_clifford.md) gives [the classical equation](extended_classical.md), [lattice defect](extended_lattice.md) and [reduction](extended_reduction.md). Extra supercharges in a nonabelian quantum continuum require further estimates.

Run these targeted checks in the directory containing this guide.

```sh
python3 -I -B verify.py bv interactions flavor compact_flavor summed_density summed_bv
python3 -I -B verify.py sqcd_forced sqcd_pole sqcd_rank sqcd_two
python3 -I -B verify.py yukawa_kernel sqcd_response sqcd_excess phase_bv
```

[Full replay and source revisions](README.md#replaying-the-calculations) are available separately. The scripts test finite formulas and sign conventions. The mathematical estimates and the transfer of their hypotheses require review of the argument at each cited step.

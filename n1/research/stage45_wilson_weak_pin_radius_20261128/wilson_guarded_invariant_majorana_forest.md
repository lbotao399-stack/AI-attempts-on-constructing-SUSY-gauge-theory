# Invariant Majorana radius in the actual first-step guarded forest

Keep the first-step bare Wilson operator, the original unit pin and
the physical \(\sqrt3\) normalization. This note extends the
[local compact radius](wilson_local_radius_and_rough_cost.md)
to the actual guarded staircase coordinates of the accepted
[compact component][component]. It then verifies the invariant
projective exterior version of the complete
[Majorana forest][forest] on that first-step reference. Both
retained and original fine Grassmann variables use the same site
radius. There is an explicit extra compact core cost which tends to
zero after the original relative gauge charge is applied. All
classical normalization factors and full source contacts are kept.

The statement is a first-step Grassmann radius and compact-charge
estimate. It assumes the specified rooted interaction envelopes in
the invariant norm at that radius and a bounded full source-map
row. It gives neither a coupling-small envelope for the exact
next-step interaction nor physical signed source normalization.

## The actual guarded composition

In the notation of the accepted [guarded source proof][guards], the
compact variable at a raw real link is its finite-range staircase
value times a real relative link. The actual contour differs by its
guarded absolute stationary displacement \(\chi A(z)\) and by
the prescribed coarse marks and GOOD fine component coordinates.
The exponent \(\chi\) here is the original real guard in
\([0,1]\), with the original fixed local support. It equals
one on the GOOD analytic domain of its defining coordinates. On
the raw compact domain it remains a support-dependent real
coefficient. All arguments of the fixed local staircase and guard
are retained. This is the original relative-coordinate and
guarded contour map in [that proof][guards].

Here are coefficient details that avoid multiplying the strict
real row bound by a stationary composition constant. Use an
original raw real link
\(U_e^0=E_e(0)u_e\) as center, with \(u_e\) the original
compact variable. For a GOOD analytic fine slot use
\(u_e=1\) with the fine relative exponential in the increment.
Each link in the actual guarded map can be expressed exactly as
\(U_e^0\exp(i w_e\cdot\sigma/2)\). The complex logarithm is the
ordinary local logarithm at the identity. Its anchored
coefficient row, including the constant part of \(A(z)\), is
bounded by
\[
 t=C\big(\|A\|_{\rm anc}+\rho_c+r_f\big).
 \tag{1}
\]
Here \(\rho_c,r_f\) are the actual coarse and GOOD fine
component radii. To see this write
\((U_e^0)^{-1}U_e=I+Z_e\) by multiplying the original finite
staircase, the guard times absolute stationary exponential and the
marked relative link. Sum exponential series at the indicated
radii, then use \(\sum_{k\ge1}(-1)^{k+1}Z_e^k/k\) at a
small enough anchored budget for \(Z_e\). Conjugation by the
real link has norm one. Products of increments share the originally
marked link. Their declared supports are their full unions. This
gives (1) with a fixed finite \(C\) for each sufficiently small
final support exponent. The [stationary mean theorem][mean]
provides \(\|A\|_{\rm anc}=O(\delta_c+\rho_c)\), including
the real constant at coarse curvature \(\delta_c\).
The constants and assigned covariance support labels are independent
of volume.

For a raw supported link function, its zeroth link Taylor
coefficient is evaluated directly at the real \(U^0\). Add
the original finite staircase support to every link label. Add
the original guard supports for the increments in (1), and the
actual full supports of all substituted stationary atoms. The
finite enlargement of any raw atom of size \(n\) is at most
\(C_s n\) before adding stationary supports. For suitable
reduced support exponents this costs \(e^{C_s b n}\). On
regions classified by a local good test one may include the
entire fixed test box in the declared row support, costing another
factor at most \(e^{b C_R}\). These factors tend to one as
\(b\downarrow0\) on the zeroth coefficients. The raw
positive-degree link-series contribution is bounded by
\(O(t)\) with the full weight on all substituted supports.
Indeed choose a fixed raw radius \(\rho_0\) with the global
absolute coefficient row bound of the local compact radius.
For each monomial of raw degree \(k\ge1\), attachment at (1)
pays \((t/\rho_0)^k\le t/\rho_0\). This counts each
stationary constant atom, each marked leg, and repetitions in a
single link. Uniformly shrinking \(b\) preserves the spare
exponents needed for all these compositions. No comparison is
made between the exact central mean and an artificially
rescaled field.

For a fixed configuration of the original compact bad labels, consider
a fine site \(x\) farther than a fixed coarse distance \(R'\)
from all original bad cells. Choose \(R'\) so all the raw
relative links relevant to the radius test in the fine box
about \(x\) lie in their original GOOD cells. Along this
box the staircase plaquettes are actual coarse faces or
identity. Its raw real adjoint curvature is at most
\(C(\delta_c+r_f)\) when the GOOD real slots are used, or
\(C\delta_c\) when expanding those slots about zero.
Thus on that set the zeroth raw row contraction follows from
the local compact estimate, including its small signed mass
domain. The support enlargement factor can be made arbitrarily
close to one and (1) arbitrarily small. For the resulting
actual supported guarded mean \(B\), this gives constants
\(\kappa<1\), \(K<\infty\) with
\[
 \sum_{y,Y,\alpha}e^{b|Y|}\,
       \|B_{xy;Y,\alpha}\|\,r^\alpha
 \le \begin{cases}
       \kappa & x\text{ outside the fixed bad-cell enlargement},\\
       K      & \text{all }x .
     \end{cases}                                          \tag{2}
\]
Each supremum in the first case is taken at fixed core labels,
over all real bases with that original local GOOD recipe. The
labels are part of the exact compact partition. Formula (2) does
not differentiate a cut indicator. The all-compact bound comes
from the unconditioned raw bound in the local compact radius
and the same small composition. The same coefficient argument
with the raw row and column inverse decomposition gives bounded
\(\Lambda\) and rooted budgets for the full skew covariance,
and a finite \(H_\eta\) for the shift of the full original
source map when that map has the admitted rooted budget. An
added support has a preexisting anchor, and a fixed spare
positive exponent pays the absolute root sum over anchors.
All these constants can be chosen at a larger exponent and
then used at a smaller one as in the accepted forest.

## Complete replica-safe Gram bound in the invariant norm

Let \(C_{xy}\) now denote the skew covariance block between
two fine sites. Use only the block coefficient row
\(\Lambda\ge1\), including its actual split support
representations. For a vector \(u\in\mathbb C^{12}\)
at site \(x\), put
\[
 f_{x,u}=\Lambda^{-1/2}(C_{xy}^{T}u)_y,qquad
 g_{x,u}=\Lambda^{1/2}e_x\otimes u,qquad
 v_{x,u}=(f_{x,u},g_{x,u}).
 \tag{3}
\]
The auxiliary Hilbert space in (3) uses one full coordinate
space at each site. The norm sum of the individual attached
coefficients in \(f_{x,u}\) is at most
\(\sqrt\Lambda\|u\|\) by the block row bound. Each such
coefficient keeps the support of its covariance atom. The
constant \(g\) uses only the original site. With
\(J=\tfrac12\left(\begin{smallmatrix}0&I\\-I&0\end{smallmatrix}\right)\),
skewness gives
\[
             v_{x,u}^TJv_{y,w}=u^TC_{xy}w .
 \tag{4}
\]
Use the same finite scalar Pfaffian Gram inequality as the
[accepted analytic Gram proof][gram]. Multilinearity in the
vectors lets one expand all actual coefficient choices first.
For \(k\) residual Gaussian factors, the complete attached
Pfaffian coefficient norm is therefore at most
\((2\Lambda)^{k/2}\prod_i\|u_i\|\).
Under positive forest interpolation tensor the two vectors
in (3) with the same real unit replica vector at their vertex;
their coefficient budgets are unchanged. In particular the
bound does not acquire a factor for the number of replicas.

Use the projective exterior norm at each site and the
projective tensor product between sites. Expand every simple
wedge as a list of vectors. A tree derivative deletes precisely
one selected vector slot at each edge endpoint. Thus a vertex
of fine degree \(k\) and incidence \(d\) gives at most
\((k)_d\) ordered assignments, with no extra factor for
spin-color coordinates. A tree edge contracts the two selected
vectors against its actual covariance block atom and uses its
operator norm. Every residual slot at \(x\) can be Gaussian,
a retained shift, or an original-source shift. The scalar
bound per residual slot is
\[
           A_x=\sqrt{2\Lambda}+\kappa_x h+H_\eta ,
 \qquad \kappa_x\in\{\kappa,K\}.
 \tag{5}
\]
Choose a single invariant radius
\(h\ge(\sqrt{2\Lambda}+H_\eta)/(1-\kappa)\).
Then \(A_x\le h\) outside the fixed bad-cell enlargement
and \(A_x\le(1+K)h\) everywhere. Since the accepted forest
first groups overlapping original supports, every selected
compatible vertex family has distinct original fine site
supports. At most twelve slots at any site occur before
replica interpolation and tree deletions. For an original
bad-cell set \(D\), the whole field penalty is bounded by
\[
     (1+K)^{12 c_R |D|},                                   \tag{6}
\]
where \(c_R\) bounds the number of fine sites in the fixed
enlargement of one coarse bad cell. This estimate uses only
the number of original occupied sites. A full interpolation
or an attached path cannot increase that number.

The signs and value of the forest identity are unchanged.
Tree contractions, Pfaffian support choices and external shifts
retain their actual attached supports. Summing the simple
wedge decompositions gives exactly the projective norm version
of the bound. The original residual estimate
\((k)_d h^{k-d}\) is recovered with the explicitly charged
factor (6) for the compact groups. Tree rooting uses the
operator block row and a fixed spare exponent to move roots
through covariance, mean and inherited source supports.
Canonical coefficients can be recovered: at a site their
absolute sum is at most \(2^6\) times its Euclidean exterior
norm at any fixed degree, hence at most \(2^6\) times its
projective exterior norm. The invariant coefficient bound
therefore controls the exact canonical polynomial with a
stated support or radius conversion. There is no such
conversion cost each time the same invariant norm is used.

## Original compact charges and linked gauge integration

A fixed original bad set \(D\) does not constrain a nonrough
auxiliary Gaussian variable after the original GOOD indicators
are expanded. Extend the sharper row estimate (2) before that
expansion. For each \(x\) outside the fixed enlargement of \(D\),
put into the interaction shift only the row
\[
 B_{x,D}^{\rm ext}
 =B_x\prod_{e\ \text{in the actual fine test box of }x}
               \mathbf1_{\{|g\phi_e|\le r\}} .
\]
The product uses only original nonrough physical fine arguments.
Keep original rough compact and dummy Gaussian arguments distinct.
On the unexpanded product of original GOOD indicators this is
the exact row. At \(x\) in the enlargement use the original
compact bounded row. Keep the prescribed extensions of the
covariance and the external Gaussian reference factors. Every
term after expanding the original GOOD indicators uses this
same extended shift. The pointwise cancellation on the extra
domain is exactly the one in the [auxiliary extension proof][aux].
This bounded factor is fixed in the Taylor variables and introduces
no hard-test label or derivative. The bound \(\kappa\) now applies
throughout the auxiliary domain outside the enlarged \(D\).

For rooted activity bounds at fixed labels, enlarge every primitive
carrying fine field slots by the fixed radius-test neighborhood
of its original support. This marks precisely the original
compact tests that determine the first line of (2). The
enlargement is connected. If the original support is \(Y\),
its fine-site cardinality grows by a factor at most a fixed
\(v_R\). At a fixed new root, there are at most \(v_R\) possible
original root positions. Thus a rooted input reserve of
\(1024av_R\) controls this enlarged norm at \(1024a\), with
factor at most \(v_R\). Alternatively take \(a\) smaller in
the original forest. The enlarged supports are used in the
exact original overlap grouping. Distinct selected compatible
primitives still never repeat an original field slot. Original
selection and exclusion tests still use their stipulated integration
footprints. A factor assigned to a nearby rough core for its radius
cost retains its original GOOD test whenever that test applied.
A spectator introduced by the enlargement does not change the
primitive's value or eligibility.

Any primitive with a radius penalty now meets a labeled
original bad core in its declared support. Keep the original
assignment rule for primitives that meet more than one core.
For \(g\) small the original compact collar already contains
the fixed test box, since its radius grows with \(\log(1/g)\).
The added factor (6) can be charged independently per original
bad cell. Its factor per cell is bounded by
\(\exp(12c_R\log(1+K))\). One way to see multiplicativity is
to assign every affected occupied site once to one original
bad cell at distance at most \(R'\). At most \(c_R\) fine
sites can have any particular assigned cell. The proof of (6)
then bounds the complete compact charge before the remaining
sums. No external shift or covariance endpoint creates a
second such charge. The original global interaction
exponential bound used for primitives assigned to bad cells
is evaluated on the enlarged rooted class, so its \(B_V\)
can be taken to be the correspondingly enlarged constant.

In the compact estimate (35) of [the component][component]
replace \(C_0\) by
\[
                 C_0'=C_0+12c_R\log(1+K),                   \tag{7}
\]
with the chosen enlarged cap already included in \(C_0\).
The gauge action, its positive quadratic cuts, all original
hard tests, the gauge rate \(b_R\), the strong rank and all
finite-volume signs are unchanged in this estimate by the
Grassmann norm. In particular (35)--(41) use the same
coefficients with (7). Their logarithmic growth in \(g^{-1}\)
is dominated by \(b_R/g^2\), so the resulting charged rare
bound is still exponentially small; with sufficiently small
\(g\) it is at most a constant times \(e^{-b_R/(2g^2)}\).
This is a relative charge in the same compact integral.

The scalar Pfaffian and Schur reference variations, and
the exact quadratic original-source contacts, have retained
field degree at most two. Their accepted coefficient bounds
at retained radius two can therefore be multiplied by
\(\max\{1,(h/2)^2\}\). Use this factor in the corresponding
\(B_{\rm all}\) and \(B_{\rm guard}\) constants before
choosing the fixed GOOD angle \(r\). The covariance and
mean rows used to choose \(h\) are bounded on preliminary
positive radii, so decreasing \(r\) and the coarse radius
does not create a new dependence of \(h\) on the coupling.
The central polynomial has positive original-source degree,
so decreasing the source radii controls its enlarged
\(h\)-weighted bound using its actual original contact map.
The activity threshold and compact coupling interval are
then chosen with the resulting fixed constants. All exact
reference factors are retained in the compact relative
normalization.

The accepted overlap, fermionic forest, new gauge overlap,
and positive charge steps can now use these complete
projective coefficients. Each forest differentiation has
the same incidence bound (6) of [the Majorana forest][forest],
with operator coefficient row instead of scalar coordinate
row and the fixed budgets from (2)--(5). All supports are
unions of the same forms as in that proof. The tree
root sum uses an exponential spare on each added piece
and the fixed spatial count \(\sum_{z\in\mathbb Z^4}
e^{-a|z|_1}\). Consequently its geometric tree summation
holds with finite constants after choosing sufficiently
small input activity norm. The compact rare charge is
used in the subsequent joint gauge integration, with the
complete inherited mark and retained field polynomial still
present. This proves the common invariant field radius
for this actual guarded first-step forest. The bound
preserves the stipulated physical retained factor and the
original source shifts. The remaining quantitative tests
for the physical next input include the output support
reserve, full GOOD and global interaction envelopes,
matching the scalar reference, and the signed physical
normalization.

[component]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md
[guards]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/extraction/all_depth_guarded_majorana_sources.md
[mean]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/compact/all_depth_stationary_mean.md
[gram]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/gauge/analytic_majorana_gram.md
[aux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/compact/auxiliary_gaussian_extensions.md

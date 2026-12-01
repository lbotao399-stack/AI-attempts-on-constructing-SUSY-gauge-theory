# One spatially conditioned source against the full electric mark at \(t=N/3\)

Use the actual periodic-gauge, temporal-AP adjoint Wilson–Majorana
thermal trace on its physical Gauss space, logarithmic stiffness, and
any \(m_N\to0\) in the fixed Wilson cap, including \(-b/\beta_N\).
The signed denominator throughout is \(Z=\operatorname{Tr}L^N\),
not an absolute Pfaffian or another period. We condition on only **one**
spatial gauge slice and integrate all other fields before taking
absolute values. The other insertion is a fixed actual complete
**electric clover–gluino point source**, including all four leaves in
each plane and both coherent spin orientations. The result also
applies with its magnetic component included.

## 1. The full electric endpoint has uniformly bounded true thermal squares

Use the kinetic-centered transfer \(L=K^{1/2}AK^{1/2}\), where
\(A=vF\) is the actual original spatial Wilson and coherent Fock
multiplication. The polar of \(A^{1/2}K^{1/2}\) fixes the exact
spatial-frame identification with \(T=A^{1/2}KA^{1/2}\), including
its \(N\)th power and physical normalization. Let \(D_e^a\) be the
left or right Haar derivative of the incident spatial link at the
correct base, and \(H^a\) the associated local canonical coherent
row of specified spin. \(D_e^a\) commutes with central \(K\) and
with the constant-coordinate \(H^a\).

The exact original electric leaf on a kinetic link is its based
derivative insertion, with the original sign from orientation:
for \(U=qI+i\sum_aw^a\sigma_a\) and left generator \(i\sigma_a/2\),
\(D^a q=-w^a/2\). In a local temporal gauge the appropriate endpoint
generator acts on \(K\) for that spatial link; restoring covariance
keeps the based color contraction with \(H^a\). The elementary
coefficient is divided by \(\beta\), so when measured as \(F/g_N\)
its overall absolute factor is \(O(\beta^{-1/2})\).
Do the algebra with each of the temporal forward/backward leaves
and each coherent spin slot separately, as in the exact adjacent
coherent-word construction. For a matching placement the kinetic
marked operator is \(L B_e\) or \(B_e L\), with
\(B_e=\sum_aD_e^aH^a\). The opposite placements use the exact identities
\[
 \sum_a D_e^a L H^a=L B_e+\sum_a[D_e^a,L]H^a,\qquad
 \sum_a H^a L D_e^a=B_e L-\sum_a H^a[D_e^a,L].
\]
Neither canonical-force contact is discarded. One finds the native
relative marks situated at the adjacent cuts, with the corresponding
one-step or half-step changes of the unmarked lengths; all other
factors and source order are unchanged. Each \(B_e\) is a gauge
singlet and on the complete physical Fock and electric sector obeys
\[
 B_e^\dagger B_e,\ B_e B_e^\dagger
                    \preceq C C_e,
 \qquad C_e=-\sum_a(D_e^a)^2 .
\]
This directly follows by Cauchy–Schwarz over the three colors
and the exact CAR norms, and is not a sign claim about
the difference of the two orderings. The original [#53 electric Casimir theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/work/27-october-ym-majorana/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_casimir_tail.md) applies.
It gives \(\omega_L(C_e)\le C\beta\) on the true signed thermal
sequence at these masses, including the AP and exterior Gauss sectors.

For a contact, \([D_e^a,L]=K^{1/2}(D_e^aA)K^{1/2}\).
Its relative factor in the spatial frame, for the first order above,
is \(A^{-1/2}(D_e^a A)H^a A^{-1/2}\); the other order is treated
by the reversed placement. The original coherent conjugations
give a uniform bound on \(A^{\pm1/2}H^aA^{\mp1/2}\).
The exact one-link canonical Fock derivative gives
\[
 \|A^{-1/2}(D_e^a A)A^{-1/2}\|
     \le |D_e^a\log v|+C .
\]
For detail, differentiating the spatial pairing changes only
the two endpoints of the actual link, so its skew annihilation
quadratic has bounded rank and bounded one-particle norm.
Conjugating it by the original occupation square root costs a
uniform constant. The occupation factor changes by the
complementary exterior of a rank-bounded relative derivative of
the positive B block, again uniformly bounded. The scalar
Wilson factor is exactly the displayed logarithmic force.
The same bounds apply to either adjoint orientation.

The actual positive spatial one-slice pressure gives
\[
 \omega_T(|D_e^a\log v|^2)
   \le C\beta^2 \!\sum_{P\ {\rm incident\ spatial}}\!
                 \omega_T(1-q_P)\le C\beta .
\]
Here the first inequality is the literal quaternion derivative
and \(|w|^2\le2(1-q)\), the second the original plaquette mean.
Thus both thermal squares of the relative dressed force
contacts divided by \(\sqrt\beta\) are bounded. Transfer the
spatial relative block to the kinetic frame by its native polar
unitary (on the positive support) before composing the source.
For the finitely many leaves and spinor pieces, triangle
inequality bounds the full point electric insertion by a fixed
sum of such relative operators, with actual nearby cut positions.
For \(t=N/3+O(1)\), all two-source gaps remain strictly interior.
The bound makes no analogous assertion that a multisite
spatial sum of these force operators has the same norm.

## 2. Actual signed conditional TV on the anchor side

At time 0 let \(g\) consist of its original spatial gauge
coordinates and let \(r(g)\) be any unit-bounded adaptive
same-slice Majorana row, or take every row of the complete
magnetic clover at a fixed root. That anchor is the literal
simultaneous spatial coherent insertion with its original signed
orientation, described in
`NEAR_POLE_SIGNED_CONDITIONAL_SINGLE_SLICE_COFACTOR.md`.
Its relative \(T\)-frame operator \(X(g)\) has bounded fiber
norm for a unit-bounded row, or
\(\|X(g)\|^2\le C Y(g)\) for the complete magnetic row divided by
\(g_N\), where \(Y\) is a fixed finite sum of
\(\beta(1-q_P)\) over the spatial clover leaves.
For the electric row at time \(t\), keep its exact four leaves
and coherent orders just described. Let \(C(g;r)\) be the
physical signed mixed coefficient as a density after integrating
the rest of the original gauge and fermionic variables.

For a measurable scalar test \(|f(g)|\le1\), inserting \(f\) at
the conditioning slice simply multiplies the **anchor** relative
mark by \(f\). Since this is spatial gauge multiplication, no
derivative of f is taken by the far electric operators.
The two actual thermal squares of \(fX\) are bounded by
\(C\) for a unit row and by \(C\omega_T(Y)\) for magnetic
rows. For any normalized transfer \(L\), relative marks
U,V with two thermal squares are bounded on both thermal arcs
by their squares:
\[
 \frac{|\operatorname{Tr}(U L^s V L^{N-s})|}{Z}
 \le
 \sqrt{
 \max\{\omega_L(U^\dagger U),\omega_L(UU^\dagger)\}
 \max\{\omega_L(V^\dagger V),\omega_L(VV^\dagger)\}} .
\]
It is the weighted spectral Cauchy–Schwarz inequality
with \(\lambda_i^{N-s}\lambda_j^s
\le(1-s/N)\lambda_i^N+(s/N)\lambda_j^N\).
Its proof applies to the unbounded angular momentum by
spectral truncation and absolute square domination.
Use the full finite leaf sum, and keep the allowed shifts of
s from each placement.

Taking the dual supremum over f gives
\[
                 \int |C(g;r)|\,dg\le C .
\]
For the tensor form with the electric row fixed, one can
also take the supremum over adaptive unit \(r(g)\) to bound
\(\int\sup_{\|r\|\le1}|C(g;r)|\,dg\). A normalized
measurable true tensor direction achieves the latter supremum,
or approximate by a countable dense set of rows. Gauge
covariance of the conditioned tensor permits the corresponding
equivariant choice.

For the complete magnetic anchor and a large-field test
\(|f(g)|\le\mathbf1_{Y(g)>R}\), the same calculation gives
\[
 \int_{Y>R}|C(g;J_{\rm mag}/g_N)|\,dg
 \le C\big[\omega_T(Y\mathbf1_{Y>R})\big]^{1/2}.
\]
The true near-pole spatial plaquette first-moment uniform
integrability of #53 makes this vanish in the iterated limit.
If the anchor is adapted by the spectral \(P_s\) with local
heat-diagonal rank bound, the full actual mixed TV instead
has an extra \(O((a^{3/2}+N^{-3})^{1/2})\) factor, \(a=-m>0\).
If the anchor slice is varied by the local soft lift while
keeping its original ordered source rows, its additional
conditional TV difference has the extra factor
\(e^{s_{\max}}-1=O(|B|(a^{5/2}+aN^{-3}))\) for fixed
support. The far original electric mark and all unmarked
history remain unchanged; the denominator is the original Z,
not the lifted one.

The result avoids the unequal-period thermal trace ratio
because it dualizes **only one** spatial gauge slice. It does
not bound joint conditional absolute value over two separated
gauge slices, or the cofactor locked on polylogarithmic
multi-time high-travel boxes. Inserting a general bounded
gauge test on the electric slice itself can yield
\([D_e^a,f]\) contacts and is not inferred here.
No relative floor at the full same-mass Ward current and
no score change.

## 3. Third-slice conditioning with both complete electric sources

There is a stronger **spectator-conditioned** result that does
not put any angular derivative on the arbitrary conditioning
function. Keep two full physical point currents (all electric
and magnetic parts) at times 0 and \(t=N/3\), and condition
only on the original spatial gauge slice at \(s=2N/3\).
More generally place that spectator in the longer temporal
arc so both gaps from it to the respective source are at most
\(N/2\); this includes all fixed cut shifts above. The
arbitrary bounded gauge test f on the spectator time is
converted to the native transfer frame by the exact polar
map, preserving its norm.

For one exact pair of relative source branches let the
three unmarked intervals be \(r_1,j,r_2\) with
\(r_1+r_2+j=N\), where j joins the sources and the spectator
is between \(r_2,r_1\). The exact trace can be written
\[
 \operatorname{Tr}\!\left[
 f\,(L^{r_1} U L^{N/2-r_1})
      (L^{N/2-r_2} V L^{r_2})\right] .
\]
All powers are nonnegative and their sum N retains both
ordinary arcs. Each parenthesized factor is
Hilbert–Schmidt with squared norm bounded by Z times the
maximum of the corresponding two true thermal squares:
its eigenbasis weights are \(\lambda_i^{2r}\lambda_j^{N-2r}\)
and one uses the same arithmetic inequality. Hölder with
f in operator norm and the other two factors in the
Hilbert–Schmidt norm proves an original Z-normalized bound
by \(C\|f\|\). Expand the actual point sources as the finite
sum of branches already controlled in §1. Dualizing f
gives uniform total variation of the signed cofactor
conditional on the spectator spatial slice, **with two
complete electric-bearing point sources**, at the physical
time \(N/3\). No squared thermal partition at another
period or independent positive valence ensemble appears.

For a genuinely reflected identical pair whose spectator
is the midpoint of the long arc, the cyclic expression
also has its ordinary reflected positive norm:
after the exact source reflection and any common-width
padding, the spectator density is \(Q Q^\dagger\) in
that actual endpoint state. Positivity is not claimed
for arbitrary different mark pairs. The TV majorant above
does not require that extra reflection or a pointwise
Pfaffian sign.

### Actual rare-event smallness on the spectator slice

In fact there is uniform integrability for these conditioned
signed point correlators. At cutoff \(M\ge1\), replace
each bare kinetic generator branch by its spectral
restriction \(C_e\le M\beta\) **after** defining the exact
relative branch. Its divided-by-\(g_N\) norm is at most
\(C\sqrt M\). Its discarded two thermal squares tend to
zero in the iterated limits \(N\to\infty\), \(M\to\infty\),
by the actual electric \(C_e/\beta\) uniform integrability
in #53. For each spatial-frame force contact normalized
by \(\sqrt\beta\), the squared fiber estimate from §1 is at
most \(C(1+Y_e)\), where \(Y_e\) is the sum of
\(\beta(1-q_P)\) over its fixed incident spatial faces.
Cut \(Y_e\le M\) on that **already formed contact operator**;
this is a factorwise bounded approximation, not applying
a gauge cutoff to a leaf before commuting its derivative.
The two thermal-square tails are controlled by the
genuine near-pole spatial one-slice UI of \(Y_e\).
Use the same argument for each magnetic branch. Thus the
full finite source pair admits uniformly bounded relative
approximants of norms at most \(C\sqrt M\), with the
discarded actual thermal-square errors bounded by a
number \(\epsilon_M\to0\) after the lattice limsup.

If \(|f|\le\mathbf1_{\mathcal E}\) at the spectator, the
HS split controls the total discarded terms by \(C\epsilon_M\)
(after taking square roots in its definition). For the
two bounded retained factors put \(r=\min(r_1,r_2)\),
\(p=N/(2r)\), and \(1/p+1/q=1\). The actual normalized
trace now uses \(L^r f L^r\) as a block. For \(0\le
f\le\mathbf1_\mathcal E\) the trace
Araki–Lieb–Thirring inequality gives
\[
 \|L^r f L^r\|_p^p
 \le \operatorname{Tr}(L^N f^p)
 \le Z\,\omega_L(\mathbf1_\mathcal E).
\]
Its complementary factor is a product of the two bounded
relative marks and positive transfer powers totaling
\(N-2r\), with q-Schatten bound \(C M Z^{1/q}\).
A complex dual f is the sum of four nonnegative terms
with unit phase coefficients, each supported in
\(\mathcal E\). Therefore the actual signed TV contribution
on the spectator event satisfies the limsup version of
\[
 \int_{\mathcal E}|C(g)|\,dg
    \ \le\ C\epsilon_M+C M\,\omega_L(\mathcal E)^{2r/N}.
\]
At \(t=N/3,s=2N/3\) including nearby cut shifts,
\(2r/N=2/3+O(N^{-1})\). The spectator probability is
its own true spatial-frame marginal by the polar
correspondence. For example for a finite set of spatial
plaquettes at that slice,
\(\mathcal E=\{\max_P(1-q_P)>\delta\}\) has probability
\(O((\beta\delta)^{-1})\) by its actual pressure mean.
For \(\beta\delta\to\infty\) the event contribution tends to
zero after first taking the lattice limsup at fixed M.
The same is true of any sequence of actual rare spatial
gauge events at the spectator cut. This is a positive
transfer argument for the **gauge-integrated actual two
electric-plus-magnetic source defect**, not a volume cost
on the absolute Pfaffian. It still conditions on one
spectator spatial slice only, not on the joint two
time-traveling source boxes.

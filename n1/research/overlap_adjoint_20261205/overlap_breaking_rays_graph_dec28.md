# Variation of several separated rows with monotone color transports

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **59a83ec706e6ebdb779475e105e82b3679de1201**.

Retain the massless SU(2) adjoint Majorana half-overlap, periodic
gauge links, four antiperiodic spin axes, fixed smooth collar, zero
angle, trivial imposed center, positive exponent, fixed orientation,
all saturations and one original signed vacuum division. Use the
increasing schedule with its almost-every-coupling and zero-energy
selections. Take the cutoff limit at fixed selected period first.
Keep the assumptions of the cited estimates, including the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, Proposition 118.6 and Lemma 118.7, pp. 954–955, and the
remaining hypotheses in §§118–120.

* [Layers (1)–(3)](overlap_breaking_rays_layers_dec28.md)
  **77801b597d00225f884e3fefb325d12a82e7ef5b**.
* [Frame (1)](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Columns (1)](overlap_breaking_multiple_columns_dec28.md)
  **e017064878290b71e8c93077b0da4cca19958126**.
* [Integration §§1–4](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Networks §§1,4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Graph §§2–3](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Source (3) and §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Geometry §§1–2](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Sewing §3](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.

## 1. Statement on the measured arguments

In Frame (1) and Columns (1) allow a fixed number of additional
matrix entries of adjoint transports on coordinate-monotone paths
in the common lift, at arbitrary fixed positions. Keep all the
measured products $W$, the other specified straight intervals
and individual links of Networks §1 and the full exterior output
and history $A$ at the fixed level $t$ and selected period $d$.
The original bounded joint Borel test on these arguments remains
arbitrary. The new paths enter as the indicated matrix entries,
with arbitrary fixed contractions of their end indices at bounded
cost. Transposes, reversals and repetitions are allowed. The
constants are uniform over these paths, even if their number of
turns grows with the cutoff. In particular include the complete
rounded rays of Geometry §2, with their original spin signs.

Write $y=x_N$, $a=a_N$, $M=a_0/a$ and use $b,j,l$ as in Frame
and Columns. Thus $b$ counts row supports near the designated
remaining microscopic coordinates, $j$ counts prescribed exterior
output multiplications and $l$ counts local ordinary rows.
For the resulting signed coefficient $\nu$, in the respective
domains of those two estimates, we claim

$$
 \begin{aligned}
 \|\nu\|_{\rm TV}
    &\le C_{\delta,\epsilon}\exp(C_{\delta,\epsilon}y^\delta)
          M^{b/2+(-5/2+\epsilon)j},\\
 \|\nu\|_{\rm TV}
    &\le C_\epsilon a^{5j/2-\epsilon}
        \begin{cases}
        a^{2l/5},&l\ge2,\\
        a^{9/5},&l=1,\\
        a^{4/5},&l=0\text{ with a local multiplication},\\
        1,&\text{otherwise}.
        \end{cases}
 \end{aligned}                                                     \tag{1}
$$

The second estimate uses the physical margins in Columns §1.
Here $\delta,\epsilon>0$ are arbitrary. No extra orthogonal
projection is made on the observed output. We prove (1) by
reducing the added dependence to a bounded joint test of
polynomially many straight intervals in $y$, up to errors
$C_p a^p$ for each fixed $p>0$. We do not claim variation in
new arbitrary Borel tests of all the added rays.

## 2. Separating the finitely many nonaxial measured variables

Keep as protected readings all straight intervals and isolated
links. This includes the original axial representatives, the
measured grid and descents, and any additional intervals of
Networks §1. Split lifts at a periodic cut where needed. Their
number is polynomial by Networks §4. For each remaining nonaxial
representative of $W$ keep just one fundamental SU(2) product,
using the common subdivisions of Graph §3. The Borel test is a
function of these finitely many variables and the protected
readings and $A$. Identical occurrences and inverses are read
by composition with that function.

Fix the number $k$ of additional monotone path factors. Let $V_k$
be the real space on SU(2) spanned by constants and products of
at most $k$ adjoint entries of one group argument. It is finite
dimensional and invariant under left and right translation and
inversion, by orthogonality. For probability Haar measure take
its orthogonal projection with a real orthonormal basis $f_i$,

$$
  (\Pi h)(g)=
   \sum_{\substack{i\\\mathrm{basis\ of}\ V_k}}
        f_i(g)\int_{\mathrm{SU}(2)} f_i(z)h(z)\,dz .               \tag{2}
$$

For vector or functional values act on each entry. This has
supremum norm cost at most the sum of
$\|f_i\|_\infty\|f_i\|_1$, independent of the lattice. Everything
is measurable for bounded Borel $h$ by integration of sections.
Apply (2) in each nonaxial variable with all other arguments fixed.

Here is the error estimate for this substitution. Use the
interior parameter run of Graph §3 and Networks §4 for this
representative, free of other measured variables and protected
readings. It has length at least $c a^{-3/4}$. Each additional
monotone path intersects that run in bonds in at most one interval
per lift. In fact a transverse coordinate which leaves the line
cannot return. Include the bounded list of periodic images.
Split at the resulting bounded number of ends. One remaining
subinterval has length at least $c_k a^{-3/4}$. Each additional
path using a bond of its interior reads the entire subinterval
in one direction. Empty intersections are omitted. Shortening
by one bond at either end is harmless.

Condition on the complementary arguments of Source §2, with
the whole product on this subinterval called $g$. In the Haar
comparison the measured variable is $u g v$ or $u g^{-1}v$
for fixed factors $u,v$. The added path entries as functions
of $g$ belong in product to $V_k$, by the preceding interval
property. In the Haar integral the original and projected tests
therefore pair identically with the added factors, by (2) and
invariance of $V_k$. This uses a *single* Haar variable including
all its appearances. The Source error for each of the two tests
costs $C_p a^p$ on the expanded coefficient as detailed in §4.
The number of nonaxial variables and the norm cost are fixed,
so the replacements telescope. This argument applies to the
actual repeated use of a measured product even if it enters
a discontinuous joint test.

Expand the finitely many functions in (2) in adjoint entries.
Their coefficient functions of the protected readings and $A$
are uniformly bounded. Each nonaxial representative consists of
one coordinate-monotone tick path with at most two connectors,
each with at most four straight runs. Keep the connectors with
the protected readings. We now have a bounded number of monotone
path entries, including the added ones. All expansions of color
indices so far have fixed size.

## 3. Keeping the straight readings intact

Apply the following reduction to the entire list of monotone
paths simultaneously. Take the coordinate layers of Layers §1.
An original straight interval transverse to the first axis lies
in one integer layer. Set that layer aside as a singleton.
For a protected interval along the axis, mark both endpoints and
both ends of each nonempty intersection in bonds with a monotone
path. Each intersection is a single run, as in §2. Mark their
integer coordinate layers as singletons, including all required
lifts. There are polynomially many marked layers. Endpoints at
the outer boundary can also be set aside.

Between any two consecutive marked integer layers the following
dichotomy holds separately for each path. If it uses any protected
axial bond, it contains the entire axial portion across this gap
and has **only** those straight bonds in the gap. Indeed a start,
stop, departure or arrival strictly inside would have contributed
an intersection end. The transverse steps at the boundary layers
have been set aside. Read this whole straight subproduct as one
additional protected interval. Every other path portion is bond
disjoint from the protected readings in this gap. This also
handles another traversal of the identical straight run, since
then it too is protected. At a singleton integer layer the only
remaining bonds are transverse to the axis.

On the unprotected portions of each gap apply Layers §3. Replace
each sufficiently repeated interval by its independent Haar
variables per class using Layers (1), restoring inverses in
the original order. Keep singleton half-integer layers by
individual links. In each singleton integer layer, marked or
produced by Layers §3, retain the protected intervals there and
recurse with the remaining coordinate axes. The paths cut out by
that layer are still coordinate-monotone. The number of active
path factors in one child is at most the original fixed number,
since each path visits a layer consecutively. A line in the
last dimension can simply be read as a straight interval.
At each of at most four levels the number of children and
additional straight readings per parent is polynomial, by the
bound in Layers §3 and the bounded number of intersections per
line. The whole resulting family is therefore polynomial in $y$.

The subproblems have pairwise disjoint bond sets. This matters
for changing the traversal order at a lower dimension. To
estimate one error, fix the earlier auxiliary Haar variables,
the other path portions and all protected readings outside the
selected links of that replacement. Each replaced common product
is restored in every original occurrence, inverted as needed.
The exterior factors on both sides of a replaced portion are
orthogonal, and there is at most one such portion per original
path in the current replacement. Thus the tested tensor error
costs at most a fixed color constant times Layers (1), regardless
of the number of cuts already made. Integrate the earlier draws
with probability mass one. Telescoping over the polynomial list
of replacements costs $C_p a^p$ for any prescribed $p$. The
remaining expression has norm bounded by a fixed constant and
is a Borel function of just the retained straight readings and
$A$, after integrating the auxiliary matrices. This reasoning
never expands a path into an absolute sum over all its turns.

## 4. The signed comparison

Choose the replacements using only the geometry of the prescribed
path and graph sites. In particular the layer subdivision, the
projection (2) and the probability integrals for the resulting
test do not use any physical row or local summation site. For
the error alone, use Integration §2 and Networks §4. Truncate
the force and chain tails with their absolute estimates for the
fixed number of physical groups. Bounded path entries leave the
same errors. Expand the physical profiles, the local rows and
each incidence at the output at fixed sites. The latter use their
individual first-step windows and all later transfer data as in
Graph §2. Each term has a bounded number of original microscopic
coordinates, windows of radius $C(1+y)^2$ up to the stated
first-step enlargements and the conditioned higher data. The
total cost including site choices is at most a fixed power of
$M$. These are exactly the exclusions of Source §2 and Layers
§2. The selected bonds may depend on these positions, since the
projected or averaged main test does not. Take the power in those
two estimates larger than this cost and the target power. Restore
the tails for both tests by the same absolute estimate.

After recombination the full physical and local sums on the main
term have their original signed order. Apply Frame (1) or Columns
(1) to the new straight readings. The comparison is uniform for
all original tests of norm at most one. This proves (1), including
terms on the singular strata. It does not require estimates on
the absolute integral of each physical row at every site.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

# Leaving the observed site frames fixed

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **099b60a8552f05b6741ddae4538ebc90348ce12e**, with the
[one-row estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5037e2d94b340c8c76e82d4bbb906e989829982a)
at **5037e2d94b340c8c76e82d4bbb906e989829982a**.

Keep the selected massless adjoint Majorana half-overlap,
periodic SU(2) gauge links, four antiperiodic spin axes,
trivial imposed center, zero angle, the smooth collar,
the positive exponent, orientation and single original
denominator. Retain the hypotheses of the cited adjoint
estimates and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the increasing schedule with its almost-every-coupling
and zero-energy selections. Take the cutoff limit at
each selected period before the period limit.

* [Integration (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Networks §§1–4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Graph §§2–3](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Integrand §3](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Local §§1–2](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Restricted §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Borel §1](overlap_spectrum_local_dec25.md)
  **af006d4f00404d74786b2e850dc0c08e95e4c1a1**.
* [Components §§1–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Inherited §2](overlap_occupied_inherited_dec24.md)
  **69098102f891afa35f8f070a4ebdbe44ab4218f6**.
* [Block (1)–(6)](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Flags §§1–3](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Source §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.

## 1. Graph estimate without projecting the output

In Integration (1) take the enlarged graph $D'$ of
Networks §1, including the common measured graph,
at most polynomially many further straight intervals
and individual bonds in $y=x_N$. Keep even
nongauge-invariant bounded Borel tests of the graph
and of the retained history $A$ with the entire
exterior vector at $t$. With the separated list $U$,
$b$ the number of its supports near prescribed
remaining fine coordinates and $j$ the number of
assigned output multiplications of Integration §1,
one has
$$
 \boxed{\displaystyle
 \|\nu\|_{\rm TV}\le C_{\delta,\epsilon}
    \exp(C_{\delta,\epsilon} y^\delta)
                  M^{b/2+(-5/2+\epsilon)j}.}                     \tag{1}
$$
Here $d,t$ are fixed and $M=a_0/a_N$.
The estimate is also valid when $U$ is empty,
with $b=0$. The issue is the possible appearance
of an open color index at a retained site in
the **short** part of the measured graph. We
use no singlet gain for a term carrying that
dependence in the comparison of Integration §3.

## 2. The restricted gauge transformations

At each level through $t$, keep the embedded
sites of level $t$ fixed under site rotations.
These are nested root sites, including at
the microscopic level by Graph §3. The site
rotations fixing all roots of the next step
form a subgroup of these transformations.
Thus the slice argument of Integrand §3
still applies to coefficients invariant with
their slots under this restriction. In the
change of variables on repair frames use
$g\mapsto gh^{-1}$ there for the actual slice
rotation $h$. Integrate those frames with
their conditional product law. A transformation
at the output sites fixing the embedded sites
of $t$ lifts to one with the same restriction,
so the covariance needed on the next step
also persists, as in Local §2.

After the long pieces of Networks §4 are removed,
each connected short component has fine diameter
at most a fixed polynomial in $y$. Hence for
large $N$ it contains at most one embedded
site of $t$, whose physical mesh is fixed.
Average a cell of any outcome partition and
its coordinate tensors over every site of
the component **except** an embedded site.
All such rotations act trivially on $A$
and its exterior coordinates. The resulting
window is invariant under the restricted
transformations. On changing to the slice
the frame at the exceptional site is the
identity. Thus in that frame the Borel
function is applied to the slice links,
with all slot rotations included, just as
in Borel §1. The sum of absolute values
over the outcomes and the indicated color
choices is at most $C^{i+j}$ at a common
argument, with $i$ the number of remaining
fine slots. No integration against the
test at an embedded site has been performed.
This avoids differentiating a test with
respect to a held frame.

## 3. Cost of passing a window with a fixed frame

Temporarily distinguish every window containing
an embedded site. Keep it as a separate
square-zero mark, at the very small radii
of Integration §3. Use only the following
estimates for terms carrying at least one
of these marks, through the signed comparison.
The marks are absent in the unmarked fit, in
pure Ward singletons and in the unrestricted
complete-line calculation **after** comparison.

Use the regular value and six actual normalized
link derivatives, the second moment and the
exceptional value on its prescribed arguments,
as in Components §1. Leave masked scalar entries
of this kind in the regular exponent without
performing any short-jet subtraction. They
may have a constant or linear term. In
particular do not apply the singlet estimate
of Restricted §2 to them. With $U'$ the total
cost over anchors at cover exponent two of
terms with the distinguished marks, one
step including a fixed spare cover unit costs
at most
$$
                     C(1+y)^C U' .                                \tag{2}
$$
Use this only while that sum is at most
$y^{-5}$ and the other marked terms are in
the balls of Integration §3. The same bound
holds for a difference of this kind. Here
are details on the dependence of (2).

1. For a raw marked window use exactly the
   held union in Networks §2. Its tree links
   are fixed by §2 above. Non-tree links for
   the Borel function are held on the joint
   marginal, with the Jacobians and the twelve
   moments in Borel §1. Exceptional arguments
   use their actual assignments. At the initial
   radii $\exp(-y^P)$ of Integration one has
   total cost at most $\exp(-y^P/2)$ for the
   distinguished terms by increasing the fixed
   power $P$ there. This bound is before
   restoring any radii.
2. For an integrated regular entry in a
   principal occurrence use Inherited (2)
   before making any expansion at the identity.
   For zero slots the integrand is just the
   coefficient evaluated on the finer links
   with its profiles. The absolute zeroth bound
   uses the real Gaussian marginal. Each of the
   at most six coarse link derivatives uses
   Components §4 on the actual link directions,
   including derivatives of the axial frames.
   The incoming derivatives have the weights
   of Components §1. The coarse to fine ratios,
   anchor moves, argument and moment costs
   use a scale polynomial times a fixed power
   of $1+n$ on a cover of size $n$. These are
   the bounds **before** using the two
   cancellations of the short scalar in Local
   §2. In particular the derivative of a
   constant part costs nothing. No derivative
   with respect to an independent gauge rotation
   at a pinned site is needed. For one slot use
   the open letter cost directly, without
   requiring a curvature. At higher degree use
   Local (3) and the open and paired estimates
   of Inherited §2 before jet subtractions.
   The fixed powers of the degree and the
   exponential cover cost per new slot are
   absorbed in the open and contracted gains
   as in Block (4). The cost of the old cover
   is $C(1+n/L)$ at step ratio $L$ before
   these slot and displacement costs. Thus
   the fixed powers of $1+n$ and a spare
   output cover unit fit the old exponent,
   taking the usual late thresholds. This
   reasoning uses the full derivative and
   value norm, without replacing a link
   perturbation by its curl.
3. For the other connected terms distinguish
   one occurrence bearing the mark, take its
   total cost and the hits of all others.
   Local §2 before the principal occurrence
   uses only the input norms, send bounds,
   assignments and support sums. Neither
   the seed bound nor the product rule uses
   the vanishing of the constant part of
   this marked coefficient. A masked constant
   here is a marked vertex of the same
   support until integration. All products
   with the other labels retain their masks.
   The connected sums and restoration of
   exclusions therefore cost a scale
   polynomial times $U'$ by the hit series
   there. At a tested level multiplying
   packing entries by Flags (3) at radius
   one costs at most the fixed factor of
   Integration §3. The other terms without
   a distinguished mark continue to be those
   obtained by setting these marks to zero.
   In particular additions from the unmarked
   packing alone carry no distinguished mark.
   These estimates prove (2) by Step (3)–(4).
   Distinguishing a telescoped difference
   uses the same bounds. If a term without
   a distinguished mark changes, its additional
   contribution to the difference in the
   distinguished part is at most the same
   polynomial times the cost of that change,
   since $U'\le1$.

There are at most $C(1+y)$ steps. Thus the
bound needed to continue (2) follows from
$$
      \exp(-y^P/2+C(1+y)\log(2+y))\le y^{-6}
$$
eventually. The fixed output restoration at
$t,d$ uses the value norms in Limits (1)
and the full exponential, including the
unextracted scalar terms. For a deletion
in the signed comparison of Integration
§3, use (2) and its difference version
together with the original estimates on
the part without distinguished marks.
The total extra cost before restoration of
radii is at most $\exp(C(1+y)\log(2+y))$.
It fits in the spare cover from $D$ or $R$
there. More explicitly, a deleted connected
increment involving such a window still
contains its original site record, since
no scalar has been split off that increment.
Thus when an eligible group meets it the
lost cover is at least $cD/b_N$. For the
other deletions the original cover bound
is unchanged. The powers defining $R,D$
are chosen after $P$ as there. No estimate
of the form (2) repeated on an unrestricted
interval is used on a **surviving** Ward
action.

## 4. Return to the output

After the signed comparisons the original
restricted-invariant windows reassemble as
the actual functions of the fine arguments.
Their outcome sums are bounded pointwise
by §2, independently of the number of
outcomes. Use Cuts (4) on the remaining
slots, exactly as in Integration §4. This
step discards the bounded functions after
reassembly. It needs no gauge symmetry of
a particular outcome. Hence the very same
bound holds before projecting any retained
site. For finite outcome partitions on all
short components and the common retained
space the bound is uniform. The rectangle
algebra is dense in the variation of the
given finite measure at each cutoff, so
it holds on the joint Borel space.
The long replacements of Networks §4 are
made on the original coefficient with all
the output arguments retained by Source
§2. Reinstating their independent Haar
factors and composing the graph proves
(1). This argument would not allow a
rotation of the measured vertices of
$t$ with the output test fixed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

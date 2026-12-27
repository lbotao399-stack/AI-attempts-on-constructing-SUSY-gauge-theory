# Scientific review of the Euclidean action on the measured factor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed
Measured columns and Cells.

**ACCEPT [Motion §§1–4, (1)–(3)](overlap_joint_covariance_motion_dec27.md)**
at **2abc5d845f10834a53ddbcb38f20336ddba59775** for the simultaneous
action on the named measured systems under the stated assumptions.
The fourteen proof inputs match disk and
**581fe2a34468785f4d39c36bbc6b529c12db3f22**.
The ten preceding this branch match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I checked Proposition 118.6 and Lemma 118.7 on
pp. 954–955 of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
The ordered product retains the shared variables.
Assume the cited November estimates in §§7–16 and
118–120 and the adjoint schedule inputs. Keep the
massless SU(2) adjoint Majorana overlap, periodic
fundamental links, antiperiodic spin in four axes,
zero angle, trivial imposed center, all saturations
and the single original vacuum denominator.

## 1. Spin and joint local contacts

For the charge matrix $C$ and Hermitian Clifford
generators $\gamma_\mu$ of [Spin basis §§1–3](measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13**,
$\gamma_\mu^T C=-C\gamma_\mu$. A product of
two distinct generators therefore satisfies
$$
   (\gamma_\mu\gamma_\nu)^T C
      =C\gamma_\nu\gamma_\mu=-C\gamma_\mu\gamma_\nu .
$$
For the proper spin matrix $S$ of [Rays §4](overlap_radial_limits_dec23.md)
**5defbed0c3ae126a9467fe703adf6bcf79ee3d81**,
exponentiation and inversion give
$$
 S^T C S=C,\qquad S^{-1} C^{-1} S^{-T}=C^{-1}.
$$
Transposed spin tests thus carry $S^{-T}=\overline S$
at both ends of every mixed entry. Composition
preserves the order of the two spin actions.
The central minus sign acts once per odd tag.

For [Measured columns (2)–(3)](overlap_joint_covariance_local_dec27.md)
**f313563a52e2686f529c1ac126859c21336d48d8**
use its blocks $A,B,D$ in the joint Gram matrix
and its plane action $R$. In the plane and
spatial coordinates $(v,w)$ the transformed
plane projection is
$$
   Rv+(R-1)A^{-1}Bw+A^{-1}Bw=R(v+A^{-1}Bw).
$$
The remaining pairing is $D-B^TA^{-1}B$ on the
unchanged $w$. This accounts for the actual cross
entries. In particular the scaled spatial face
goes to $X_{12}-Y_{12}+R Y_{12}$. The reflected
image basis has the same Gram matrix. In fixed
plane coordinates conjugate $R$ by the two-form
reflection, carrying the projected and residual
parts to their images. This uses the actual
reflected leaves also for the spatial species.

## 2. Named graph and ordered coefficient

[Measured limits §§1–3](overlap_spectrum_limits_dec25.md)
**2f19428dc3e6a3ba6589a983ed6b1277fa321221**
and [Graph §§1–4](overlap_joint_covariance_graph_dec27.md)
**94b7a370eb5b569bb98d6f5b590e25df6b9037e5**
retain all distinct ordered intervals, even at a
one-bond tie. Inversion preserves probability
Haar. Subdivision followed by multiplication
recovers the same variable at every repetition.
The equality holds on the common graph before
any fixed bounded Borel observation.

By [Table §§1–4](overlap_joint_schedule_table_dec26.md)
**e740066ac9bbe1c41b68ec70286c9397fefc5486**
and [Cells (1)–(5)](overlap_joint_covariance_cells_dec27.md)
**c97997802f0e42f8f3f861d6c1ad1acb042ef834**,
the ordered color transport $Q_{ij}$ goes from
the ordinary to the equation corner. It commutes
with the spin action. Rigid transport preserves
the intersection measure, both straight types,
the common tree descent and all anchor equalities.
The additional ray anchors eventually avoid
any fixed finite set of physical anchors.

In [Births (1)–(4)](overlap_joint_covariance_births_dec27.md)
**0b341b33655da0de457fce1398ceb32b869fe49e**
the mean cancels before multiplication. For the
small cell side $v_l$, auxiliary width $w_l$
and common width increment $\delta_k$ there,
the equal-cell factor after both physical limits is
$$
 \frac{w_l^5}{2}\frac{v_l^4\delta_k}{w_l^5}
         S_{A,k}S_{A,k}^T
     = \frac{v_l^4\delta_k}{2}\,1
$$
almost surely on the full graph. Summing the common
increments beginning with $u_{-l}$ gives
$\min(u_i,u_j)/2$ after factoring out the volume.
The exponent of [Mixed entries (1)–(2)](overlap_division_joint_dec24.md)
**a6eabf5dfdace4684494449f516d7c7c81bdc2af**
uses the mixed entry once and half the skew
ordinary form. This last half compensates its two
orders. Polarize the equation correction on the
whole list and convert to field order once.
There is no equation square or further ordinary
remainder. Repeated odd coordinates therefore
give the alternating coefficient required by
restriction.

For [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
keep its chosen family of shrinking sequences.
At widths $u\le v$ the equal-corner weight per
larger cell is $u^4$. Relative to its volume
$v^4$ this gives $(u/v)^4$, yielding Motion (2)
and zero against a fixed positive width as
$u$ shrinks. The birth multiplier is at most
$u/2$. A positive gauge width keeps the discrete
$u^4$ weight of [Gauge averages (1)](overlap_division_widths_dec25.md)
**9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
A shrinking gauge stencil keeps its selected
scalar expectation and only the profile integral
is moved. The identity evaluation is justified
for fixed microscopic stencils.

## 3. Order of limits and continuity

At fixed refinement $l$ take the cutoff limit,
then the selected period limit on a compact lift.
After frame cancellation the bounded pair entries
have the integrated error $C v_l$ of Cells §4.
Telescope the finite products and project to the
named graph. Neither step requires a uniform first
budget on the two separate terms of a birth.
Refine before completing the rows.

For [Volume (1) and (4)](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
keep its compact support and width bound. A
difference of two finite truncations on a single
row has the original variation bound by §2.
The transported deterministic squared costs
with $u^4,u^5$ are identical by unitarity and
cell bijection. Within-cell suprema have the
same property in the carried charts. Absolute
Borel coordinate sums on a common fixed graph
cost at most the finite spin operator bound.
Telescope over rows to get the unique extension
with locally uniform tails.

For $q$ positions and separate order $m$,
the joint derivative order $(m+4)q+2$ leaves
the power $-4q-2$ after the mode costs.
A shell of integer frequencies of radius $j$
in the maximum norm has
$(2j+1)^{4q}-(2j-1)^{4q}$ points for $j\ge1$.
Its majorant is bounded by $C j^{-3}$. For a
fixed original list the limiting pair integrals
use bounded profiles and the sum of subcell
volumes. Derivatives of the small cutoffs are
needed only at fixed $l$. This proves the claimed
passage on smooth joint tests. The graph variables
are identified throughout. Continuity follows
in the transported position charts and completed
row tests with no differentiation of a Borel
graph function.

## 4. Reflections and checks

[Grid halves §§1–4](overlap_joint_schedule_halves_dec26.md)
**9488b30ffc1686bfc4ad72498be5cf0289237307**
gives the antilinear action with matrix $C\gamma_\mu$
also on corrected equations. Since $\overline S=CSC^{-1}$,
$$
 (C\gamma_\mu)\overline{S^{-T}}(C\gamma_\mu)^{-1}
   =C\gamma_\mu S\gamma_\mu C^{-1}
   =\gamma_\mu^T S^{-T}\gamma_\mu^T
   =(\gamma_\mu S\gamma_\mu)^{-T}.
$$
The two signs in the reflected vector rotation
cancel. Each reflected odd pair gives a negative
conjugate, including the common birth. Reversing
$2j$ odd factors gives $(-1)^{j(2j-1)}=(-1)^j$.
The total sign is positive. An odd block vanishes.
[Offsets (4)](overlap_joint_schedule_offsets_dec26.md)
**bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**
uses actual site images for every coordinate
offset. In a transported pair the strict margin
contains the additional paths and frames for
large $l$. The equation insertion can use the
finite range estimate of Grid halves (3)–(4)
inside this margin. Disjoint positions and
Haar intervals give zero cross entries.

I reran the following checks.

* [Radial](check_overlap_radial_dec23.py)
  **633a1fbf95e806e68c2292cd7a08edb82b5cc09f**
  passed 23,459 checks.
* [Mixed entries](check_overlap_division_joint_dec24.py)
  **d9525d79bc85854790d5aa6f262e0741f2542574**
  passed 195,843 checks.
* [Joint schedule](check_overlap_joint_schedule_dec26.py)
  **5227b80569c55122c7cd6165b709f4c02eb71cb0**
  passed 13 tests.

Independently I checked the donor spin matrices
on 44 proper spin cases including both central
signs, 176 reflected conjugations including a
finite model of the plane projection, 63 budget
identities, 679 width pairs, 466 reversals and
465 duplicate cancellations in finite skew forms.
These finite checks supplement the analytic
argument. The result concerns simultaneous
motions of one measured system and its separated
image. Independent overlapping systems, motion
of an observed integration history and probability
norm continuity of a single unsmeared polygon
are outside this review.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.

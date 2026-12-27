# Scientific review of translation and odd flux identities on completed products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D12, E11, E12.2, E13.2, E14.2, E15.2, E16.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I previously reviewed
Flux, Pair, Rows, Projection and Orders.

**ACCEPT [Ward (1)–(5)](overlap_full_action_ward_dec26.md)**
at **607f2d52319db1f4cb2e03dc23d88e2f89852852**
conditional on [Outer §§1–4](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**
and the other cited inputs. I matched the ten local
blobs on disk and at
**61ac887813ff46c04cfd7405e63b25ce4abf1c77**.
The nine besides Outer match branch
**2d17f1c7473542cb4ff8a8a6c14e3f0612865ece**.
Five also match main
**82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.
Flux, Fields, Contacts and Orders came after that base.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The donor separates
distinct sites in (126.22). I use the adjoint Products
estimates for the coincident positions with one ordered
transfer and all saturations. Keep the original vacuum
of the massless SU(2) Majorana adjoint overlap, periodic
links, four antiperiodic spin axes and trivial center
background. Use the selected limits of Outer in their
specified order and its zero vacuum energy density.

## 1. The additional profile

On one axis of the nonempty incident list $A$, omit
the direction at $k\in A$ in [Orders (1)–(2)](overlap_full_action_orders_dec26.md)
**5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
The coordinate list and its dual derivative list are
$$
 \big(x_0-y,\ (x_i-x_k)_{i\in A,\ i\ne k},\ y\big),
 \qquad
 \big(\partial_{x_0},\ (d_i^A)_{i\in A,\ i\ne k},\
                     \partial_{x_0}+D_A\big).
$$
Indeed $d_i^A y=0$ and $D_A y=1$, and the common
derivative kills each difference. Only $m_A>0$
occurs in the denominators. The zero weight at the
additional position is harmless. The singleton
divergence has no normal derivatives, and its centered
separated contribution vanishes. Its field top in
the local calculation remains $4+s$.

The linear change on full derivatives preserves
total order. Every additional normal factor uses
one cutoff length and costs at most a fixed constant
divided by the joint test length. Each common
derivative uses the sum over the original positions.
One may require the full finite order per position
before restriction. On the diagonal $x_0=y=x_k$
at the actual site. No lattice address, root
translation or spin transition changes. The divided
monomial tests of [Contacts §§1–2](overlap_full_action_contacts_dec26.md)
**8bfeb1bac0f827d795692e19a75b7237e6197959**
use the differences above and a small common
neighborhood for the cutoff.

On $f(x_0)\Phi$ each positive power of $\partial_{x_0}$
differentiates only $f$. These terms vanish on the
plateau, even after further derivatives of the
restricted test. This holds on all active projections
by the open neighborhood condition. It would fail
for a general divergence profile. In the original
insertion the current carries the derivative before
restriction, so its support on a plateau is disjoint
from the enclosed product. This proves the use of
(1) with degree $4+s+w_A-4=w_A+s$.

## 2. The translation rule

Use [Flux (2), (4)–(5)](overlap_full_action_flux_dec26.md)
**9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**
and Outer (4) on the whole polynomial word, with
the exterior $W$ at first separated and local.
Since the stress is even, splitting off that exterior
and using Outer §4 gives
$$
 \omega((\mathsf p_\nu E)W)
   =-\omega(E\,\mathsf p_\nu W)
   =\omega(E D_\nu W)=-\omega((D_\nu E)W).
$$
The last equality differentiates the continuous
translation identity of [Translations §§2–3](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
on compact smooth joint tests. It includes the
numerical corrections. The derivative of an
integrated identity vanishes.

For the derivative at $i$ use the coordinate
$F_i e_\nu$ of [Symmetry §§1–2](overlap_schedule_symmetry_dec26.md)
**3d37f7dc1b91786a7556e9a66f32785911267f97**
inside the original prescription. Its representative
is the singleton contribution. Its null part is
an active input of Contacts, giving degree at most
$w_A+1$ on each larger incident set containing $i$.
Moving $i$ to the front and then the other members
of $A$ past the unused positions is the shuffle of
$A$ followed by moving $i$ first inside $A$.
The parity of $i$ is unchanged. Other active nulls
remain in the completed product.

On ordered sublists subtract the contributions
of the proper sets already determined. Connected
separated evaluations isolate each remaining centered
field in the complement by [Equations (15)](overlap_schedule_field_equations_dec26.md)
**674823e519b703f01a1f50f78ac91f3258a65b38**.
The empty exterior and a test of unit common integral
isolate the number. This proves (3) also in a
number-only sector. It passes the rule to general
permitted exteriors without translating a measured
observation or using Outer (4) on that observation.

## 3. The two shells and the coefficient identity

Choose the three nested profiles with their exterior
margins. The difference $f_1-f_2$ equals one near
the middle shell and zero near both $E$ and $W$.
The minus on the inner shell cancels the odd exchange
with the middle current. Both currents remain to
the left of $E$. The inserted order uses
$\bar{\mathsf q}J$ of [Algebra (5), (15), (17)](overlap_supercharge_algebra_dec25.md)
**5d6e73239bb2937d3225e85794f27910c7446791**,
hence the positive half of $\mathcal C^1$ and
$\varsigma/4$ of $\mathcal C^3$. In the first
improvement the two Hessian terms cancel by
commutation of derivatives. In the second the
antisymmetric contraction vanishes, as for the
equal-chirality improvement and its reflection.
Outer §4 permits these single-current relations
beside the full product. The coefficient
$a>0$ and spin matrices of [Charges §§1–2](overlap_physical_charges_dec25.md)
**3748d6370edb846beba2f360eb611057151418b2**
therefore multiply the positive stress flux,
giving the minus common test derivative in (4).
Commuting a translation through the shell leaves
the divergence on the derivative of $f$, supported
away from all other insertions. Equations Theorem 1
kills that term.

For the composition the outer current may be moved
to the exterior of the inner action and back. These
crossings have the same sign because the full inner
output has the parity of the current and the active
list together. No observation has to move. Restriction
and integration preserve the required projection
margins, and an integrated number has no subsequent
incident action.

For disjoint $B,C$ of original parities $b,c$ use
final order $C,B,\mathrm{rest}$. Relative to the
shuffle into this order the crossing exponents are
$$
 bc+c(b+1)=c,\qquad b(c+1)+(b+1)(c+1)=c+1
                         \pmod 2 .
$$
A numerical output has even resulting parity. This
calculation therefore also cancels terms with one
or two numbers. For a nested term the merged inner
field is already first, leaving only the shuffle of
$B$ inside $A$ after extracting the shuffle of $A$.
The case $B=A$ is a singleton outer action.
With $h$ inner normal derivatives the outer top
plus outer order is at most
$$
 w_B+\tfrac12-h+
    \sum_{\substack{i\in A\setminus B\\\mathrm{labels}}}
                          (\Delta_i-4)+\tfrac12=w_A+1-h .
$$
Orders (2) adds back exactly $h$ normal orders.
An inner number cannot enter this term. A final
number is allowed and is detected separately.
Thus the same sublist argument proves (5), with
positive $a$ on $R_{\mathsf p_\nu}$ by (3).
The singleton odd action agrees with
[Fields (1)](overlap_full_action_fields_dec26.md)
**ba569a56e10b303433ddcf7913b4a5b994c8d2b9**
and Symmetry (5), including the minus sign on
$e_\nu$. Its number vanishes by Outer (4).

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **git ls-tree**,
**git log**, **sed**, **rg** and **python3 -I -B -W error**.
The [Signs checker](check_overlap_schedule_sign_dec26.py)
**d968b108f09ca719b5b46c71c4764c23c7c2bffa**
passed 37,448 ordered products, 9,330 disjoint
shuffles and both mutation controls. The
[Equations checker](check_overlap_schedule_field_equations_dec26.py)
**181a9a0ac0cf4287cc869d7ac43f43e6f510dd14**
passed 2,670 comparisons.

Independent exact tests covered 2,751 derivative
monomials through order five with zero additional
weight at the profile position. Removing the profile
derivatives preserved all plateau evaluations and
changed 2,736 nonconstant evaluations. Adjacent
graded swaps through six labels checked 15,474
derivative placements, 50,526 nested choices and
101,682 disjoint pairs, including 11,298 pairs of
numerical outputs. I checked 160 contractions for
the mixed improvements and 60 for antisymmetric
tensors on a basis of symmetric Hessians. These
are finite algebra tests.

The decision concerns the given distributional
prescription. It assumes the pinned estimates
and selection and does not establish operator
domains, a spectral gap, a different center
background or a grade change. This is internal
AI review without external human review or
formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.

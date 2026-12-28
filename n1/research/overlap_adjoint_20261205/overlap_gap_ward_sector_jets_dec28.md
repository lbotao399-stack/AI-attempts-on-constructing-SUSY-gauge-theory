# Local Ward counterterms from separate vacuum gaps

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.
The question is whether a common mass threshold is needed to
choose a **single** local counterterm for all vacuum sectors.

Use the fitted massless SU(2) adjoint Majorana half-overlap, positive
exponent, fixed orientation and smooth collar, periodic gauge links,
four antiperiodic spin axes, zero angle and trivial imposed center.
Keep every saturated term and one division by the original signed
vacuum. Take the cutoff limit at fixed selected period, then the
selected period limit, with the same almost-every-coupling and
zero-energy qualifications. Retain the cited November analytic
hypotheses, including [Proposition 118.6, Lemmas 118.7 and 125.5](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
on pp. 954–955 and 1020–1022, manuscript blob
**693327be07b624cd7c98344da10f6c6bab533fbb**, in the adjoint
extensions used by the inputs below.

**Theorem.** The conclusion of [Lift (1)–(7)](overlap_gap_ward_lift_dec27.md)
**2bfc7e92992d2c84b69b37cf0fcae96265a36942** holds with the
gap hypothesis weakened to a strictly positive threshold in almost
every vacuum sector separately. Use the same independent source
columns and allowed equation terms. All singletons, including
their original global centering, are fixed. The new numbers may
differ from the Taylor coefficients of the mean. No negative
moment of the gap is required.

Use the following inputs at the indicated Git blobs.

* [Fibers (3)–(6)](overlap_diagonal_density_fibers_dec26.md)
  **8b774d4f37e5013115ad45d2af33023fc6f9d25b**,
  [Tempered (1)–(2)](overlap_diagonal_density_tempered_dec26.md)
  **d86d12b4a6a882aa7330ddf524ee465583071b7c** and
  [Sector identities §1](overlap_diagonal_density_charges_dec26.md)
  **f0725bfdee9839073c1b6a4699f8b62d2b297e58** before numerical removal.
* [Sector (1)–(2)](../mass_gap_20261227/gap_sector_dec27.md)
  **83446d92ef8b538238f644477c7d1870041ae275**, conditional on the
  specified nonzero separated coefficient. [Nonvanishing (1), (11)](../mass_gap_20261227/gap_nonvanishing_dec27.md)
  **db9b5c803b8e8a260c570a14ef044d43b34a7564** supplies it under
  its own physical comparison hypotheses. One can instead take
  the sector thresholds as the explicit spectral hypothesis.
* From [Connected §§1–3](overlap_gap_ward_connected_dec27.md)
  **33a85666600d0352851d8284d1390686ac34eefa** use the argument
  for a fixed sector below. From [Subtraction §§1–2](overlap_gap_ward_subtraction_dec27.md)
  **227151097cddfcf5ebc03654df07c4e3d850f2dc** use the equivariant
  contact system, the local order rules and the partition change.
  From [Null directions (1)–(8)](overlap_gap_ward_null_dec27.md)
  **f02861e403875725d3b58c508a34430e15121453** use the independent
  columns, their inverse and the removal of the selected null
  directions. These steps use no Taylor expansion of a sector mean.

## 1. The linear system at a single vacuum

Use the probability measure $\mu$ in Fibers, its sector index
$\lambda$, the vacuum projection $(\mathsf E_0)_\lambda$ and
Hamiltonian $H_\lambda$. In each good sector choose any
$0<d_\lambda\le1$ below its positive threshold. For time
$t\ge0$ the spectral theorem gives
$$
 \|e^{-tH_\lambda}-(\mathsf E_0)_\lambda\|
       \le e^{-td_\lambda}.
$$
Fix a list $I$ of $n\ge2$ compact polynomial slots with joint
test $\Phi$ in translated cubes of fixed size. Write $R$ for the
diameter of their centers. Some axis has spread at least $R/2$.
Its largest consecutive gap is at least $R/(2(n-1))$.
By Fibers (6) put it in the time direction, including the local
mixing on both sides. All changes factor across a positive gap.
The heat margin costs a bounded length, absorbed in the constant
because $d_\lambda\le1$. For the connected coefficient
$W_\lambda=\log Z_\lambda$ of the normalized sector functional,
projecting at that gap factors the moment series, so its mixed
logarithmic coefficient vanishes. Telescoping each partition
as in Connected §1 and using Tempered on each slab gives
$$
 |W_\lambda(I)(\Phi)|\le
 C_I e^{-d_\lambda R/(2(n-1))}\|\Phi\|_{C^{r_I}} .                  \tag{1}
$$
The fixed-box Fourier series argument there gives the joint
test bound from product tests, with $r_I=nr_0+4n+2$ for the
individual order $r_0$. For momentum derivative order $k$,
the relative cube sum is bounded, up to a fixed factor, by
$$
 \sum_{\substack{m\ge0\\\mathrm{diameter\ shells}}}
  (1+m)^{4(n-1)+k}e^{-d_\lambda m/(2(n-1))}<\infty .
$$
Thus each homogeneous Taylor coefficient at zero exists on
the plane of conserved momenta. There is no integration of
this bound over $\lambda$. For a singleton use the sector
mean on a unit-integral test. It is measurable and bounded by
Fibers (4) and Tempered (1), with integral zero by global
centering. Only the **global** singleton must vanish.

In the coordinates $v[j]$ of Null directions (3), let $\eta$
denote their sources. The assigned weight of a base column
$v$ of weight $\Delta$ is $\Delta+2j$. After Null directions
(6), the sector product $Z^\circ_\lambda$ depends only on the
sum of the sources for each base column. Thus its connected
coefficient is $W_\lambda$ of the base list. Use the common
equivariant field and numerical contact coefficients
$X^\circ,b^\circ$ of Lift §1. For divergence direction $\xi$
of either chirality or of the stress, set
$\mathfrak d^\circ=\partial_\xi-\partial_{X^\circ}$ there.
The sector identity and the unit constant term give
$$
 \mathfrak d^\circ Z^\circ_\lambda=b^\circ Z^\circ_\lambda,
 \qquad \mathfrak d^\circ \log Z^\circ_\lambda=b^\circ.             \tag{2}
$$
The second equation is linear in the connected coefficients.
No logarithm is taken at a gauge configuration or at a
vanishing Pfaffian.

For a nonempty list let $w'_I$ be its budget in Lift §1.
In (2) take total degrees through $h=w'_I+s$ with $s=1/2$
for the currents and $s=1$ for the stress. For a field output
with $k$ profile derivatives, Lift (1), (4) give the new
budget $h-k$. The current insertion with $l$ internal
derivatives has budget $h-1-l$ before its $1+l$ derivatives.
The corresponding multipliers are homogeneous. For one such
multiplier $P_k$ and the linear map $L$ adding the incident
momenta, including the distinguished profile, degree $n$ of
the input gives degree $n+k$ or zero. Hence
$$
 [P_k(p)W_\lambda(D;Lp)]_{\le h}
   =P_k(p)[W_\lambda(D;\cdot)]_{\le h-k}(Lp).                     \tag{3}
$$
Here $D$ denotes the resulting base list. A negative budget
keeps no degree. Every numerical term has degree at most $h$.
The empty spectator equation has zero number and zero
divergence by translation invariance.

## 2. Simultaneous centering without a uniform gap

Use real coordinates for the complex Taylor tensors, in
finite-dimensional spaces at each fixed base list and degree.
A coordinate $i$ includes the list, degree, tensor component
and real or imaginary part. Use one coordinate for the same
base coefficient at **all** occurrences of the levels $j$.
Write $w_i(\lambda)$ for its value. Set unused values on
the exceptional set to zero. Include the prescribed linear
identities for marked permutations, multilinearity, zero odd
numbers and the intrinsic momentum plane, or take coordinates
on those subspaces from the start. For each real component
$r$ of (2)–(3), write $s_r$ for its finite incident set,
$a_{ri}$ for its real coefficient and $b_r$ for its number.
The same local tensors work in every sector by Sector identities,
so
$$
 \sum_{\substack{i\in s_r\\\mathrm{jet\ coordinates}}}
              a_{ri}w_i(\lambda)=b_r
                \quad\text{for almost every }\lambda.             \tag{4}
$$
Finiteness follows from the finite subsets of a fixed list,
the finite derivative order, and the finite column spaces
through the output weight. No bound on the number of rows
is needed.

On the real vector space of all real functions of $\lambda$,
the integrable functions form a subspace. Extend their
integral linearly to the whole space by extending a basis.
Call the resulting functional $L_0$. Put $u_i=L_0(w_i)$.
The **whole** left side of (4) is integrable, being almost
everywhere constant. Thus
$$
 \begin{aligned}
 \sum_{\substack{i\in s_r\\\mathrm{jet\ coordinates}}} a_{ri}u_i
 &=L_0\!\left(
       \sum_{\substack{i\in s_r\\\mathrm{jet\ coordinates}}}a_{ri}w_i
          \right)=\int b_r\,d\mu=b_r,\\
 u_i&=\int w_i\,d\mu=0 \qquad (i\text{ a singleton}).
 \end{aligned}                                                       \tag{5}
$$
One extension is used for all weights, orders, profiles and
chiralities. Changing a representative on a null set changes
it by an integrable function of integral zero. Positivity of
$L_0$ is unnecessary. It acts only on numerical coordinates
of local changes, never on the physical measure or its limit.

Fix the finite group of lifted proper signed axes, charge
modulo four and reflection with order reversal as in
Subtraction §1 and Null directions §§1–3. Use the
equivariant choices **before** forming (4). Indeed a transformed
contact identity on the original lists is again a contact
identity. Averaging the complete system there preserves the
distinguished insertion and the equation since the identity is
linear in the contact coefficients. It passes to sector
operators by Sector identities §1. The injection, complement
and level assignment are equivariant, and (3) commutes with
the linear change of momenta. Consequently, for the real
linear map $A$ in (4), the group actions $\rho,\sigma$ on the
unknowns and rows obey $A\rho(g)=\sigma(g)A$ and
$\sigma(g)b=b$. The zero singleton condition is stable.
Reflection with conjugation acts real linearly. For the group
$G$ replace $u$ by
$$
 \frac{1}{|G|}\sum_{\substack{g\in G\\\mathrm{counting}}}\rho(g)u .
                                                                    \tag{6}
$$
Equation (5) survives and left multiplication permutes the
terms. Each permutation of marked slots already holds by
the linear identities in (4). No individual vacuum was assumed
charge invariant. When the uniform bounds of Connected hold,
the integrable coefficients before (6) are exactly their
means. Connected §3 makes (6) the identity on those means.

## 3. Return to the actual hierarchy

Use the invariant coefficients (6) through $w'_I$ at each
indexed list and zero empty coefficient. Denote this numerical
functional again by $u$. Each entry is a polynomial on the
conserved momentum plane. Connected §2 identifies it with a
diagonal numerical change of precisely the allowed order.
The inverse coordinate map of Null directions §2 costs at
most the fall of the weight in derivatives. By (3), (5)
and (6) every component obeys $\mathfrak d^\circ u=b^\circ$.
For every allowed separated exterior $W_{\rm ext}$,
$$
 \begin{aligned}
 Z'[\eta;W_{\rm ext}]&=e^{-u[\eta]}Z^\circ[\eta;W_{\rm ext}],\\
 \mathfrak d^\circ Z'&=
 e^{-u}(b^\circ-\mathfrak d^\circ u)Z^\circ=0 .                    \tag{7}
 \end{aligned}
$$
On a finite list the exponential selects unordered disjoint
even blocks of size at least two. Its inverse uses $+u$.
It restricts under deletion, factors across a gap and gives
conjugate changes on opposite open reflection halves. The
reflected quadratic form is the original one on the changed
words. All single field normalizations and the plateau
bracket of Lift §3 survive. The commutator differentiates
the earlier coefficients as in Lift (6). For a selected null
direction $v[j]-v[0]$, elimination restores the negative
band of degrees $w'_{v,I}<n\le w'_{v,I}+2j$ by the **same**
coefficients in both truncations, exactly as in Lift (7).

[Measured (1)–(6)](overlap_gap_ward_measured_dec27.md)
**c764b5046916274e977075e67ae988b315510e36** uses only the
finitely many numerical changes at the requested list, their
order bounds and factorization. Each resulting finite constant
is independent of the measured test and the cutoff and period
indices. Thus its argument and [Ordered (1)–(5)](overlap_joint_currents_ordered_dec28.md)
**a2106e98cc36c0c0179f8c95f14cdcdd39bf1bb8** apply under
their own analytic hypotheses. Keep the same measured contact
changes, signed division, angle labels and zero-vacuum strata.
This removes the common threshold from this Ward construction.
It does not prove a spectral bound for the direct integral,
separate raw gauge and gluino limits, or removal on a prescribed
complement with all equation columns suppressed.

[WardSectorJets.lean](WardSectorJets.lean) proves the degree
criterion in (3), the restored band, and (5)–(6) for arbitrary
index sets. Equations (5)–(6) use a probability measure,
integrable singletons of mean zero, the row identities almost
everywhere and the stated equivariance. The analytic derivation of (4)
and the application to the original hierarchy above are written
arguments. In the built Lean 4.19.0 environment from
[the Xu package](../mass_gap_formal_20261227/lean-toolchain), run

~~~sh
cd n1/research/mass_gap_formal_20261227
lake env lean -j2 --trust=0 ../overlap_adjoint_20261205/WardSectorJets.lean
~~~

All six theorem reports use only `propext`, `Classical.choice` and `Quot.sound`.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

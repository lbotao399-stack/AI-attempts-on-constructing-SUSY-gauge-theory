# Building the finite inputs to Xu from the adjoint overlap regulator

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Task overlap-adjoint-20261205. Input 795f3acc99d54d6823a28486dfabe12b4e43889e,
including main 0b7de3e016ba79506d327be9a905299f26f3d38c.
Work in [the formal directory](../mass_gap_formal_20261227/XuGap)
and this note. B01 and B09, U1 construction and limits.
No grade or gate change.

The first finite input needed here is an operator estimate
on the *actual* four adjoint transports in the support of the common
measure. A frame supplied with its own commutator estimate would leave
the link to the physical measure open. We construct these transports
starting at the link integral, keeping the constants independent of
the number of links. The spectral threshold of a physical translation
generator in the reconstructed Hilbert space is a separate question.

## 1. Conventions and inputs

We use the following formulas in the specified revisions.

| Local reference | Blob | Data |
|---|---|---|
| [Gauge §1](../overlap_adjoint_20261205/gauge_weight.md) | b48862a87ad76d1e70707bb647f582671a73238f | smooth collar, unnormalized autocorrelation, Wilson exponential |
| [Measure §§1–3](../overlap_adjoint_20261205/measure_and_chiral.md) | 1fd51842e3580d4434ec28a75565c891257b1d13 | one adjoint field, positive Berezin exponent, spin matrices, ordering, orientation |
| [Trajectory §1](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 | periodic gauge field, four antiperiodic spin directions, zero mass, trivial background |

The side in lattice units is $n=d/a_N$. The gauge results work for
all positive integers $n$ and all real $\beta$, so the prescribed value (1)
of Trajectory can be inserted at each cutoff. Spin signs are on crossing
steps. We keep the even volume convention of Measure for the vacuum
orientation. All links are integrated. No index cut, extra determinant
factor, $\theta$ phase or fixed holonomy appears. A free configuration is
used as a point of strict positivity, never as the integration domain.

The reference for the dimensionless operator is
[the November lattice directory](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice)
at 986dd35e0c0c930b90b0cd5886fb066ff7126be0. We use the displayed
matrices, mass and normalization there. The calculations below are
implemented directly in the repository's Lean 4.19 project. No donor
module or theorem is imported.

## 2. Integral and support

Realize $SU(2)$ by unit quaternions. The identification sends
$q=a+bi+cj+dk$ to
$$
 \begin{pmatrix}a+bi&c+di\\-c+di&a-bi\end{pmatrix}.
$$
Indeed the three imaginary units have the quaternion relations in
this representation. The determinant is the norm squared and the
second row is forced by unitarity and determinant one. In particular
the ordinary fundamental trace is $2a$. Multiplication by the adjoint
shows that the squared operator distance of this matrix from the
identity is the quaternion squared distance $2-2a$.

[GaugeCollar](../mass_gap_formal_20261227/XuGap/GaugeCollar.lean)
uses this quaternion model throughout. Lean proves the trace-defect
identity by the norm square of $q-1$. Haar measure is normalized on
the compact group itself. Right invariance follows by uniqueness of
the normalized left invariant measure after a right translation.
Write $b(t)=\exp(-1/t)$ for $t>0$, zero otherwise. The actual weights are
$$
 f(q)=b(1-240^2(2-2a)),\quad
 w(q)=\int f(v)f(q^{-1}v)\,dv,\quad
 W_\beta(q)=\exp((\beta/2)\,2a)w(q).
$$
Continuity, nonnegativity, conjugation and inversion invariance of
$W_\beta$, and $W_\beta(1)>0$ are verified. If $w(q)\ne0$, there
exists $v$ with both collar values nonzero. The two distances
from $1$ are strictly below $1/240$. Their sum bounds
$\|v-q^{-1}v\|=\|q-1\|$.

[BoxHaar](../mass_gap_formal_20261227/XuGap/BoxHaar.lean)
constructs the finite product measure on
$((\mathbb Z/n)^4\times\{0,1,2,3\})\to SU(2)$. It forms $G_\beta(U)$
as the product of $W_\beta$ over the $6 n^4$ elementary faces with
$i<j$. Reversing orientation inverts the square. The transformation
$U_i(x)\mapsto g(x)U_i(x)g(x+e_i)^{-1}$ conjugates each square at its
base point. The product measure and the weighted integral are
invariant. The pure gauge partition is strictly positive by continuity,
positivity at the trivial field and full support of Haar measure.
The gauge change lemmas hold for Bochner integrals, which in Lean
can also be zero by convention for nonintegrable functions. Integrability
must be checked separately when using an observable. Positivity of the
partition here uses a proof of integrability.

## 3. Site and colour space

[AdjointColor](../mass_gap_formal_20261227/XuGap/AdjointColor.lean)
constructs $\mathrm{Ad}(q)$ by conjugating the three imaginary basis
vectors. On an imaginary quaternion $X$ the displacement is
$(q-1)Xq^*+X(q-1)^*$, of norm at most $2\|q-1\|\|X\|$. The real
rotation law, transpose, continuity and its complexification are checked.
The squared displacement estimate is added for the real and imaginary
parts of a complex colour vector. All matrix norms are Hilbert
operator norms, using counting measure.

[EdgeMatrix](../mass_gap_formal_20261227/XuGap/EdgeMatrix.lean)
uses a matrix with one possibly nonzero fibre block per site row.
Its row at $x$ applies $A(x)$ to the vector at $p(x)$. Matrix
composition therefore has the block $A(x)B(p(x))$ and site map
$q\circ p$. A permutation with unitary blocks acts unitarily.
For a diagonal field of blocks the uniform fibre estimate passes
to the full operator by summing the squared bounds over sites.

[AdjointShift](../mass_gap_formal_20261227/XuGap/AdjointShift.lean)
takes $p(x)=x+e_i$ and
$$
 A_i(x)=s_i(x)\mathrm{Ad}(U_i(x)),\qquad
 s_i(x)=\begin{cases}-1&x_i+1=0\pmod n,\\1&\text{otherwise}.\end{cases}
$$
The two paths around a square have identical seam factors. Thus
$T_iT_j=\operatorname{diag}_x(\mathrm{Ad}(U_{ij}(x)))T_jT_i$ for
$i\ne j$. Combining the previous bounds gives
$$
  G_\beta(U)\ne0\quad\Longrightarrow\quad
  \|T_iT_j-T_jT_i\|\le 1/60 .
$$
The proof includes reality, gauge covariance and continuity. At
$U=1$ the shifts commute exactly. A vector fixed by even one of
these free shifts is constant up to the last link on every parallel
circle, and crossing that link makes the constant equal to its
negative. This argument has no Fourier completeness hypothesis.

## 4. Spin

[PauliAlgebra](../mass_gap_formal_20261227/XuGap/PauliAlgebra.lean)
and [OverlapSpin](../mass_gap_formal_20261227/XuGap/OverlapSpin.lean)
use the Pauli triple $X,Y,Z$. With the first factor labelling chirality,
the four gamma matrices in order are $Y\otimes X$, $Y\otimes Y$,
$Y\otimes Z$, $X\otimes I$. They are Hermitian involutions and
anticommute pairwise. Their ordered product is $Z\otimes I$.
The spin part of the antiunitary operation is
$J=I\otimes\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
The statements include $J^*=-J$, $J^2=-1$, $\bar J=J$,
$J\bar\gamma_i=\gamma_iJ$ and commutation with chirality.

## 5. Checks and scope

The first seven modules contain 132 statements. They were each
compiled with `lean -j2 --trust=0` into an isolated output directory
under the pinned project. The repository's `verify.py` audit accepted
the printouts of every public theorem and the forbidden-token scans passed.
The module hashes and umbrella imports are registered for the full replay
from the formal directory.

```sh
python3 -I -B -W error verify.py
```

These are finite construction results. Subsequent steps must prove the
Wilson kernel bound, identify the overlap operator, control the single
Majorana integral with undivided sources even at zero modes, and supply
the limit and physical hypotheses on the same trajectory. In particular,
positivity of the pure gauge partition by itself gives neither reflection
positivity of the coupled fields nor the physical mass gap.

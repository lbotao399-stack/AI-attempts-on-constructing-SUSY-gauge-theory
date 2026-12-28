# The six angular derivatives of the ordered current

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
[Kai Xu v2](https://arxiv.org/abs/2612.20720v2), lines 860–873, 1614–1684.
TeX SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**.
Input **5c54c7ddc3f663f297e5451ba18e58b2b7d9425a**.
Proof **078fee5d5a5a153d2c3a57f550bddc8934f1efe5**.
FieldMatch tree **7224f7fa00c9389035c501ce68292fd6456ae02e**.

## 1. What changes in the gap theorem

[gap_of_interior_fields](FieldMatch/InteriorGap.lean) keeps the conclusion of
[gap_of_trace_fields](FieldMatch/TraceGap.lean) after deleting the entire
five-way boundary hypothesis in [the input](FieldMatch/InteriorExpansion.lean).
The [spacelike limit](overlap_edge_fields_dec28.md) identified the value at
each fixed separation. The missing derivative identities on the upper
hemisphere now follow from spin covariance of the actual ordered product.
They hold at **every** positive energy cut.

The proof uses the same joint spectral calculus, strongly continuous
unitary spin action, point multiplet, scalar invariance and charge
identification. Neither the derivative identities nor the fixed-separation
limit uses the chiral ring. Their use in the gap implication still
requires the common short-distance expansion and magnetic comparison.

## 2. One enlarged spectral band

For the energy projections $P_d$ choose $0<d<b<e<\eta$. For $g$ near
the identity, the forward spectral support below $d$ is carried into
the band below $b$. [SpinCarry](FieldMatch/SpinCarry.lean) gives
$P_bT(g)P_d=T(g)P_d$ for the matched unitary action $T$. Average
$T(g)P_dx$ with a smooth nonnegative bump $f$ of Haar integral one
in that neighborhood. For a matrix arc $c$ through the identity
with derivative $A$, left invariance gives

$$
\begin{aligned}
T(c(s))\int f(g)T(g)P_dx\,dg
 &=\int f(c(s)^{-1}g)T(g)P_dx\,dg,\\
\left.\frac{d}{ds}\right|_{s=0}
\int f(c(s)^{-1}g)T(g)P_dx\,dg
 &=\int df_g[-Ag]\,T(g)P_dx\,dg .
\end{aligned}
$$

[The derivative](FieldMatch/SpinSmooth.lean) is another test in
the same strict band. Compact support supplies the integrable
majorant. [The averages](FieldMatch/SpinDensity.lean) tend in norm
to $P_dx$ as the neighborhoods shrink. The same $e$ works for the
whole approximating sequence. Differentiation never acts on $P_d$.

## 3. Differentiation between ordered fields

For logarithmic separation $t$, direction $v$ with $v_0>0$ and
spectral momentum $p$, use [the reflected spatial convention](FieldMatch/TubePull.lean)

$$
z(p)=-e^{-t}(v_0 p_0+i\,\mathbf v\cdot\mathbf p).
$$

On the forward cone, for $\Re z(p)\le k-r\|p\|$ with $r>0$ and
a linear perturbation $\|w\|\le r/2$, [the remainder](FieldMatch/TubeRemainder.lean)
satisfies
$$
|e^{z(p)+w(p)}-e^{z(p)}-w(p)e^{z(p)}|
\le 24 e^k r^{-2}\|w\|^2.
$$

For the current and scalar in either order, write $X_E,Y_E$ for
their cuts at energy $E$ and $e^z$ for the spectral multiplier.
[TubeProduct](FieldMatch/TubeProduct.lean) differentiates the norm limit
$$
\lim_{E\to\infty} P_de^{-z/2} X_E e^z Y_E e^{-z/2}P_d .
$$
Split the middle factor into two equal parts. Locally keep positive
heat time $\delta$ in each. For a polynomial bound $K(1+E)^k$, the
[leg increment](FieldMatch/TubeLegs.lean) from $n$ to $E\in[n,n+1]$
costs at most $K(3n)^k e^{-\delta n}$ for large integers $n$.
Covariance of [the two legs](FieldMatch/TubeCovariance.lean) uses
the strictly contained vector supports. This avoids commuting a boost
past a sharp cut.

For the Pauli matrix $P(v)$ and traceless slope
$A=\left(\begin{smallmatrix}a&b\\c&-a\end{smallmatrix}\right)$ the
pullback differential is $A^\dagger P(v)+P(v)A$.
In the coordinate plane $ij$, with $e_i$ its Euclidean coordinate vector,
[the six velocities](FieldMatch/TubePlanes.lean) are the ordered
argument at $v_i e_j-v_j e_i$ multiplied by the following factors.

| Plane | $(a,b,c)$ | Factor |
|---|---|---|
| 01 | $(0,1,1)$ | $-2i$ |
| 02 | $(0,-i,i)$ | $-2i$ |
| 03 | $(1,0,0)$ | $-2i$ |
| 12 | $(i,0,0)$ | $2$ |
| 13 | $(0,-1,1)$ | $2$ |
| 23 | $(0,i,i)$ | $2$ |

[TubeIdentity](FieldMatch/TubeIdentity.lean) divides by this nonzero
factor after differentiating the spectral argument complex linearly.
The other derivative is real. It gives the two external vector
derivatives and the variation of the current coefficient.
[The current](FieldMatch/TubeColumns.lean) keeps the factor
$-1/(2c_X)$ with the source anomaly coefficient $c_X$. For a
spinor $u$ the array with entries $u_i\overline{u_j}\overline{u_l}$
lies in the complex span of the rotated arrays. Its derivative lies
in the same span by closedness in eight complex coordinates.
No topology on the space of field symbols is used.

[TubeFinite](FieldMatch/TubeFinite.lean) selects finitely many spatial
rotations including the identity. [TubeClosed](FieldMatch/TubeClosed.lean)
realizes all three differentiated readings on this list, on a space
of tests stable under each of the six derivatives. The tests and
their derivatives are chosen before $t,v$. [TubeEquator](FieldMatch/TubeEquator.lean)
then applies the density argument in §2. The [spatial error](FieldMatch/EdgeError.lean)
uses the interior finite modes and the two radial readings, followed
by compression back to $d$. No uniform interchange of the spacelike
and short-distance limits is assumed.

## 4. Checks and scope

I ran [verify_match.py](FieldMatch/verify_match.py) with Lean 4.19.0
6caaee842e94, -j1 --trust=0, --jobs 2 and --union pointing to the
[rebuilt parent](overlap_reflected_fields_dec28.md#6-reproduction).
For a standalone build use [the source replay](overlap_angular_fields_dec28.md#reproduction).
The source plan after integration agreed byte for byte.

| Stage | Modules | Reports | Inputs SHA-256 | Audit SHA-256 |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | `9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0` | `45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf` |
| Matching | 291 | 959 | `a25487249d60f6ea229099f9f9809090f2aff9df8fe8b2a66eede2c5fd0f2b13` | `fc288151d694debf8f687f24ac25bebcbaff39d0cc5d9472e178ba619524d0e9` |

Only `propext`, `Classical.choice` and `Quot.sound` occur.
The [independent internal AI review](orbit_review_dec28.md) covers
the 40 added modules, the six signs and the input comparison.
The common graded sector, local fields, stress law, charges, magnetic
comparison and interior expansion data remain hypotheses. In particular
the radial readings of both displacement words and the weighted
remainder estimates have to be established on those fields.
No unconditional mass gap or score change follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

# Resolving the charge from one signed vacuum functional

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the hypotheses of
[Spin sectors](spin-sectors.md), [Charge scales](charge-scales.md)
and [Scalar flux](scalar-flux.md) on the original AP selection.
All statements concern the physical matrices under the specified
field estimates, for any **fixed** finite cut. We allow a signed
sector weight, in particular the fully periodic comparison on
the large selected periods. No rank assumption on a lowering
block is made.

## 1. A small cluster in a weighted sector integral

Use the vacuum law $\mu$ of Spin sectors and set
$w_a(F)=\int a z_F\,d\mu$ with $|a|\le1$. Here $a$ is a density,
not a spacing. Include the unit among the local fields, keeping
the AP centering for the other fields. Take a normalized cluster
$X_l$ of finitely many separated smooth fields at scale $1/M$,
$M=a_0/a_l$ in reference units, using the thin coordinates
$I_l$ on the **unnormalized** profiles as in [Low words](low-words.md).
Take bounded inputs and fixed smooth shapes. The following holds
uniformly over the densities:
\[
       |w_a(X_l)-w_a(1)\omega(X_l)|\le C_\epsilon M^{-3+\epsilon}.
                                                                    \tag{1}
\]
If the cluster is neutral under the physical quarter turn, or is
projected onto that character, the exponent $3$ can be replaced
by $6$. More precisely there exist two fixed neutral centered
physical scalars $T_1,T_2$ through dimension six such that
\[
 w_a(X_l)=w_a(1)\omega(X_l)
     +\sum_{i=1}^2 c_{i,l}(X)\,w_a(T_i)
     +O_\epsilon(M^{-8+\epsilon}),\qquad
          |c_{i,l}(X)|\le C_\epsilon M^{-6+\epsilon}.                \tag{2}
\]
The $T_i$ can be tested with unit-integral profiles. No independence
of their vacuum functions is required. In particular this bounds
contamination at the scale of the first physical lowering, where
an undifferentiated $o(1)$ comparison would be inadequate.

**Proof.** Expand through any fixed order $v$ at fixed positive
distance from a reflection plane, using
[Expansion (2),(4)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md).
In physical coordinates the coefficient of a field of dimension
$u$ in the cluster is $O_\epsilon(M^{-u+\epsilon})$, and the
reflected error through $v$ costs $O_\epsilon(M^{-v-1+\epsilon})$.
Indeed by Charge scales (2), after the volume factor $M^{-4}$
per profile a component of original input dimension $j$ costs
$M^{-j+o(1)}$. This cancels the input dimension in the expansion
bound, including lower admixtures. The unit in a cluster can be
handled separately. The scalar term is the actual AP mean.
A fixed finite symmetry projection on the local coordinates
may be used, or average the expansions of the input orbit with
the charge character. The vacuum reading in a signed weight is
the inner product with $\bar a$ in the invariant space. Hence
the reflected error estimate also bounds that reading with the
same precision since $\|a\|_2\le1$. Taking the first nontrivial
dimension three proves (1).

For (2) take $v=7$. Sector evaluation kills non-scalars, derivatives
and supersymmetry variations, by Sectors Theorem 4(a). Neutral
scalars have even dimension. To see this on the free labels let
$p,m$ count gluinos of the two chiralities and $D$ count derivatives.
Spin zero requires $p+D,m+D$ even. Neutrality says
$p-m=0\bmod 4$, so $3(p+m)/2+D$ is even. Curvatures contribute
two each. These multiplicity restrictions persist on the physical
quotient by the compact comparison. Through four the two centered
scalars are contracted variations as in Scalar flux §§1–2.
Through six the entire centered scalar quotient by divergences
has dimension seven and the span of contracted variations has
dimension five there. Fix any two representatives of a complement.
Thus only the dimension-six coefficients can contribute and
their projection uses a fixed bounded map. This proves (2).
It is a statement about the actual selected functional in the
continuum limits, without changing the vacuum subtraction.

There is a useful generalization of (1). For any fixed distant
even word $F$ with separated smooth supports,
\[
      w_a(F X_l)= w_a(F)\omega(X_l)+O_{F,\epsilon}(M^{-3+\epsilon}).
                                                                    \tag{3}
\]
Choose the cluster center and the placement of $F$ so that
the cluster has positive heat margin on the right of the
slab operators of $F$. For arbitrary fixed separated profile
pieces of $F$ one can first arrange distinct times by a generic
rotation and a finite subdivision as in Spin sectors §3, then
place the cluster to their right. Equivalently choose $F$ from
the time-ordered total family there to start with. Apply the
bounded slab operators to the reflected expansion before testing
against $\bar a$. This proves (3) in this separated placement.
Here the dimension-three term cannot in general be discarded,
since the local output now has a spectator.

## 2. A nonsingular measurement even at zero empty reading

Suppose $a\ne0$ in $L^2$. Pick a fixed distant $F$ with
$b=w_a(F)\ne0$. Such a word exists by Spin sectors (5), using
a finite linear combination of the time-ordered total family.
It can be translated to the required placement by four-space
translation invariance in every sector. When $w_a(1)\ne0$
take $F=1$. This is the only extra test needed to handle
cancellation in the signed empty reading.

Fix the source space $U$ and full target space $V$ of one
charge block as in Charge scales §3, before cancellation of
any pairs. Use thin coordinates on the quotient with the
fixed free complements and compact intertwiners tending to
the identity. Let $d_l=\gamma_l I_l^{-1}qI_l$ in these
coordinates, $|\gamma_l|=M^{-1/2}$. A unit slot is included
separately whenever required, with profile integral one in
the normalized coordinates. For $v\in V$ and $u\in U$
write $X_j(v),Y_j(u)$ for the normalized insertions on the
same small positive-half profile $f_j$ in thin units.
The index $l$ is implicit and $j$ ranges over a fixed
finite collection. Put
\[
 \begin{split}
   G_l(v,v')&=\sum_j w_a\big(F\,(\Theta X_j(v))X_j(v')\big),\\
   H_l(v,u)&=\gamma_l\sum_j w_a\big(
      F\,(\Theta X_j(v))\,{\cal J}(\partial\chi_j)Y_j(u)\big).
 \end{split}                                                       \tag{4}
\]
Here $\Theta$ reflects in the plane of the small profiles,
and the sign of the flux is for an interior field to its right.
Take $\chi_j$ one near the interior support, zero near the
reflected test, with a separated transition and no other fields
inside. Centers, profiles and the reflected fields in (4) use
the physical AP prescription even for a signed $a$. The
spectator $F$ is outside. No boundary variation of $F$ is
needed.

There are choices of the $f_j$ and of the target basis such
that, with $\Gamma>0$ the fixed free Gram form,
\[
           G_l=b\Gamma+o(1),\qquad
           H_l=G_l d_l,\qquad
           d_l=G_l^{-1}H_l\quad(l\text{ sufficiently large}).       \tag{5}
\]
Indeed use the free separating half-ball profiles of
[Sectors §6](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md).
Their Gram has just the free equation kernel and is positive
definite on the complementary coordinates. A unit slot is
orthogonal to the centered free fields and detected by adding
one unit-integral profile. Use the common compact change of
basis before restricting to the target block. The reflected
AP Gram converges to $\Gamma$ by the same free comparison.
Apply (3) entrywise to get the first assertion. This proof
needs no positivity of $G_l$ and gives
$\|G_l^{-1}\|\le2/(|b|\lambda_{\min}(\Gamma))$ eventually.

For the second assertion the shell substitution holds with
the same coefficients in the sector reading. One can see this
without postulating a current on another boundary condition:
the AP local substitution with all exterior words gives equality
of the corresponding separated word vectors. In fact translate
the complete small configuration to positive time and test
the difference against the total family on the other side.
The same holds after including the fixed exterior $F$, choosing
a further plane beyond the entire configuration. Project the
vector equality to the invariant subspace and test against
$\bar a$. The smearing is common on the input and output
because the physical charge action commutes with translations
and profile derivatives are included in the field space.
This gives the matrix product in (5) exactly, including lower
terms. Taking $a=a_I$ of Spin sectors realizes these readings
with the corresponding spin choices in (1) there.

## 3. Relative comparisons on the nonperturbative scales

In a residual-charge block, $G_l$ with $F=1$ uses neutral
words. Write $G_l^0,H_l^0$ for the AP matrices with $a=1$
and $F=1$. Put $b=w_a(1)$ in this paragraph. Equation (2)
and the exact Ward identities give
\[
 \begin{split}
 G_l-bG_l^0 &=\sum_{i=1}^2 w_a(T_i) C_{i,l}+R_l ,\\
 H_l-bH_l^0 &=\left(\sum_{i=1}^2 w_a(T_i) C_{i,l}+R_l\right)d_l,\\
 \|C_{i,l}\|&\le C_\epsilon M^{-6+\epsilon},\qquad
                 \|R_l\|\le C_\epsilon M^{-8+\epsilon}.            \tag{6}
 \end{split}
\]
Here no first lowering has been used in constructing $C_{i,l}$
from the ordinary product. In particular the entire effect on
any source $u$ is bounded by
\[
  \|(H_l-bH_l^0)u\|
             \le C_\epsilon M^{-6+\epsilon}\|H_l^0 u\| .
\]
The constant uses the bounded AP Gram inverse. For a unit
vector with $\|d_lu\|=M^{-6s+o(1)}$ this improves the absolute
power to $M^{-6(s+1)+o(1)}$ as an upper bound. The improvement
is lost by estimating two unpaired fluxes to absolute precision
only. It also applies to $b=0$, as a bound on the remaining
signed reading.

For any choice of spectator from §2, let $\Delta_j$ be the
filtration drops of the actual physical pairs in the block,
with multiplicities in increasing order. The positive singular
values in decreasing order obey
\[
 \begin{split}
   \sigma_j(H_l)&=M^{-\Delta_j+o(1)},\\
   \sigma_j\big((b\Gamma)^{-1} H_l\big)
                    &=(1+o(1))\,\sigma_j(d_l).                    \tag{7}
 \end{split}
\]
All other singular values are exactly zero eventually. Indeed
$(b\Gamma)^{-1}G_l=1+o(1)$ acts on the left alone. Apply
the min-max principle in both directions to (5) and use
Charge scales (3). This compares even the smallest positive
singular value relatively, with no rate for the convergence
of the free Gram required. At $F=1$ and $b\ne0$ the same
singular-value comparison of $H_l$ with $bH_l^0$ has relative
error $O_\epsilon(M^{-6+\epsilon})$ by (6).

Thus the flux matrix in a nonzero comparison functional suffices
to detect each page by the scale of its singular values. Its
entries in prescribed physical units still require the ordinary
inverse and the identification of representatives. These
results do not evaluate the matrices on the selected sequence
or imply that a particular lowering is nonzero.

[Checks](test_np_signed_gram.py) include a signed law with
zero empty reading, the neutral dimension parity, simultaneous
lowering blocks, exact kernels and the relative comparison.

# First source derivative on a singular Majorana background

This is a finite-cutoff refinement of the
[two-source link derivative](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/supercurrent_link_variation.md#1-differentiate-the-source-before-removing-the-mass).
It concerns a fixed background and an ordinary source border, not an
estimate uniform near the singular stratum.

## Which Taylor terms can contribute?

Take a formal skew family with kinetic block $A(t)$, $q$ ordinary source
columns $X(t)$, and skew source contact block $H(t)$. Order a fixed
kinetic complement, the $r$ kinetic null vectors of $A(0)$, then the
sources. In that basis $A(0)=A_{\rm reg}\oplus0_r$. For even $q\le r$,
the bordered Pfaffian vanishes in every order below $h=(r-q)/2$;
its $t^h$ coefficient in the displayed basis is

$$
 \operatorname{Pf}(A_{\rm reg})\operatorname{Pf}
 \begin{pmatrix}
 A'_{\ker\ker}(0)&X_\ker(0)\\
 -X_\ker(0)^T&0
 \end{pmatrix}.
$$

For a Taylor monomial of any matching, an edge of order $k$ with
$s$ source endpoints covers at most $s+2k$ null endpoints. In
particular, null-null and null-regular edges start at order one.
Summing over a matching gives $r\le q+2\,\deg$. At equality every
edge must use all its capacity. The only possibilities are
regular-regular edge at order zero, null-source edge at order zero,
and null-null edge at order one. These are exactly the matchings in
the product above, with the same signs because the regular block
occupies the first contiguous set of indices. This proves the formula
even if the displayed coefficient itself is zero. It also applies
to an ordinary Taylor expansion when the needed derivatives exist.

## Projecting the actual Schur derivative

Write $L=\not D+2B^\dagger B$, $G=L^{-1}$,
$D=2-4BGB^\dagger$ and $A=C_sD$. Use the fine and site charge pairings
$C_f,C_s$ and the Majorana transpose identities
$G^T C_f=C_fG$ and $(B^\dagger)^T C_f=C_sB$.
Let $z_i$ be fixed site null columns at the base point and
$\psi_i=2GB^\dagger z_i$ their fine zero modes. Then

$$
 BG B^\dagger z_j=\tfrac12 z_j,\qquad
 z_i^TC_s B G=\tfrac12\psi_i^TC_f,\qquad
 z_i^TC_s B G B^\dagger=\tfrac12 z_i^TC_s .
$$

The last identity also follows by transposing $Dz_i=0$ using the
skewness of $C_sD$. Differentiate the Schur expression in the fixed
frame and use $G'=-G L'G$:

$$
 D'=-4B'GB^\dagger-4BG(B')^\dagger
      +4BG[\not D'+2(B')^\dagger B+2B^\dagger B']GB^\dagger.
$$

In $z_i^T C_sD'z_j$, the $2(B')^\dagger B$ term cancels the
second term in $D'$, using $BG B^\dagger z_j=z_j/2$.
The $2B^\dagger B'$ term cancels the first term using the corresponding
left identity. Therefore

$$
 z_i^T A' z_j=\psi_i^T C_f\,\not D'\,\psi_j .
$$

If the charge frame itself varies, the differentiated $C_s$ term also
vanishes upon right multiplication by $Dz_j=0$; the remaining statement
uses the same compatible identification of the fine and site spaces.
With the source columns of the pinned two-source border, their null
projections are $u^\dagger\psi_i$ and $\psi_i^T C_fv$ in the same order.
For $r=4,q=2$, the whole first derivative of the bordered coefficient
uses just these two projected source columns, the projected fine
Dirac derivative above, and the undifferentiated regular Pfaffian.
The derivative of the scalar gapped prefactor multiplies the vanishing
zero-order border. As a check, a pure infinitesimal gauge conjugation
of $\not D$ gives a commutator whose two-null-mode projection vanishes.

The formula is a simplification on the singular stratum; it does not give
a small-singular-value estimate, a bound under the gauge integral,
or a uniform control of the full link variation.

## Verification boundary

[PfaffianThreshold.lean](PfaffianThreshold.lean) checks the per-edge
capacity inequality and its sharp equality classification for any
finite list of classified matching edges. It also checks the deletion
exchange and opposite signs for the pair exchange in the leading
adjacent swap. The full recursive alternation is now checked by a different signed-removal
argument in [PfaffianAlternation.lean](PfaffianAlternation.lean).
Neither the matching-to-Pfaffian bridge for this threshold result nor the
physical Schur projection above is claimed as a Lean theorem.

The [exact SymPy check](check_projected_majorana_derivative.py)
uses the repository's constant/sine/cosine sampler matrices. Its
corank-four two-source derivative is -80 in the specified adapted
basis, unchanged under three different sampler tangents and independent
derivatives of the source and contact blocks. Run with Lean 4.19.0
and SymPy from the repository root:

    lean lean/PfaffianThreshold.lean
    python -B lean/check_projected_majorana_derivative.py

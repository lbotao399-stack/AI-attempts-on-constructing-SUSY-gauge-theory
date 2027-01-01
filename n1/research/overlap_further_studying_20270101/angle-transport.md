# Resolving a lowering by the bare vacuum angle in a fixed field convention

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless four-AP theory of
[Common domain](common-domain.md), with both charge components
and both reflected charges. All angle-dependent formulas below
are changes made on the **original** microscopic integral.
They will let us identify the signed unit response while retaining
the variation of the representatives. They do not say that
every untransported entry has support on a single index.

## 1. The change of fields

Use the convention $k=(n_+-n_-)/4$ of [Pure chiral mass](pure-chiral.md).
For $z$ on the unit circle multiply the sector $k$
by $z^{4k}$. Thus $z^4=e^{\mathrm i\vartheta}$
in this convention. The massless vacuum denominator
is unchanged since only $k=0$ has a nonzero vacuum
coefficient. For a microscopic insertion $F$ of
definite character choose an integer lift $c$ of
its character exponent. Use **one** lift through
all subtractions of that insertion. With $T$ now
the contact exponential of [Signed charge (1)](signed-charge.md)
and $F[m]=\operatorname{pr}_m T^{-1}F$, define
\[
                F_z^{(c)}=T\sum_m z^{c-m}F[m].                     \tag{1}
\]
This is a finite Laurent polynomial in $z^4$.
Use a character projection on a representative
before this operation. The character is the
centered-letter one, which need not act linearly
on raw words of a single fixed length.

Let $\mathbb E_z$ include the sector factors and the
original division. For separated insertions one has
exactly, once the bare stencils are disjoint,
\[
 \mathbb E_z\!\left(\prod_i F_{i,z}^{(c_i)}\right)
                  =z^{\sum_i c_i}\mathbb E_1\!\left(\prod_i F_i\right).
                                                                    \tag{2}
\]
Indeed on each term with integers $m_i$ the anomaly
identity at the links requires $\sum_i m_i=4k$.
The sector phase cancels the inverse powers in (1).
This applies to any additional link coefficients.
For overlap of stencils use (1) on the entire
ordered insertion with lift $\sum_i c_i$, **including**
the counterterms at that regulator. In general
$T^{-1}$ of a product is not the product of the
two inverse transforms. For example the deletion
in Signed charge (2) is compulsory. This rule
defines the transported completion on coincidences.
It is compatible with decomposition into disjoint
groups by factorization of the contact exponential.
The same rule for a definite-character linear sum
uses the lift of the output being constructed,
including on any numerical summands in that sum.

All fixed-cut bounds and identities for these
readings consequently pass to both limits by (2).
For reflection the lift is $-c$ on the reflected
label and chirality changes sign. On positive-time
words the factors are thus conjugate phases between
the two sides of the form. The same Hilbert space
and charge domain can be used under the isometry
identifying a transported state with its original
state times its phase. This is a statement about
the transported massless family. It does not use
positivity for a general complex gauge weight.

## 2. Matrix identity in a separated frame

Fix a spanning list of independent local fields
on a finite cut after equations, and fix lifts
$c_a$ of their characters. Use separated test rows
including a test profile for the field and any
ordered exterior word, with exterior lift sum
$b_l$ on row $l$. These can be chosen with
nonsingular ordinary matrix $B$ by the definition
of the separated quotient, retaining the unit
if needed. Use the same rows on the flux profiles,
of current lift $\sigma=+1$ or $-1$ according to
chirality, calling that matrix $J$. For a source
with lift $c_i$ use (1). Put
$D_b=\operatorname{diag}(z^{b_l})$ and likewise
$D_{\rm out},D_{\rm in}$ on the field lists. Then
\[
 \begin{split}
 B(z)&=D_b B(1)D_{\rm out},\\
 J(z)&=D_b J(1)D_{\rm in}\,z^\sigma,\\
 Q(z)&=D_{\rm out}^{-1} Q(1)D_{\rm in}\,z^\sigma,
                      \qquad Q=B^{-1}J .                          \tag{3}
 \end{split}
\]
At finite cutoff the first two statements hold,
and the last whenever the minor is nonsingular.
At fixed test positions it is nonsingular eventually
in the ordered limits by convergence to the chosen
minor. A finite regulated matrix obtained by solving
these rows need not reproduce the other rows until
the physical limits. The same proof for a two-field
input gives the factor $z^{c_i+c_j-c_a}$ on a
product coefficient. It persists for the single
subtraction of [Common product](common-product.md)
by linearity of its extractions and finite parts.
Components of different rational powers of the
spacing do not need to be separated at cutoff.

At finite spacing the derivative of the full density
in the Ward formula differentiates no angle factor.
The rank is locally constant on the open collar,
and the extended weighted density vanishes at its
boundary as in [Ward §1](ward-density.md).
In particular (2) for a tested shell holds for the
**sum** of all terms of Ward (3) at that angle.
Individual terms generated by varying the links,
fermions or spectators need not carry the same
phase as the flux. Applying a phase rule separately
to each without its contacts would not prove (3).


## 3. Reduced grading and what the Fourier coefficient means

Use the reflected convention of [Filtered charge](filtered-charge.md)
with $\sigma=-1$, or reflect all signs to use the
plus field of Pure chiral mass. In reduced coordinates
take $c=\sigma r$, where $r$ counts the odd letters,
and put $t=z^{4\sigma}$. Use the compatible
inclusions, projections and pair inverses at
$z=1$ and transport **their fields** by (1) with
the indicated source and output lifts. This is
well defined even on a linear combination of
different integer charges because (1) uses the
same lift on the whole vector. A homotopy uses
the opposite current phase. More explicitly,
conjugate every degree-zero matrix at its endpoints
as in (3) without $z^\sigma$ and every homotopy
with $z^{-\sigma}$. The identities for composition,
the four contractions in Filtered charge (4)
and all filtered chain identities are preserved
since the factors on internal lists cancel.
There is no new inversion at a singular angle.

Write $D_s,\mu_s$ for the actual reduced
coefficients of drop $s$ at $z=1$. By Filtered
charge (5) and Common product §4, (3) gives
\[
             D(t)=\sum_{s\ge0}t^s D_s,\qquad
             \mu(t)=\sum_{s\ge0}t^s\mu_s .                         \tag{4}
\]
Indeed $c_{\rm in}+\sigma-c_{\rm out}=4s\sigma$
on $D_s$ and the corresponding two-input
difference is the same on $\mu_s$.
These are ordinary polynomials on each finite
cut in the indicated orientation. Thus (4)
extends the identities of reduced complexes to
$t=0$ by polynomial equality. No microscopic
measure at a complex zero of the fugacity is
required. On a fixed cut all coefficients can
equivalently be read at any equally spaced roots
of unity of order larger than the degree, by
the finite Fourier inverse.
For example $[t]D(t)$ carries the first
nonperturbative differential after taking
$H(D_0)$. It includes the terms with integer
mixing from (1). Under a change of representatives
$1+tR+O(t^2)$ the change of this coefficient is
$[D_0,R]$ and vanishes on that cohomology.
For an arbitrary angular transport without
this regularity at zero, only (3) in the specified
frame is asserted.

There is a useful qualification about evaluation.
Fourier projection of (4) determines an exact
combination of normalized microscopic readings.
It does not separate the gauge copies of an inverse
matrix. Even in a determinant of pure columns
the individual indices can have both signs. If
one wants the separated contribution with all
other copies at zero, [Signed charge (4)](signed-charge.md)
must still be used with its ordinary subtraction.
For the mass **pair itself** there is just one
copy, the fields are pure, and (7) of Pure chiral
mass proves that its coefficient is supported on
the single indicated stratum. That special case
will fix the first physical lift.

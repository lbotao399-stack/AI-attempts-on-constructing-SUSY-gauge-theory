# Sampled Majorana contacts at arbitrary kinetic rank

This is a finite algebra proof for the ordering and normalization in
[fermion_refinement.py](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/fermion_refinement.py)
and the [sampled source formula](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino).
It does not require an inverse of the site kinetic matrix.

Put $A=CD$ with $A^T=-A$, and place the kinetic indices first. For ordered
source columns $X_i$ the bordered matrix is
$\left(\begin{smallmatrix} A & X\\-X^T&H\end{smallmatrix}\right)$ with
$H=-X^T C^{-1}X/2$. An ordinary source has $X_i=Cu_i$; an
equation-of-motion source has $X_i=-Av_i$ because the inserted row is
$v_i^TA$. For each equation-of-motion source let $e_i$ be its external
basis vector and replace it by $e_i+v_i$. The simultaneous basis change
is block triangular with determinant one. Equivalently, the pairing
Pfaffian is alternating and multilinear in the vector list, and every
added kinetic-basis component repeats a vector already present.

In the transformed matrix the equation-of-motion columns vanish in the
kinetic block. In the external block the ordered entries are:

- Ordinary with ordinary: the original $H_{ij}$.
- Equation of motion $i$ with ordinary $j$: $H_{ij}+v_i^TX_j
  =v_i^TC(1-D/2)u_j$.
- Equation of motion $i$ with equation of motion $j$:
  $H_{ij}+v_i^TX_j-X_i^Tv_j+v_i^TAv_j
  =H_{ij}-v_i^TAv_j=-v_i^TA(1-D/2)v_j$.

The opposite orders follow by skew symmetry. For one equation-of-motion
source placed first among the external fields, moving it in front of the
even kinetic block has positive parity. Expanding in its ordered row
then gives the spectator sign $(-1)^{j-1}$, with $j$ starting at one.
This reproduces the original ordered identity at every rank. With two
or more equation-of-motion sources one must also include their mutual
contact, rather than iterate only the ordinary-spectator rule.

## Saturation

Let $r=\dim\ker A$. A kinetic basis adapted to the kernel makes these
$r$ rows couple only to ordinary spectator columns after the shears.
A nonzero matching needs at least $r$ ordinary spectators: none of
those null rows can pair with another kinetic row or an equation-of-motion
source. For $p$ equation-of-motion insertions, at least $p+r$ total fields
are needed, and the total must be even. In particular, with one such
insertion the first possible degree is $r+2$. With an even number of
such insertions, degree $p+r$ is possible because the equation-of-motion
sources can pair with each other. This is a lower bound and not a
nonvanishing guarantee for arbitrarily chosen sources.

The corank-four fixture from the source gives zero with one
equation-of-motion insertion and three ordinary fields, and $1/289$
with one and five in the stated order. With two such insertions and
four ordinary fields, the same kinetic matrix gives $16/4913$;
the equation-of-motion test vectors are site basis indices 4 and 5
(zero-based), followed by the ordinary columns at indices 0, 1, 2, 3.

## Lean boundary and replay

[WardPfaffianContact.lean](WardPfaffianContact.lean) checks the single
shear assuming additivity and repeat-vector vanishing, the contact-entry
algebra, the ordered recursion, and all three concrete corank-four
fixtures before and after the shear. [PfaffianAlternation.lean](PfaffianAlternation.lean) verifies the
recursive integer-valued evaluator's adjacent-swap and slot-additivity
properties and their generic shear consequence. The universal physical
specialization and saturation claim above remain analytic finite algebra. In particular,
this check does not control an interacting measure or a continuum limit.

Run the following from the repository root with Lean 4.19.0 and SymPy:

    (cd lean && lean -o WardPfaffianContact.olean WardPfaffianContact.lean && \
      LEAN_PATH=. lean PfaffianAlternation.lean)
    python -B lean/check_ward_pfaffian_fixtures.py

The Python check regenerates both versions of each integer matrix from
the pinned sampler and compares them with the Lean arrays. The two
one-insertion pairs are scaled by 34, and the two-insertion pair by 578,
to remove all denominators. The source normalization is $\operatorname{Pf}(2C)=16$.
The audited general Lean statements use only propext and, where reported,
Quot.sound. The three concrete evaluations use no axioms.

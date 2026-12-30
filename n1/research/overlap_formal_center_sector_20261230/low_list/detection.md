# Physical clover and polar lists see the first missing stratum

This is a finite support statement under the smooth index and compactness
inputs of P/degree (3), explicitly listed below. No rate of survival
as $a\to0$ is asserted.

Fix a closed period array, a sufficiently large fixed physical side and
an open ball strictly inside the lift. Let $h$ be its binary flux parity.
For any fixed $k\ge1$, set $s_*=h+2k$. At each sufficiently fine cutoff
there are **ordinary physical clover tags** with profiles supported in
that ball for which the $2s_*$-slot coefficient marked entirely at zero
has strictly positive integrated absolute variation on
$$
        |\nu|=\dim_{\mathbb C}\ker D=2s_* .
$$
There are also such polar tags. This set has zero mass under
$c_h\,d\mu_B/z_h$. The assertion holds with a **single fixed finite
dictionary** across cutoffs and all sectors for fixed $k$, allowing
selection of a word from that dictionary. It applies to the low part
of F (20) without any change of the spectral window. No gauge-dependent
choice of the profiles inside the integral is required.

1. Use the smooth seeds of P/degree lines 196–258 at this $k$.
   For a nonzero period array the signed integral lift of F/anchors
   gets $2k$ times the appropriate sign in a complementary entry to
   obtain Pfaffian $s_*$. The two opposite charged line bundles have
   $s_*$ zeros each, of the same chirality. The neutral AP line has
   none. At zero periods use the fixed smooth charge-$k$ clutches with
   $4k$ adjoint zeros of one chirality. We import that seed result,
   including A/smooth index, the continuum index and the exclusion
   of extra lattice slots, for the original four AP half-overlap.
   Compactness holds at these fixed smooth seeds by F/anchors lines
   182–213 and A/smooth singular values. A sequence of normalized
   lattice kernel vectors has a subsequence converging strongly in
   local frames to a normalized continuum harmonic spinor.
   Restriction of the lattice kernel to all spin-color slots in a
   smaller concentric open ball is thus injective eventually.
   Otherwise the limit would vanish on that open ball, impossible
   by weak unique continuation for the smooth twisted Dirac operator
   (a smooth elliptic square with scalar principal part, as in
   A/chiral separation review line 17). Rescaling the fixed side to
   a unit torus preserves the open-ball property.

2. At each such finite cutoff the index, exact nullity, positive
   collar and injectivity persist on an open neighborhood. The next
   singular value stays positive, the Wilson gap protects the index
   and the kernel projection is continuous there. One should **not**
   infer a clover minor directly at the diagonal seed. Its columns
   can have rank one. Instead perturb within this neighborhood.
   For a fixed interior site the determinant on clover columns
   $12,13,14$ is a real analytic function of the links on the connected
   product of $SU(2)$ groups. It is nontrivial. At the identity each
   of those three clovers has a private bond, from $x+\hat1$ in
   direction $2,3,4$ respectively. Its linearization is a nonzero
   multiple of the color identity on that clover and zero on the
   other two. Vary them in three independent color directions.
   The determinant has a nonzero cubic coefficient. This check at
   identity uses only an internal stencil, not admissibility of
   identity for the selected flux. The cuts can be moved outside
   the lift. Hence simultaneous full rank at **every** selected site
   is dense open by analyticity and finiteness. Intersect with the
   preceding neighborhood. At such a field the same three polar
   columns span, because left multiplication by $(YY^T)^{-1/2}$
   is invertible. Impose this full-rank condition also at every
   site where a profile in the chosen support might be nonzero.

3. At this witness field each coordinate covector on the smaller ball
   is in the span of allowed clover rows, and also in the span of
   allowed polar rows. To see this, use a smooth spin profile in a
   ball of radius less than $a/3$ around a sampled site, multiplied
   by a sufficiently small positive scalar to fit the unit $C^1$
   norm. Take all four spin components and use the three spanning
   color columns. The factors $a^2\sqrt a$ are nonzero at this
   cutoff. By injectivity some $2s_*$ such rows have independent
   restrictions to the kernel. In F (16) their only contributing
   set of $s_*$ pairs consists of the entire kernel, and its
   complementary product is strictly positive. Thus the absolute
   marked coefficient is positive there and remains so on an open
   neighborhood by continuity. Such a neighborhood has positive
   original gauge weight. All cuts, gauges and fundamental spectators
   must be transported as in F. The coefficient itself is an
   invariant reading when there is no spectator.

4. To keep a single dictionary, take the Banach space of complex
   $C^1$ spin profiles supported in a fixed closed ball between the
   two preceding balls, with the usual $C^1$ norm on a compact box.
   Allocate $2(1+2k)$ independent tags to each of the three planes,
   for each of the two types. For every cutoff and sector above
   pick one witness field, a choice of tag indices for each type
   from step 3 and a kernel basis there. For this fixed choice the
   determinant of the row restrictions is a continuous polynomial
   in the tuple of profiles. It is nonzero for some tuple by step 3.
   Its nonvanishing set is open dense, since restriction to the line
   from any tuple to that witness tuple is a nonzero one-variable
   polynomial. Intersect all these sets by Baire's theorem. There
   are countably many cutoffs and finitely many classes and types.
   Rescale every chosen profile by a nonzero scalar to the unit
   bound, preserving every witness. Positive tag radii may be as
   small as necessary. The same argument allows any countable list
   of fixed sides with the same interior ball and side-specific
   onsets.

For $k=1$, no smaller ordinary degree can detect strata with
$s>h$ because $s\equiv h\bmod2$ and every kernel coordinate must
be supplied. Thus the first missing degree $2h+4$ of the unrestricted
hierarchy is also the first possible one in the physical dictionary
in this existence sense. The result concerns the integral of the
absolute value. It supplies neither a lower bound uniform in $N$ nor
a nonzero integrated signed coefficient for an arbitrary fixed word.

## Strengthening to a nonzero signed word

One can choose the preceding dictionaries so that there is no sign
cancellation, even in the full unmarked ordinary coefficient. This
statement is for the specified paired words with no spectators.
The proof uses A/chiral clover (1), A/occupied words lines 41–52,
123–148 and A/division square lines 19–61.

Take only the chirality $\chi=\pm1$ of the witness kernel and select
$r=s_*$ rows $f_i$ together with their partners
$f_i^\natural=\bar f_i J_{\rm spin}$, in that order pair by pair.
The partner is a physical row of the same type and plane because
the column is real and $J_{\rm spin}$ preserves the Weyl plane.
Restriction to the kernel respects this pairing. Step 3 spans
the kernel dual already using that chirality. Starting with the
zero span, select a row outside the current partner-stable span
and add it with its partner. They are independent modulo that
span since the antilinear operation squares to minus identity,
including on the quotient. This gives $s_*$ pairs with invertible
restriction. In step 4 use $1+2k$ freely specified profiles per
type, plane and chirality, then attach their partners. Each determinant
is now a polynomial in the underlying **real** coordinates, still
nonzero somewhere. The same Baire argument applies, scaling both
members of a pair by the same positive number.

For clarity, at any field let $2s=\dim\ker D$ and
$p_*=\prod_{\sigma_j>0}\sigma_j$. If a kernel line of the opposite
chirality occurs the word is zero. Otherwise in a paired basis
$(u,-J_{\rm spin}\bar u)$ on each chiral spectral subspace, $C^{-1}$
has block $\chi J$ in the corresponding source congruence. For
same-chirality ordinary sources, at each positive height $c$ the
centered inverse $D^+-1$ has zero same-chirality compression.
The source quadratic at this height is exactly
$(a/2)\eta^T V_o P_c C^{-1}V_o^T\eta$, with the same formula in
the kernel taken to the compulsory $s$-th divided power. This
last assertion also follows by a positive lift only on the kernel,
whose Pfaffian supplies the canceling factor $\varepsilon^s p_*$.
It is a polynomial identity before any division by the vacuum.

Writing $T$ for the paired row stack on that basis of chirality $\chi$
(including $a^2$ in $f_i$ and keeping $\sqrt a$ outside), the coefficient
at any list of $r$ marks equals
$$
      \chi^r a^r p_*\sum_{I}\det_{\mathbb C} T_{:,I}.
$$
Here $I$ selects $r$ complete paired columns with precisely the
given heights and contains every kernel pair. This follows by the
exterior expansion of the preceding quadratics. All determinants
are real nonnegative by quaternionic singular value decomposition,
since paired unitary changes preserve the standard skew form and
have determinant one. Thus every list has this same source sign
when nonzero, with field-order sign $(-1)^r\chi^r$.
At the witness the all-zero list is strictly nonzero. Consequently
its signed gauge integral, the signed low sum and the signed full
ordinary sum are all nonzero with the same sign for this word.
The open set is required only in the original positive gauge support.
It may lie in $G^c$. Nothing here proves a uniform lower bound or
survival of a signed word in the physical limit.

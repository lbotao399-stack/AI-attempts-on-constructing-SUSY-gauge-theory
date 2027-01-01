# Reading each length with one separated mass and two shell matrices

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use [Mass strings](mass-strings.md),
with the hypotheses there, and the physical separated field
measurements of [Lift ranks §1](lift-ranks.md). This note
gives a direct test of (5) in Mass strings with no computation
of a kernel or quotient. It applies to limiting separated
correlations. A numerical simulation also needs certified
errors. The tests here supply no such lattice data.

## 1. The four measurements

Work at fixed opposite spin and left weight $n$. On the
**unreduced** physical fields let $V_b(n)$ denote the cut
\[
      w\le 3b/2-n,\qquad c_{\rm ph}=2n-b\pmod4.
\]
Use just integer grade indices $b$ for which $2n-b$
is an integer, and the indicated parity. Include the unit.
At each index $q$ maps this space to $V_b(n-1/2)$.
By the filtered elimination, its homology is $(M_n)_b$
of Mass strings §5: the ordinary exact pairs occur on
both sides of their contraction within the very same
cut, including the charge restriction. For empty cuts
use zero-dimensional spaces.

For $b\le c$ of the same parity use
\[
 \begin{array}{ll}
   P=q: V_b(n)\longrightarrow V_b(n-1/2),&
   Q=q: V_c(n+1/2)\longrightarrow V_c(n).
 \end{array}
\]
Measure $P,Q$ on interior bases with separate current
shells in their common physical units. Let $B_1,B_2$
be any fixed injective row maps on the two output
spaces. They can be rectangular. Choose full separated
measurements, including the mean row for the unit.
No identification between input and output coordinates
is required.

For $c-b\equiv0\bmod 4$, let $F_r$ denote the ordinary
separated readings of the columns of $V_b(n)$ against
the rows of $B_2$. For $c-b\equiv2\bmod4$, use those
same columns with one mass $S$ on the sphere of radius
$r$ about the column center, averaged over direction.
This is the full mass, with both insertions kept at
positive distance from every exterior row. Use $r$
in fixed physical units, $0<r<1$. Choose
\[
      p> 4+\max(0,3b/2-n),\quad \lambda=r^{-p},\quad
      G_r(b,c)=
        \begin{pmatrix}
              \lambda B_1 P&0\\
                  F_r&\lambda B_2 Q
        \end{pmatrix}.                                            \tag{1}
\]
The same scaling can be used even on the ordinary
readings. Empty charge blocks are allowed. Define $g(b,c)$
as the eventual number of singular values of (1) above
$r^{1/2}$. Take the cutoff and volume limits first at
every fixed radius. All columns and exterior lists here
are fixed local fields, not bare unsubtracted point
products. They can also be recovered by the fixed-field
version of [Point recovery](point-recovery.md) on each
of these separated measurements.

For length $a\ge1$ and $c=b+2a-2$ the multiplicity is
\[
 \boxed{\displaystyle
 g(b,c)-g(b-2,c)-g(b,c+2)+g(b-2,c+2) .}                             \tag{2}
\]
All four readings are needed even when one of the first
input spaces is zero, since its second charge block may
be nonempty. Each term uses at most one new mass
insertion. No normalization by $\xi$ is needed in (1).

## 2. Removing a large exact coefficient without knowing it

Write $F$ for the inclusion or for the filtered sphere
chain representative $L$ followed by inclusion. By
[Filtered multiplication (3)–(4)](filtered.md), in the
mass case
\[
    F_r=B_2(F+Q U_r+V_r P)+O(r^{1-\epsilon}),\qquad
                  \|U_r\|+\|V_r\|=O(\lambda).                      \tag{3}
\]
Here $U_r$ is the odd Hom primitive on the input and
$V_r$ the same primitive on its variation. Its dimension
shift is $5/2$. In particular $U_r$ maps to the **input**
of $Q$ and $V_r$ maps the output of $P$ to $V_c(n)$.
The weight shift $+1/2$ and physical charge shift $-1$
are also the required ones. To check the size estimate,
the largest nominal dimension for these two primitive
outputs is $3b/2-n+3$ and actual dimensions are
nonnegative. The component bound of that proof gives
(3) at the stated $p$. On the ordinary readings (3)
holds with zero primitive and zero error.

Let $B_1^\ell$ be a fixed left inverse, used only
in the proof. Up to the displayed error (1) factors as
\[
 \begin{pmatrix}1&0\\ B_2 V_r B_1^\ell/\lambda&1\end{pmatrix}
 \begin{pmatrix}\lambda B_1 P&0\\ B_2 F&\lambda B_2 Q\end{pmatrix}
 \begin{pmatrix}1&0\\ U_r/\lambda&1\end{pmatrix}.                  \tag{4}
\]
The two outside factors and their inverses are bounded.
The central matrix is obtained from the fixed matrix
at $\lambda=1$ by multiplying its first row block
and its second column block by $\lambda$. The
top-right block is zero, so the same formula works
for arbitrarily large $\lambda$. These two multipliers
have inverse norm at most one. Thus every positive
singular value of the product is bounded below
independently of $r$ by the corresponding fixed one
times a positive constant. The additional singular
values of (1) are $O(r^{1-\epsilon})$. Taking
$\epsilon<1/2$ proves stability at the stated threshold.
All input or exterior changes with uniformly bounded
norms and inverses on the used spaces have the same
conclusion.

The rank of the fixed matrix is
\[
                  \operatorname{rank}P+
                  \operatorname{rank}Q+h(b,c) .                    \tag{5}
\]
Project onto the first row block, then restrict to
its kernel. The second image is now
$B_2(F\ker P+\operatorname{im}Q)$. Modulo incoming
boundaries the induced rank equals $h(b,c)$ since
the appropriate power of $x$ differs from $F$ by
a nonzero power of $\xi$ or the factor one.
This proves (5) and hence (2), since the two single-cut
rank terms cancel separately. The cancellation works
even though the charge congruence changes between the
four matrices. For infinite strings subtract the known
rank of $P$ in $g(b,c)-g(b-2,c)$ at each of its two
input indices, with the corresponding signs, after
$c$ passes the stopping bound in Mass strings §5.

**Conditioning.** Omitting both $\lambda$ factors
already fails for scalar $P=Q=1$ and $F_r=r^{-2}$.
Then the unweighted matrix has determinant one but its
smaller singular value is at most $r^2$. Conversely
rescaling the *whole* matrix as $r^{-p}$ magnifies
the uncontrolled remainder in (3). In (1) let errors
on the measured charge blocks before weighting be
bounded by $e_1,e_2$ and on the middle reading by $e_F$,
in operator norm. The weighted error is at most
$\lambda\max(e_1,e_2)+e_F$. For the eventual statement
it suffices that this be $o(r^{1/2})$. No rate in
either lattice limit is inferred by choosing $r$.

[Exact interval implementation](mass_cuts.py) uses
rational data and the inertia test of Lift ranks. It
encloses the finite-radius counts, with an optional
bound on measurement errors. It does not turn a single
finite-radius count into an asymptotic statement without
control of the gap. [Tests](test_np_mass_cuts.py)
include all four cuts, redundant detectors, complex
data, large exact terms and an intentionally unstable
unweighted calculation.

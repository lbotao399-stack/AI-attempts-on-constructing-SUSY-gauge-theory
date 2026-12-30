# Counting a soft spectral projection inside a ball

Use the actual massless half-overlap $D$ with all four spin signs
and the adjoint transports of [the setup](README.md). Complex
multiplicities in this note include all 12 spin-color slots.
Let $B_R(z)$ be a periodic graph ball. Write $W(x)$ for thirty
times the maximal adjoint plaquette chord with a vertex at
distance at most four from $x$ as in A/plaquette_low_mode_count.
Thus $0\le W\le1/2$ and, writing $E_p$ for
$1-\operatorname{Tr}((-1)^{B_p}U_p)/2$,
$$
  \mathcal E_R(z)=\sum_{B_{8R}(z)} W(x)^2
       \le C\sum_{p:\,p\cap B_{8R+4}(z)\ne\varnothing} E_p.
$$
Use $4\sin^2\theta\le8(1-\cos\theta)$ on the corrected face
and bounded incidence. There is no choice of a global frame.

For $1\le R\le N$ integral and $0\le u\le1$ we obtain
$$
 \boxed{\quad
 \operatorname{Tr}\big(\mathbf1_{B_R(z)}\Pi_u\big)
 \le C\big(1+(Ru)^4+\mathcal E_R(z)\big),\qquad
 \Pi_u=\mathbf1_{[0,u^2]}(D^\dagger D).\quad}                      \tag{L1}
$$
Only curvature inside the indicated larger ball is charged.
There is no assumption that those links agree with any particular
reference. All global kernels are retained. For $R=N$ the scale
is the one of the original counting estimate. We need the
**local trace** even if its global rank is arbitrarily large.
A bound on the number of eigenvectors supported entirely in the
ball would not suffice.

## Kinetic form and singular values

Use $L=\sum_i(1-(T_i+T_i^*)/2)$ and $A=L+N^{-2}$.
The local kinetic inequality and diagonal heat estimate of
A/plaquette_low_mode_count (2)–(3) and its counting proof give
$$
   L\le14D^\dagger D+W,\qquad
   \operatorname{tr} e^{-vA}(x,x)\le192v^{-2}.
$$
The proof applies directly to the four signed shifts. Their
flat spin signs cancel on every face, their operator norms
are one and the heat bound takes absolute values on returning
paths. Central corrections to the faces leave the adjoint
chord unchanged. For the form estimate the mass-one Wilson
operator $H_0$ with polar factor $2D-1$ has both absolute
values $S=|H_0|$ and $S'=|H_0^*|$ at least $1-W$ by the
commutator proof there. Then
$L=2DSD^*+1-(S+S')/2$, $\|S\|\le7$ and $D$ is normal.

For any nonnegative scalar site multiplier $b$ the number
of singular values of $b^{1/2}A^{-1/2}$ at least $\lambda>0$
is bounded by $3072\lambda^{-4}\sum b^2$.
Indeed apply the heat split in the same proof to $c=b/\lambda^2$.
The map $f\mapsto e^{-vA/2} c^{1/2}f$ into $L^2(dv)$ has
squared singular values those of $c^{1/2}A^{-1}c^{1/2}$.
On inputs restricted pointwise to $v c(x)\le1/4$ its norm
is at most $1/2$ by heat contraction and integration, also
at $c(x)=0$. The rest has squared Hilbert–Schmidt norm at
most $768\sum c^2$ by the heat bound. Each orthonormal
input in the unit-or-larger singular space costs at least
$1/4$ there. In particular in descending order
$$
 s_j(\mathbf1_{B_{8R}} A^{-1/2})\le C R j^{-1/4},
 \quad
 \#\{j:s_j((W\mathbf1_{B_{8R}})^{1/2} A^{-1/2})\ge1/2\}
 \le C\mathcal E_R.                                                 \tag{L2}
$$

## Three nested restrictions

Put $r_i=(2i+1)R$ for $0\le i\le3$ and
$a_{i,j}=s_j(\mathbf1_{B_{r_i}}\Pi_u)$, padded by zeros.
With $M$ the count on the right of (L2) before bounding it, for
$j>M$ and $0\le i\le2$ we claim
$$
 a_{i,4j}\le C(1+Ru) j^{-1/4} a_{i+1,j} + C e^{-c R}.               \tag{L3}
$$
Let $\chi$ be one through $r_i$, fall linearly to zero at
$r_i+R$, and vanish beyond. Use $P'=\mathbf1_{B_{r_{i+1}}}$.
The gap and the polynomial sign expansion of A/marked_locality
16–90 give $\|D(x,y)\|\le C e^{-c\,\mathrm{dist}(x,y)}$
by the finite range of each power. Row and column summation
against the Lipschitz difference of the two cutoff values gives
$$
 \|[D,\chi]\|\le C/R,\qquad
 \|[D,\chi](1-P')\|\le C e^{-c'R}.
$$
In the latter case nonzero entries involve a separation of at
least $R$. These estimates include wrapped paths and are
independent of multiplicities in $\Pi_u$.

Work on unit inputs $f$, writing $v=\chi\Pi_u f$. Impose four
linear restrictions.

1. Exclude the $M$ bad right directions of the second operator in
   (L2) from $A^{1/2}v$. Since $v$ is supported in $B_{8R}$,
   $\langle v,Wv\rangle\le\|A^{1/2}v\|^2/4$.
2. Exclude the first $j-1$ right directions of the first operator
   in (L2) from $A^{1/2}v$. Thus
   $\|v\|\le C R j^{-1/4}\|A^{1/2}v\|$.
3. Exclude the first $j-1$ right directions of $P'\Pi_u$ from $f$.
4. Exclude these same directions from $D\Pi_u f$.

Each restriction is by a linear preimage, so the total
codimension is at most $M+3(j-1)<4j$. Vacuous bounds when
$4j$ exceeds the dimension need no restriction. By normality
$\Pi_u D\Pi_u=D\Pi_u$ and $\|D\Pi_u\|\le u$. Consequently
$\|P'\Pi_u f\|\le a_{i+1,j}$ and
$\|P'D\Pi_u f\|\le u a_{i+1,j}$. The kinetic bound, item 1
and the commutator give
$$
 \|A^{1/2}v\|\le C(\|Dv\|+N^{-1}\|v\|)
   \le C(u+1/R)a_{i+1,j}+C e^{-c' R}.
$$
Apply item 2 and absorb $R$ in the exponential. Since
$\|\mathbf1_{B_{r_i}}\Pi_u f\|\le\|v\|$, min–max proves (L3).

Iterate (L3) at $16j,4j,j$. The coefficient in each error
term is at most $C(1+R)$, so after changing constants
$$
 a_{0,64j}\le C(1+Ru)^3 j^{-3/4}+C e^{-c R}
 \quad(j>M).
$$
Only $O(R^4)$ singular values can be nonzero. Sum their squares,
charging the first $64J$ at unit cost, with
$J=1+M+\lceil(1+Ru)^4\rceil$. Group the rest into consecutive
blocks of 64 and use monotonicity. The cost is
$$
 C J+C(1+Ru)^6 J^{-1/2}+ C R^4 e^{-2cR}\le C' J.
$$
This is precisely the trace in (L1). No rank assumption was
made on modes outside the ball. With two restrictions in place
of three iterations the corresponding squared bound would
give the harmonic series in the last sum.

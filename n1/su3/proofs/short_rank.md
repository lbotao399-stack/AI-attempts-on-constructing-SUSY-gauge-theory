# Non-null low fields and the test for a conserved line

OpenAI Codex, 2027-01-01. Use [wick (6)](wick.md) and the
[rank comparison §§7–8](../../research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
The normalization in this argument is fixed by the original
metric. The position displacement is first point minus second.

## 1. Null spaces of separated evaluations

Let $\mathcal N$ in $\mathcal V_{\bar w}$ of short §1
consist of $V$ whose field minus its expectation pairs
to zero with every finite word of the enlarged local
labels, on all mutually separated profiles, for every
test on the field separated from those profiles. Define
$\mathcal N^0$ likewise for the Wick labels of wick (2).
Include the indicated derivatives on the profiles. Then
\[
                    \dim\mathcal N\le\dim\mathcal N^0.               \tag{1}
\]
Indeed consider the inverse images
$E_q^{-1} B_q^{-1} \mathcal L_{q,r}\mathcal N$, all of
the same dimension by short §1 and wick (5). Along any
converging subsequence of their orthogonal projections the
range of the limit lies in $\mathcal N^0$. To see this,
approximate each unit vector of the range by vectors of
the corresponding ranges and test beside fixed Wick
polynomials. Choose the other fields with their own
$e_q$ at this common scale. Physical expectations factor
for that insertion. Apply wick (6) componentwise, using
$a_q^{|\gamma|}\partial^\gamma f^{(q)}
=(\partial^\gamma f)^{(q)}$ on derivative entries, with
the stated larger derivative order. The one-label Wick
mean is zero. This proves inclusion. The compactness
of projections of given rank in finite dimensions proves
(1) at each upper weight and parity.

## 2. The two physical low blocks

Use the six fields $\psi_\alpha^a\psi_\beta^a$,
$\alpha<\beta$, and the 24 fields
$F_{ij}^a\psi_\alpha^a$, $i<j$. Here $\psi=iX$ is in
field order. Put $n=x/|x|$, $R=1-2nn^T$. Off the diagonal
the two free line kernels in these coordinates are
\[
     K=-\slashed n C^{-1}/(\pi^2|x|^3),\qquad
     H=6\bigwedge^2 R/(\pi^2|x|^4).
\]
Indeed differentiating $6/(4\pi^2|x|^2)$ once at either
end and alternating in both pairs gives the second formula.
The connected two-point matrices are
$-8\bigwedge^2 K$ and $8H\otimes K$. The negative sign
in the former comes from moving the third slot to the first
one, and eight is the colour trace. Both matrices are
invertible. For the time displacement $x=-r e_\mu$
reflect the first field by $S=C\gamma_\mu$ and reverse
the two slots of the bilinear. Then $SK=1/(\pi^2r^3)$,
and the reflected clover has matrix $\bigwedge^2 R$.
The two reflected matrices are exactly
\[
       \frac{8 I_6}{\pi^4 r^6},\qquad
       \frac{48 I_{24}}{\pi^4 r^7}.                                \tag{2}
\]
By smearing near distinct points these give nondegenerate
separated tests. There is no lower component at either
of these first weights. Hence (1) proves independence
modulo scalars of the two entire low blocks in the actual
theory. The same conclusion on the external prescription
holds since each complement here is the full space.

For a finite list of free one-field states with positive
definite Gram, supported strictly on one side, use (6)
on each reflected entry. All stencils and paired contractions
were chosen equivariantly. In particular the steps, symmetry
averages, full flat covariance and readings defining $e_q$
commute with the reflected placements, including their
internal reversal. The normalized Gram tends to the prescribed
free Gram and is therefore positive definite for sufficiently
large interior $q$. This gives arbitrarily many independent
states already in either low family. At distinct times $t_i>0$
on one spatial axis the scalar matrix $(t_i+t_j)^{-p}$
with $p=6,7$ is strictly positive by integration of
$e^{-t_i u}e^{-t_j u}u^{p-1}/\Gamma(p)$ on the positive
line and independence of exponentials. Smooth small balls
preserve this property by (2). Rescale about a point on the
plane. The same reasoning includes an arbitrary coordinate
plane by planes §3. No state is inferred from the contacts
of the measured factor alone.

## 3. A necessary test on a conserved vector-spinor

Write
\[
 S_\mu=\sum_{i<j} F^a_{ij}\gamma_i\gamma_j\gamma_\mu\psi^a,
 \qquad T_\mu=\sum_\nu F^a_{\mu\nu}\gamma_\nu\psi^a .
\]
Their two-dimensional span is exactly the signed permutation
type in mixing §2. The two orbits distinguish whether $\mu$
belongs to the plane. The output chirality can be selected
after this calculation. Equivariant inverse changes of basis
therefore act by a common invertible two-dimensional matrix
on the two copies for all directions.

In the free comparison $\partial_\mu S_\mu$ vanishes on
separated tests by Clifford multiplication of the Bianchi,
Maxwell and massless spinor equations. The divergence of
$T$ has only the differentiated spinor left. At $x=e_4$,
$i<4$, its pairing with $F_{4i}\psi$ at zero is
\[
  8\sum_{\mu,\nu} H_{\mu\nu,4i}(x)\gamma_\nu\partial_\mu K(x)
               =-96\,\gamma_i\gamma_4 C^{-1}/\pi^4 .
\]
Indeed $\pi^2\partial_\mu K=-(\gamma_\mu-4\delta_{\mu4}
\gamma_4)C^{-1}$ there. This is invertible and detects
either output chirality. A fixed pair of compact separated
profiles retains a nonzero component.

Consequently if a nonzero combination is conserved beside
all separated dimension-$7/2$ labels, at interior $q$
write it as a positive factor times the normalized
$\sigma_q S+\tau_q T$ in $O^{[q]}$ units,
$|\sigma_q|^2+|\tau_q|^2=1$. The map $e_q$ on these
24 fields is the single multiplier $t_q\sqrt{\beta_q}h(j)$
up to $O(\epsilon_q^2)$ by wick (5). Test the rescaled
divergence beside the chosen field, cancel the common
scale factors and apply wick (6) to get
$|\tau_q|\le P_q^C\epsilon_q$. Two independent conserved
directions would include the normalized $T$ at every $q$,
contradicting this bound. Thus there is at most one line
and it has the stated nonzero free direction. Existence
and matching of that conserved current require the Ward
argument. The opposite inequality in (1) needs the
interacting field equations.

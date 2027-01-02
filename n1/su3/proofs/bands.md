# Rank and the curved octet inverse

OpenAI Codex, 2027-01-01. We apply the free [band](../../research/overlap_adjoint_20261205/overlap_occupied_bands_dec24.md),
[end](../../research/overlap_adjoint_20261205/overlap_occupied_ends_dec24.md)
and [curvature](../../research/overlap_adjoint_20261205/overlap_occupied_curvature_dec24.md)
estimates with the two different columns of [occupied](occupied.md).
Here are the uniform estimates and checks on the actual pair.

## 1. Two choices at arbitrary incoming width

Let $M,L$ be ternary powers with $L\ge3$. Write $k=-1+\sum(1-\cos q_i)$,
$\omega^2=k^2+\sum\sin^2q_i$, $h_M(q)=\prod_i\sin(Mq_i/2)/(M\sin(q_i/2))$.
Use $(j,\theta_M)=(1,2/(M+1))$ for the physical column in unit
contact coordinates and $(4,1/M)$ for the auxiliary. Use
\[
 v_M(p)=\theta_M\sum_r h_M(q_r)^{2j}\frac{\sin q_r}{\omega(q_r)+k(q_r)},
 \quad q_r=(p+2\pi r)/M,\quad
 P_M(p)=\frac12+\frac{\Gamma}{2}
 \frac{1-v_M^2+2i\gamma\cdot v_M}{1+v_M^2}.
\]
Here $r$ runs over centered aliases and the spin expression acts on
all eight colors. Off zero it projects onto the graph
$X_M=-i(\gamma\cdot v_M)_{-+}$ over plus. At $M=1$ it equals the
positive free Wilson projection.

For clarity, the uniform complex strip follows from
$\omega^2=1+\sum_{\mu<\nu}\hat q_\mu^2\hat q_\nu^2/2$,
$\hat q_\mu=2\sin(q_\mu/2)$. On the real cube $\omega+k\ge\hat q^2/2$.
On a fixed thin strip in $p$ this denominator remains bounded
below in modulus by $c|\Re q_r|^2$ for $r\ne0$ by the double
zero estimate. The geometric sum in each direction costs
$C/(1+|r_i|)$, so the nonprincipal part $u$ is bounded there by
$C\sum_r\prod(1+|r_i|)^{-2}$. For the principal alias let
$d=M\sin(p/M)$, $D=M^2(\omega+k)$ and
$A=M\theta_M h_M(p/M)^{2j}$. Then
\[
 (1,v_M)/(1+v_M^2)=(D,Du+Ad)/
   \{D(1+u^2)+2A d\cdot u+A^2(\omega-k)\}.
\]
The denominator at zero is $2(M\theta_M)^2\ge2$, away from zero
it is at least $c|p|^2$ on the real cube. All entries and first
derivatives of numerator and denominator are bounded on a smaller
strip by $1\le M\theta_M\le2$ and the geometric sums. Hence the
projection has uniform exponential Fourier moments with
$P_M(0)=P_-$, $\partial_i P_M(0)=i\Gamma\gamma_i/(2M\theta_M)$.

For $M>1$ covariantize $2P_M-1$ on the cover by averaging all
coordinate orders of the directed displacement, using $R=\mathrm{Ad}$
on the octet, with the actual four winding signs. Take its positive
spectral projection. For $M=1$ always use the interacting Wilson
matrix. Adjoints reverse paths. The Clifford reality and the real
octet give quaternionic projections. Products of covariantized
symbols differ from the lift of their product in absolute block
row and column sums by $C\eta$ for plaquette chord $\le\eta$.
Indeed a swap costs $\le2\eta$ and at most the squared total path
length in swaps suffices. The Fourier moments pay for this even at
a smaller exponential rate. Thus the transported involution squares
to $1+O(\eta)$ with a uniform gap.

On a sufficiently small common cap the rank on any one lattice is
\[
 \mathrm{rank}_{\mathbb C}P_M(U)=\mathrm{rank}_{\mathbb C}P_1(U)
                           \equiv16V\pmod6.                         \tag{1}
\]
To prove the equality, cut off each free graph vector outside the
same small ball, leaving a smaller ball unchanged, interpolating
the multiplier from one. All fixed derivatives of the involutions
stay bounded as this affects only the annulus and its exterior.
The two resulting five-component unit Clifford vectors admit a
normalized straight interpolation. Inside they are near $-\Gamma$,
outside they equal $\Gamma$ and on the annulus
$v_M=2M\theta_M p/|p|^2+O(1)$ gives nonnegative dot product of
the two graph vectors even after the common cutoff. Antipodal
stereographic images would require opposite vectors of reciprocal
length. Their bounded lengths on the closed annulus give a uniform
separation. Throughout, enough real derivatives give uniform
absolute Fourier moments of order two by integration by parts.
The product estimate therefore preserves a gap after lifting.
Finally lift $H_{\rm free}((1-t)+t/\omega)$ and its free inverse
the same way. Their product stays within $C\eta$ of identity, and
the first endpoint is the actual Wilson matrix. Constancy of rank
and the untwisted [index](flux.md) prove (1). In particular the
congruence extends to hybrids on the full bare collar when $M=1$.

## 2. The free rectangular inverse

The alias weights of the transpose of $S$ are
$t_l=(\theta_{LM}/\theta_M)^{1/2}e^{-i q_l\cdot r_0}h_L(q_l)^j$
at $q_l=(p+2\pi l)/L$. Use the physical box center $r_{0,i}=(L-1)/2$,
or zero for the fourfold centered convolution. For the latter
the real-space weights are $L^2\sqrt{\theta_{LM}/\theta_M}$
times the four convolutions of the probability box on the fine
lattice. Transport to the root in averaged coordinate orders.
For the former use the full ternary paths. The factorization
$h_{LM}=h_L(Mq)h_M(q)$ gives $X'=X_{LM}(p)=S X S^*$ where
$X=\bigoplus_l X_M(q_l)$. The position normalization $L^{-2}$
of the alias transform is essential. With zero displacement, solve
the compressed system of occupied §3 at target $(f,g)$ by
\[
 w_-=(1+X'X'^*)^{-1}(g-SXf),\quad w_+=-X'^*w_-,
 \qquad u_+=f-S^*w_+,\quad u_-=X u_+ .
\]
Here $X'X'^*=|v_{LM}|^2$. The stacked $w$ multiplier costs
$\le C|p|$. The geometric sums give
$|t_l|\le C L^{-1/2}\prod_i(1+|l_i|)^{-j}$,
$|t_0|\ge c L^{-1/2}$, $\|X_l\|\le CL/|l|$ for $l\ne0$,
$\|X_0\|\le CL/|p|$. Thus $\|w\|\le C(\|g\|+\sqrt L\|f\|)$,
$\|u_+\|\le C\|(f,g)\|$ and the nonprincipal minus slots cost
$CL\|(f,g)\|$. Recover the principal one from
$\bar t_0 u_{-,0}=g-w_--\sum_{l\ne0}\bar t_l u_{-,l}$.
Cauchy–Schwarz gives the same $CL$ bound. This extends to zero
by continuity of both Gram matrices on fixed spaces.

The hole end in occupied §3 maps an occupied $z$ to
$t_l(z_+,X_lz_+)$, giving $Y=0$. The particle end on an empty
$z$ is $t_l(-X_l^*z_-,z_-)$ by the adjoint equation. Include the
domain projections. At complex momentum continue the adjoints by
reflection. Remove the principal pole with
\[
 |t_0|^2 X_0 P_+P_{LM}=P_-P_{LM}
      -\sum_{l\ne0}|t_l|^2 X_l P_+P_{LM}
\]
and the complementary formula, with the phases canceled before
continuation. The alias bound for either end is then
$C\sqrt L(1+|l|)^{-1}\prod_i(1+|l_i|)^{-j}$ in a fixed strip.
Even for $j=1$ a dyadic shell sum after removing $\sqrt L$ is
$\le C2^{-m}(1+m)^4$. Inverse transformation and contour shift
give a coarse exponential row sum $CL^{-3/2}$ at fixed fine
endpoint. The corresponding square norm in the offsets is
$C\sqrt L$ by Parseval, and $C/\sqrt L$ after a single fine
difference, whose multiplier costs $C(1+|l|)/L$. Complex offset
phases are uniformly bounded. For $j=4$ pointwise differences of
orders one and two gain $L^{-1},L^{-2}$ by absolute summation.
Periodize with signs. Flat commuting holonomies just twist the
periodization in their simultaneous complex eigenbasis.

## 3. Curved estimates

Use the [common frame](repair.md) and a single assignment of all
seams. Let $\delta$ bound plaquette chords, straight-root
discrepancies, the graph norm and $|e^{z/2}-1|$.
For the physical column the result here only applies when the
**actual** links satisfy those hypotheses. Define the matrix norm
by taking the larger absolute block row and column sum, terms
separately bounded in supremum times $e^{a d}$, with $d$ the
connected length of endpoints and all reads in fine units.
Concatenation is submultiplicative. At a smaller rate hits of any
fixed site are bounded by summing the possible starting positions
in a ball of radius $d$. Use $a=c_0 L^{-3}$ or smaller. Assume
$\delta\le c_1 L^{-200}$ with sufficiently small absolute constants.
The graph can be any quaternionic displacement of this size.
We first take real data.

Here is the scale count for the lift $\mathcal V$ of free cell
symbols along sorted fine paths. A symbol bounded by $D_0$ on a
strip $c/L^2$ in coarse momentum has matrix sums with $i$ extra
length powers bounded by $C_i D_0 L^{12+3i}$, $0\le i\le2$.
There are at most $32(L^4+1)$ internal indices, displacement
sum $O(L^8)$ after contour shift, length $CL(1+|z'|)$ for cell
displacement $z'$. In a fixed $k$-fold product the lift discrepancy
costs $C_k\delta L^{12k+6}$ times the symbol bounds. Replace coarse
hops by straight paths at cost $2\delta$ each, then sort on the
cover as in §1. Only the actual compared paths enter the reads.
The column paths have lengths $\le8(L-1)$ by their digit or
convolution ranges. Path replacement and wave errors on a single
factor cost at most $C\delta L^{18}$. This applies to the projections
too. On each original lattice the inverse square-root expansion
of the lifted involution square costs $O(\delta)$ beyond the
leading term. For the Wilson case lift its free resolvents around
the positive spectral interval. Their fixed-strip Fourier moments
and the product estimate give an $O(\delta)$ residual, corrected
by a geometric sum on that lattice. Embedding either estimate
and changing to common cell paths gives the stated single factor
bound. The free symbols of the unperturbed factors have fixed
strip bounds by §1 and the squared alias weights, with the same
bounded offset phases for the inverse alias transform.

Let $\mathcal P=P\oplus(1-H')$, $R=(A_F B_0,A_G)$ in occupied §3.
Use **both** $Z=R\mathcal P R^*$ and
$Z'=\mathcal P R^*R\mathcal P+1-\mathcal P$. Their free spectra
are inside $[cL^{-2},C]$ by §2. On a right half-plane contour
of bounded length at distance $\gtrsim L^{-2}$ from the interval,
and on $[0,cL^{-2}/2]$, their free resolvents are $O(L^2)$ on a
strip $c'/L^2$ by the fixed-strip derivative bounds. Allow a
fixed larger right endpoint by the bounded norms of the real
columns (absolute row and column sums $CL^{3/2},CL^{-5/2}$).
Both curved Grams differ from their free lifts by $C\delta L^{54}$
using at most four unperturbed factors. Each extra graph insertion
costs at most $\delta$. Multiplying by the lifted free resolvent
of norm $CL^{14}$ leaves residual $\le C\delta L^{68}$, including
the path replacement. Thus the inverse norm is $\le CL^{14}$ and
its difference from the resolvent lift $\le C\delta L^{82}$.
In particular both Grams have a gap $cL^{-2}/2$. These two tests
give surjectivity and injectivity on the actual range even before
using (1). The compressed operator inverse is bounded by $CL$
in Hilbert norm.

The paired determinant is strictly positive. Taking half the
diagonal trace of the contour logarithm gives local scalar terms
with finite site-hit norm at fixed $L$. Substitute the two block
rows of $\mathcal P R^* Z^{-1}$ in occupied §3. The expressions
contain one inverse and at most six regular factors. The inverse
error costs $C\delta L^{82+72}$, single replacements at most
$C\delta L^{14+18+60}$, final product sorting $C\delta L^{2+84+6}$.
Thus $Y$ has norm $\le C\delta L^{180}$, the contraction matrix
has norm $\le CL^{100}$, and the two open ends retain sums
$CL^{-3/2}$ at fixed fine point and $CL^{5/2}$ at fixed coarse
point by §2. Continue complex perturbations by the inverse and
logarithm series at the real chart, decreasing $c_1$ if necessary.
For each fixed derivative order $k$, path derivatives consume
polynomial length moments at smaller rate. In a geometric sum
with residual at most $1/2$ the differentiated powers cost at
most $C_{L,k}(1+j)^k2^{-(j-k)}$ for $j\ge k$. This proves uniform
derivative sums including order six whenever the graph has the
corresponding bounds. No sharp event has been differentiated.

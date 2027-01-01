# A full-rank magnetic field in the support of the vacuum law

The fermion period is $N$. Gauge links live on the doubled lattice with period $2N$. We use the orientation, ordered plaquette test, Haar measure and Berezin functional of the existing definitions throughout. The sign change in the plaquette test and the adjoint transport on fermions enter at different stages of the proof.

## 1. A kernel test for the overlap

Write $T_i$ for the four unitary forward shifts including colour transport, $\Gamma$ for chirality, $H_0$ for the Wilson matrix with the original negative unit term, and $H=\Gamma H_0$. For commuting shifts the Wilson frame gap estimate at commutator error zero gives $1\le H^2$. Continuous functional calculus on this spectrum gives
\[
 B=\operatorname{sgn}(H)H\ \ge 1.
\]
In particular the use of the sign function only needs continuity on the spectrum. See [Sign](TargetMagneticSupport/Sign.lean).

Put $D=1+\Gamma\operatorname{sgn}(H)$ and $X=\Gamma D$. In the conventions of [Symmetric](TargetMagneticSupport/Symmetric.lean) and [Energy](TargetMagneticSupport/Energy.lean),
\[
 X^*H+H^*X
 = H_0+H_0^*+B+B^*
 = \sum_i (1-T_i)^*(1-T_i)+2(B-1).
\]
The first equality uses self-adjointness of $\Gamma,H$ and $\operatorname{sgn}(H)$. The second follows by adding each Wilson increment to its adjoint and retaining the two negative unit terms. If $Dv=0$, testing the left side on $v$ gives zero. Every bond square has zero quadratic form there, so $T_i v=v$ for all $i$. [Frame](TargetMagneticSupport/Frame.lean) and [Flat](TargetMagneticSupport/Flat.lean) implement this implication for `periodicOverlap`.

## 2. A doubled field and its blocked links

Take
\[
 g=\begin{pmatrix}i&0\\0&-i\end{pmatrix},
 \qquad h=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]
On the fine lattice put $g$ on links in direction 0 with starting coordinate $x_0=0$, and $h$ on links in direction 1 with $x_1=0$. All other links are one. Both matrices are in $SU(2)$ and $hg=-gh$. They are constant in transverse directions. Thus the only nonidentity plaquette occurs on the intersection in the 01 orientation and has value $-1$ there. Every plaquette multiplied by the prescribed `fluxSign` equals one. The nontrivial plaquettes extend over both remaining coordinates.

It matters where the seam lands under `fermionLinks`. The first fine link starts at the odd coordinate $2x_i+1$, which never vanishes modulo $2N$. The next starts at zero exactly when $x_i=-1$ modulo $N$. The blocked field therefore has the same lifts with the seams at $-1$. This includes $N=1$. The checks are in [Seam](TargetMagneticSupport/Seam.lean) and [Block](TargetMagneticSupport/Block.lean).

In the actual adjoint basis the two lifts act as $\operatorname{diag}(-1,-1,1)$ and $\operatorname{diag}(-1,1,-1)$. The resulting hops are unitary and commute because each diagonal sign depends only on the coordinate that its own hop advances. Every colour has a minus sign in at least one direction. For a putative parallel section, fix a colour and repeat that component over the colour labels. The resulting vector is fixed by a free antiperiodic hop in the chosen direction. `Paper.no_constant` kills the vector. Applying this to all colours and using section 1 gives
\[
              \det D(\mathrm{fermionLinks}(\mathrm{sample}\ N))\ne0.
\]
This step uses the [actual adjoint coefficients](TargetMagneticSupport/Colour.lean), the [transport calculation](TargetMagneticSupport/Shift.lean) and the [witness proof](TargetMagneticSupport/Witness.lean).

## 3. Recovering the strictly positive integral

At this field every cutoff factor is $c(1)>0$. The existing implication from nonzero cutoff weight gives regularity on the fermion lattice. Charge conjugation has invertible determinant, and the transpose identity makes the charged overlap skew. The finite Gaussian identity `gaussian_both` shows its Berezin integral is nonzero. The oriented ratio is already known to be nonnegative on the regular domain. Together these facts give strict positivity, including its sign relative to the reference mass.

Continuity of the cutoff product gives a neighborhood where the product stays positive. On that neighborhood the blocked links are regular, so the ratio is continuous at the witness. The support of the full nonnegative integrable amplitude contains a neighborhood of positive product Haar measure. This proves $Z_P(N,c,0)>0$. Here the argument $0$ denotes the gauge coupling. The bare gluino mass stays zero throughout. The positive real tilts and the strip estimate in [the continuation package](../target_vacuum_continuation_20270101/PROOF.md) now apply without a further reference measurement. See [Mass](TargetMagneticSupport/Mass.lean), [Open](TargetMagneticSupport/Open.lean) and [Strict](TargetMagneticSupport/Strict.lean).

## 4. Comparing the original compensated readings

For $Q=6(2N)^4$, let $d=Q/4000000$ and $m=Q-d$. On the support in either sector the Wilson half-trace sum differs from $m$ by at most $d$. For real bare couplings $x,y$ the centered exponential integrands compare pointwise by a factor at most $\exp(d|x-y|)$. Integrating both ways and using strict positivity gives, for $s=A,P$,
\[
 |\log Z_s(x)-\log Z_s(y)-m(x-y)|\le d|x-y|.
\]
In particular $Z_P(\beta)\ge Z_P(0)e^{m\beta-d|\beta|}$. For $R(x)=\log(Z_A(x)/Z_P(x))$ the middle terms cancel, leaving $|R(x)-R(y)|\le 2d|x-y|$. The bare complex strip of nonvanishing is $d|\operatorname{Im} z|<\pi/2$.

Fix a real schedule parameter $y$ in its prescribed interval. At the resulting bare coupling $\beta$, the same compensation multiplies the two integrals. Thus
\[
 \log \Re F_P(y) \ \ge\ \log \Re F(y)-R(x)-2d|\beta-x|.
\]
Only the relative cost may be evaluated at the auxiliary real coupling $x$. With physical volume $V$, lower bound $e^{-aV}$ on $\Re F(y)$, upper bound $bV$ on $R(x)$ and error allowance $d'V$ for the last term, one obtains the magnetic bound $e^{-(a+b+d')V}$. [Floor](TargetMagneticSupport/Floor.lean) keeps the order of the quantifiers. The constants are uniform, the depth threshold may depend on the family and period indices, and the two sample points can depend on the depth.

The last step is conditional. In particular the fine plaquette count in the error term cannot simply be replaced by the physical volume. This argument gives no cutoff-independent lower estimate for the measure of the witness neighborhood.

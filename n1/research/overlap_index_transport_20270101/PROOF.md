# Keeping the original index while changing spin signs

## 1. Spectrum on a finite carrier

For a Hermitian matrix $H$ let $B=1-H^2/256$. Assume $\|B\|\le1023/1024$ and $\|H\|^2\le256$. The U01 eigenvalue bound puts every eigenvalue in $1/4\le\lambda^2\le256$. Write

$$
 S(H)=\frac H{16}\sum_{k\ge0}c_k B^k,\qquad
 I(H)=-\tfrac12\operatorname{Tr}S(H),
$$

with precisely the original `signCoeff`. The [diagonal calculation](IndexTransport/Diagonal.lean) generalizes [spectral_series_identity](../mass_gap_u01_admitted_spectral_20261228/ActualU1PolaritySpectralU01.lean) to any finite complex matrix. It applies the original scalar identity at $1-\lambda^2/256\in[0,1)$, so $S^2=1$. Its negative projection $P=(1-S)/2$ has trace equal to the complex dimension of its range. Thus $I(H)=\mathrm{rank}(P)-\dim/2$, an integer in even dimension.

For a continuous family as above the series converges uniformly since $0\le c_k\le1$. The projection trace is continuous and natural-valued. If two such values differed, the intermediate value theorem would give the smaller plus $1/2$. This proves [rank constancy](IndexTransport/Ranks.lean) and [index constancy](IndexTransport/Transport.lean) on any preconnected parameter space, without a global eigenbasis or an antiunitary symmetry along the path.

For a Wilson frame satisfying the six commutator bounds $\le1/40$, the [U01 algebra](../mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonGapAlgebraU01.lean) gives $H^2=1+P_0+E$ with $P_0\ge0$, $\|P_0\|\le48$, $\|E\|\le30/40$. This gives the required residual bound and the stronger squared norm bound $199/4$. See [Frames](IndexTransport/Frames.lean).

## 2. Circular multipliers and the literal endpoints

Let $T_\mu$ be the actual signed forward shift. For each direction multiply its crossing rows by $z_\mu$ of modulus one. More precisely let $D_\mu$ be diagonal, equal to $z_\mu$ when the coordinate in direction $\mu$ is $n-1$, and to one otherwise. Then $T'_\mu=D_\mu T_\mu$ is unitary. The multiplier commutes with all spin matrices. For $\mu\ne\nu$, a step in direction $\mu$ leaves coordinate $\nu$ unchanged, so $T_\mu D_\nu=D_\nu T_\mu$. Consequently

$$
 [T'_\mu,T'_\nu]=D_\mu D_\nu[T_\mu,T_\nu].
$$

[Commutator](IndexTransport/Commutator.lean) proves equality of operator norms. Apply [shift_commutator_admitted](../mass_gap_u01_admitted_spectral_20261228/ActualU1AdmittedPolarityU01.lean) only to the actual links. The changed frames have the same estimate for all real angle vectors. Their Wilson matrices vary continuously, and every phase vector has an angle representative. No continuity of the argument map is used.

For a prescribed mask choose $z_\mu=1$ on antiperiodic directions and $-1$ elsewhere. The [entrywise identification](IndexTransport/Spin.lean) cancels the original minus sign exactly on the periodic seams. In particular the mask selecting one time direction retains a single antiperiodic seam. The all-true mask gives the original $H$ by literal substitution. All masks and circular phases therefore have the same $I(H)$.

## 3. Original measurement and remaining condition

On the original regulator, the [axial generator](../mass_gap_u02_finite_measure_20261228/AxialPlane.lean) is $(\mathrm{chir}-S(H))/2$. The spin grading has trace zero by conjugating with one gamma matrix. The [actual axial trace theorem](../mass_gap_u02_finite_measure_20261228/OverlapIndex.lean) thus gives $I(H)=\mathrm{indexValue}(r,U)$ when the gauge density is nonzero. Section 2 keeps this equality for every spin mask. For each fixed period and cutoff,

$$
 4\mid\mathrm{indexValue}(r,U)
 \quad\Longleftrightarrow\quad
 \exists k\in\mathbb Z,\quad \operatorname{Tr}S(H_s)=-8k .
$$

Both directions hold before passing to any measure or limit. Quantifying over the same active configurations gives the literal [OrderedIndex.divisible](../overlap_ordered_index_20270101/OrderedIndex/Site.lean). The [application](IndexTransport/Support.lean) keeps the period and cutoff filters and the original generator-matching condition. It invokes [of_support](../overlap_ordered_index_20270101/OrderedIndex/Criterion.lean) only at this final step. The spectral argument does not imply the displayed multiple for an arbitrary frame. A proof using the original fundamental SU(2) links must still account for that arithmetic fact.

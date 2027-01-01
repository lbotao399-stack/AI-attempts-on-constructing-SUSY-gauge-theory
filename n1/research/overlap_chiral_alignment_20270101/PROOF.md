# A test for the specified chiral field

In [Supercharge algebra §3, Lemma 2](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md#3-the-chiral-fields) the spin calculation identifies a line. A further argument identifies the physical field on the line. We give two tests for this identification. Here the data are separated correlation functions. [The other argument](TRANSPORT.md) uses the running coordinates of the original two sources.

## 1. What the rotations determine

Fix one selection of zero energy in the same programme. Write \(p=\phi\), \(m=\bar\phi\), \(b_\alpha=\bar\delta_\alpha\) with the indices \(0,1\) of the formal project. The reflected name can differ from the adjoint by a nonzero scalar. Use the hypotheses of [criterion](ChiralAlignment/Equivalence.lean).

The lattice quarter turns fix the positive name. [SpinOnly](ChiralAlignment/SpinOnly.lean) transfers three lifts to the quotient and uses the level-seven representation calculation to get scalar covariance. Reflection gives the scalar law for \(m\). The current rotations and the Ward law give charge spin. Both images \(b_1p,b_1m\) lie at doubled level seven. If \(b_1p\ne0\), apply the **same** rotation equivalence at that level to both images. The [highest-component calculation](../overlap_trace_spin_20270101/TraceSpin/Doublet.lean) puts them on one fixed line. Thus
\[
  b_1 m=z\,b_1p
\]
for some finite complex \(z\). This includes \(z=0\). Consequently, exclusion of every such \(z\) implies \(b_1p=0\), \(b_1m\ne0\). The remaining component of \(b p\) vanishes by the spin relation. These steps use only the representation comparison at this stage. No phase limit for \(b\) has entered.

## 2. Keep the original word and the order of limits

A [probe](ChiralAlignment/Read.lean) consists of a test \(g\), a cut \(F\) and a spectator word \(W\) in the original labels. Require separation of \(g,W\), the prescribed cut around \(g\), and disjointness of the cut support from every spectator support. The measured quantity for a label \(V\) is

\[
 L_{iN}(V)=\sum_{\mu=0}^3
   \operatorname{corrA}_{s.p(i),s.c(N)}
   \big((\bar J_{\mu 1},\partial_\mu F),(V,g),W\big).
\]

The displayed order, signs, A normalization, label list and subsequences are part of the definition. Each summand is separated. [full_word](ChiralAlignment/Read.lean) compares the full selected grid with any local functional obtained by a further extraction. Indeed the former has the existing tiny word error. This error remains tiny under the extraction, so uniqueness identifies the latter reading with the original limiting reading. This proves the comparison on the original selected grid for each fixed test.

By [Probe.limit](ChiralAlignment/Flux.lean) the Ward identity therefore gives
\[
   L_{iN}(V)=\omega((b_1\,\mathrm{read}(V),g),\mathrm{read}(W))+o(1).
\]
Here a tiny error means that for each tolerance it is small for all sufficiently large \(i\) and then sufficiently large \(N\), with the cutoff threshold allowed to depend on \(i\). We never choose a probe depending on \(i,N\).

## 3. Only one relative comparison

Put \(A=L(p)\), \(B=L(m)\) using their original names. Suppose the test in [Calibrated](ChiralAlignment/Device.lean) holds. If \(b_1m=z\,b_1p\), choose \(\epsilon=1/(1+|z|)\) **before** choosing the probe. For this probe \(B-zA\) is tiny by linearity. Yet on its sampled pairs
\[
 |B-zA|\ge (1-|z|\epsilon)|B|\ge (1-|z|\epsilon)c>0.
\]
The sampled pairs occur arbitrarily late in the required nested order, a contradiction. Section 1 now applies. In particular, in the two-name span a combination \(u p+v m\) is killed by both dotted components exactly when \(v=0\).

Conversely, if \(b_1m\ne0\), local separation detects it with a test and a spectator word. Surjectivity lifts the spectators to the original labels. A cut away from them exists. This one probe has a nonzero limiting \(B\), hence an eventual positive floor. If \(b_1p=0\), its \(A\) is tiny, as is \(A\) for every other fixed probe. This proves [fixed_iff and every_probe](ChiralAlignment/Equivalence.lean), with no request for a probe uniform over selections. The [array tests](ChiralAlignment/Floors.lean) exhibit the two quantifier failures. The positive response \(1/(N+1)\) has no fixed floor. For an indexed family \(B_k(i,N)=1_{N=k}\), adapting the index gives one at each cutoff while every fixed probe eventually vanishes.

## 4. Relation to the preceding programme

With the measured condition, [supply](ChiralAlignment/Forward.lean) inserts the resulting chiral law alongside the original dotted variation, with the same coefficient. The level bound follows from the lattice name for the fixed clover current. For general currents it stays explicit.

In the other direction the chiral equation alone would allow \(b_1m=0\). [readings_of_two](ChiralAlignment/Reverse.lean) rules this out under the preceding background. An inverse free coordinate of the right bilinear has bounded coordinates and free reading \(-1\). The [uniform closed-vector bound](ChiralAlignment/Bounded.lean) implies that some such vector has nonzero dotted variation. With the early square this fixes strict positivity of the scale. If the response of the reflected name vanished, the star variation and the mixed algebra would force stationary motion of the two names, contradicting the high test by [#2746](../overlap_axial_current_20270101/PROOF.md). Apply the fixed-probe result. The extra assumptions in this converse already occur in the preceding programme.

[zero_iff and programme_iff](ChiralAlignment/Previous.lean) keep the same \(P,\mathrm{op},D,X,n,o\). The substitutions are made for every theories witness and associated lattice facts, with no change of word list or selection. This proves an equivalence of conditional inputs. The required samples for the actual interacting measures still have to be obtained independently.

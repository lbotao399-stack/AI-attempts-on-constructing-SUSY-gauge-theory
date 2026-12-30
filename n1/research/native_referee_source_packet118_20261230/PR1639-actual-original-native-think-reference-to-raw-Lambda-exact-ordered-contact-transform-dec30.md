# Exact finite raw Λ ↔ actual native Reed.think reference source, all ordered words

This is an algebraic receiver for D01's actual canonical occupied-to-Berezin bridge. Use the actual native finite CAR space with real skew unitary J commuting with the reference Q=(1+Γ)/2 in D01's physical reindex/charge convention, Q_-=1-Q, target C=JΓ. Actual old reference bra is Ω_Q by Dial.Shawl.constB; the physical occupied ket Ψ_P or any ket is allowed. This does not assume the interacting native history already transports all raw marks.

The target-adapted raw source of D01 is \(\Lambda(f)=c(Jf)-b(f)\). Split it into
\[
 A(f)=c(JQf)-b(Q_-f),\qquad
 B(f)=c(JQ_-f)-b(Qf).
\]
Then Λ=A+B, and the exact full reference bra identities give \(\langle Ω_Q|B(f)=0\). Both A and B are isotropic separately, since Q and Q_- are orthogonal and J preserves them. Their cross CAR is
\[
 \{B(f),A(g)\}= -f^T JQ g+f^T JQ_-g=-f^T Cg,
 \qquad
 \{A(f),B(g)\}=+f^T Cg .
\]
Here b is the linear (transpose) annihilator, not conjugated coefficients. The signs are actual ordinary field order.

The literal native YM/CF/Reed/Tip.lean defines think s as put i when i∈s and -takeF i otherwise. In reference basis s=upperP (transported by actual helix to tickA Q), the exact A source is
\[
 A(f)=\text{think}(s)\big((JQ+Q_-)f\big).
\]
The fixed input transformation is unitary on Q/Q_- with determinant fixed independent of gauge. It is an actual physical spin/pair basis change, not a gauge-dependent overlap inverse. think alone without this transform and the contact below is not the raw target source.

For every ordered list f1,...,fn, including mixed/odd and singular overlap configurations, one has the exact identity
\[
\left\langle Ω_Q\,\middle|\prod_{j=1}^n\Lambda(f_j)\middle|v\right\rangle
 = \sum_{\text{partial disjoint pairings }M}
      \operatorname{sgn}(M)\prod_{(i,j)\in M,\ i<j}(f_i^T C f_j)
      \left\langle Ω_Q\,\middle|\prod_{k\notin M}^{\rm original\ order} A(f_k)\middle|v\right\rangle.
\]
Here sign is the usual ordered exterior contraction sign, taking each removed pair in increasing slot order and leaving all open slots in their original order. It is exactly the signed contact transform on the original polynomial labels. Proof: expand Λ=A+B, move every B to the left across A factors using the true graded anticommutator. Any surviving B left factor kills the actual bra; the remaining terms match each B at slot j to a previous A slot i exactly once, with contraction \(+f_i^T C f_j\); an exterior commutation gives the sign. There is no multiplicity from order: process the leftmost still unpaired B or induct on the original list size, each partial pairing identifies uniquely its later endpoints as B factors and earlier as A factors. The identity holds for every ket v without compatibility, P inverse, or vacuum denominator.

At P=Q all uncontracted nonempty A words give zero against the filled reference: A contains only creation in occupied Q and annihilation in empty Q_-, which individually kill that ket, so the last A factor kills it. Hence the raw reference pair is exactly +C in this ordered source convention. This is the universal local contact, not an interaction or scale-dependent rephasing. For general P the actual A moments carry the shifted/centered physical data; the raw source is obtained by this ONE fixed contact polynomial transform before gauge integration. Its inverse replaces the contraction C by −C (exterior Wick operators are finite triangular and their Gaussian contraction operators commute on exterior derivative slots). Thus the true one normalized vacuum cancels any common volume sign, not the gauge-dependent body.

This closes the finite canonical source reindex of the actual native Reed.think source when that is the actual marked root chart. Reed.Tip.wordF/moment supplies exact ordered think evaluation for its own native spelling. The further physical task is to identify that chart with the particular native full marked history (the Scree/Roots full physical marks and their transfer), keeping the same contact and actual physical finite raw gauge observable. Do not replace think by Λ as operators or assume an arbitrary later Gaussian chart transports this correction without its exact source adapter. No equality of altered doubled hard-two and original one-hop trajectories is claimed.

# C15 inner slab certificate for the actual center-integrated contact and scores

Native fixed-output N6→2 geometry, original positive first bare lift,
original two external spatial angles, z=log 2 diagnostic, and full
labeled odds as in c15_w5_full_normalized_chichi_tubes.md
(52e9c78098c6873ca10470ce81e3fc0a8b209e80d72751f90e2f476f860db78e)
and c15_w5_ambient_complement_invoice.md
(94c1689163a7dee261f4b2d0660b4ec8eca318057e919dc3514458f49d07cf62).
This controls inner observables at every fine field and tag in a
declared slab of the true orbit-averaged measure, not its full mass.

From the original shared-edge enumeration, J=z sum_{e shared} r_e
includes exactly two labeled edges and |J|≤2z on this geometry.
With A,B the outer-edge fields and A',B' the actual left-angle
slopes, put a=tanh A, b=tanh B, j=tanh J, and use the exact
two-sign expectation
  E[s]=(a+jb)/(1+jab), E[t]=(b+ja)/(1+jab);
  C=Cov(s,t)=j(1-a²)(1-b²)/(1+jab)²,
  S=A'E[s], T=B'E[t], L=A'B'C.
No conditional sign reference is independent of the true weights.
Always |C|≤|j|: use (1-a²)(1-b²)≤(1-|ab|)² and
1+jab≥1-|ab| (strictly positive at finite fields). A quantitative
general bound even outside the favorable slab is
  |C| ≤ sech²((|B|−|J|)_+)
        |j| (1−a²)/(1−j² a²)
(and swap A and B). Indeed conditional E[s|t]=tanh(A+Jt), the
effective marginal field for t equals B+atanh(ja) with shift <=|J|,
and Cov(s,t)=Var(t)(tanh(A+J)−tanh(A−J))/2. It gives a separate
strict small-contact gate for an enclosed |J| near zero, including
disfavored fields that fail the saturation test.

**Favorable main slab.** This test is independent of two-sign orbit
representative. Canonicalize signs so A,B≥0, changing the signs of
A',B',J correspondingly (never rotating V). Accept a certified point
or interval cell if
  |A|,|B|≥4z; J*sign(AB)≥0; and the canonical
  A'/z,B'/z∈[−1,−127/128].
Equivalently evaluate A,B,J and slopes via *all* actual predicted
quaternions and use interval arithmetic, with no covariant tip
error erased across a support branch. Then 0≤L/z²≤c* and
S/z,T/z ∈[−1,−1+d*], where the exact constants are
  c*=(15/17)(1024/66049)^2,
  d*=1−(127/128)(255/257)=511/32896.
Proof: canonical a,b≥255/257 and j≥0, so E[s]≥a and E[t]≥b,
the denominator in C is ≥1, sech²(4 log 2)=1024/66049
and tanh(2 log 2)=15/17. For a different noise or extra shared
labels the finite constants must be recomputed; don't copy as
an admitted parameter claim.

Actual feasibility controls: at U=I with the originally marked
V=iσ1, A=B=5z, J=2z and the two canonical slopes are −z.
The slab has strict inequalities relative to the lower field and
coupling thresholds and the upper slope threshold; |slope|≤z
globally supplies the remaining bound. Every supported native
tag obeys this at the flat assembly. The actual noncentral
defect qε on (1,0,0,0)→(1,1,0,0), added without a global seam
to a neighborhood of U=I, remains accepted for all sufficiently
small ε by actual strict-branch continuity on the finite tags.
This yields a nonflat open positive-weight region, not an
explicit accepted ε radius or proof of an ambient bulk. The
opposite pure gauge exterior (g,g^-1) with g=(3+4iσ1)/5 gives
J=−14z/25 and both slopes −3z/5, so the actual same fixed-output
law has an open rejected region as well; it is not supplied
by an artificial list of A,B,J values.

**What a certified ambient weight set buys.** For this positive
original m=0 law the true full χχ mark h∈[0,36] by accretivity.
Let η be an independently certified upper bound on *ambient*
probability of all nonaccepted or unenclosed fields and tags
under the **orbit-averaged** original density (Σ tags, Wilson,
Pf, all remaining outputs and the exact sign partition Z).
Then the complete original normalized second angle response obeys
  |R| ≤ 36 z² [ c*+(1-c*)η + d*² + (4-d*²)η ].
Indeed |Cov(h,L)|≤36 E|L|, split by the slab. The two centered
scores' variances are each bounded by the moment about −z,
≤z²[(1−η)d*²+4η] for η as actual mass (monotonicity allows an
upper bound). Therefore |Cum(h,S,T)|≤36 sqrt(Var S Var T).
This replaces the constant 54z² by about 0.0163 z² at hypothetical
η=0, with a full auditable score-and-contact gate, albeit the
absolute error scale is still too large to certify the earlier
angle sign. A rigorous η is not available from Framing and
likelihood without the actual outer integral/bound. Small
unnormalized Haar coverage does not qualify. A signed ambient
result needs the joint centered h/score/contact moments by
slab, or the signed complement invoice, not this absolute bound
alone. No samples/Git/Calendar.


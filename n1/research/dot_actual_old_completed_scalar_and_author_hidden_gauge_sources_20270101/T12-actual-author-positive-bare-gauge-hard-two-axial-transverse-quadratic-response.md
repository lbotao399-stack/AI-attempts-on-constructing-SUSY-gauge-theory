# Actual author projected positive bare gauge scalar: a nontrivial exact hard-two quadratic response

After the constant adjoint phase collapse, the remaining bare difference is the actual positive raw gauge scalar and its strict raw guard. This note isolates its actual flat classical quadratic response, not the complete interacting marginal. It uses the author retained 2n→n hard link product, no soft bond kernel or new delay/fit.

## 1. Literal physical author bare action has the same leading Wilson quadratic on its RAW lattice

YM/CF/Vale/Bob.lean SHA 97b728d82f3bfd1d0bf33227eeae451536c2fe0c5a356fbd2a730f8927ee5b1d defines ren(B,U)=energy(U)−sum actual Pressure.Cell Design.bulk(B)*residual(U,cell), basicP=(ren(U)+ren(echo U))/2. Here WilsonStartup.Face.residual is surplus of the actual positive faceValue, and WilsonStartup.Curvature.lean SHA 7fc3a7400fc43d294775543a8e87ee8820f89330385f2656ae49df04dc8c2aff defines surplus=price−||curvature||²/2−diagonal fourth, with exact surplus_jet : FlatAt 5 for any smooth true face through identity. Thus this true raw correction has no quadratic jet. Echo is pointwise fundamental conjugation, preserves the trace price, and its actual linear color map is orthogonal for SU(2); averaging the two raw gauge energies does not double or change the quadratic. Gauge.MatrixGroup.lean SHA dfa5f7411b6482cfe2544a58677ecabf9e484b390520736ca0a18daf8dd006cb has price=1−ReTr/2=chord²/2 in the defining representation. This is precisely the old original β-leading Wilson energy, after dropping the actual flat scalar, but on a different physical lattice. The old smooth-collar factor is not being identified with the new raw sharp indicator.

For true near-identity physical link paths exp(i times Pauli A) at fixed finite period, the raw gauge quadratic energy is 1/2 sum ||d1_f A||² in its actual positive stored faces. Raw sharp guard contains an open flat chart, so it does not change this local classical jet. We do not infer a global weak-field Laplace asymptotic over all toron or topological components from this statement.

## 2. Actual hard link product and one transverse fiber

Take n even, n>=2, on the actual author's retained periodic gauge torus. The positive stored raw product is Cube.links(U)(y,i)=U(node y,i) U(node y+e_i,i), node y=2y+1 (Cube.Refine SHA da6cbc9e3d13223efa7e4212f6b038a37d66bc6db47b8457ca328c25cb0ba2db). Its true first derivative at identity is addition, exactly the two ordered positive stored links, no soft averaging. For a retained scalar momentum p along a physical axis a, and retained transverse link direction i≠a, the actual fine Fourier aliases have k_l=(p e_a+2πl)/2 (l∈{0,1}⁴), with harmless 2π reindex at seam. Raw plane wave measured from actual odd center x−1 gives at node y phase exp(i p y_a); the actual two-link derivative is E_l,i=1+exp(i k_l,i). For i transverse, k_l,i is 0 or π, and E_l,i is exactly 2 or 0. Thus each lifted dual current E_l,i^* e_i annihilates its own fine forward gradient q_l, exactly even at wrap. We may minimize on the fine transverse quotient without a spurious longitudinal gap; root-fixed gauge conventions do not change this transverse dual response.

Use Delta(k)=sum_j |exp(i k_j)−1|²=4 sum sin²(k_j/2). Fine physical Parseval is 16 n⁴ once (16 distinct actual raw centered residues), coarse n⁴ once. Hence the covariance coefficient for this actual raw quadratic minimization at fixed transverse retained mode has
  G_h(p)= (1/16) sum_l |E_l,i|²/Delta(k_l).
The formula follows directly either by weighted Cauchy-Schwarz and its exact optimizer a_l proportional to E_l,i^*/Delta(k_l), or by the actual hard Schur dual minimum. It is a covariance of the classical quadratic Hessian, not a claim about the actual normalized full projected law. No harmonic division: take p nonzero, all k_l then have Delta>0; take p→0 only in later polynomial comparisons. In this single transverse axial fiber the other transverse directions decouple by reflection, and one can use a real cosine/sine pair or complex test followed by reality.

## 3. Exact nontrivial irrelevant term, not a scalar retuning

Put r=sin²(p/4), Delta_c=4 sin²(p/2)=16 r(1-r). Of the contributing aliases l_i=0, the a-th axis gives r or 1-r in Delta(k_l)/4, and each of the other two axes contributes 0 or 1 independently. Thus
  G_h(p)= 1/16 sum_{m=0}² binom(2,m) [1/(m+r)+1/(m+1-r)].
Combining fractions in each true m group uses (m+r)(m+1-r)=m(m+1)+r(1-r), numerator 2m+1. Consequently
  G_h(p)= 1/Delta_c + 6/(32+Delta_c) + 5/(96+Delta_c).
The first term is EXACTLY the original old single same-grid Wilson covariance on this transverse fiber, not just asymptotic. The extra two terms are positive and analytic at p=0. In particular G_h(p)~1/Delta_c has the original continuum kinetic normalization, but at the actual p=π (allowed on even n), G_h=7/15 while the old Wilson covariance is 1/4. No constant rescaling of β can identify these two classical responses at all momenta (the normalization at small p already fixes that scalar to 1).

The actual eliminated classical retained precision is
  K_h(p) = 1/G_h(p) = Delta_c/(1+Delta_c B(Delta_c)),
  B(t)=6/(32+t)+5/(96+t).
Its difference from the old same-grid Wilson precision is exactly −Delta_c² B/(1+Delta_c B), a negative fourth-order analytic correction on this axial transverse fiber. The resulting rational extended denominator after combining fractions is 12(Delta_c²+72 Delta_c+256), with strictly negative real zeros −36±4 sqrt(65). The actual real Delta_c range [0,4] avoids them; compactness gives a finite complex strip about the real p-circle, uniform in n for this fixed factor-two response. Thus on this specific fiber it is a genuinely local exponentially decaying irrelevant correction in the corresponding one-dimensional Fourier coefficient expansion, not an exact nearest-neighbor scalar penalty. This does not establish the all-momentum nonlinear four-dimensional bank or the actual positive projected raw gauge density beyond its classical response.

## 4. Scope

This is an exact mathematical hard-two physical leading-response diagnostic of the actual author's remaining positive bare gauge marginal. It quantifies why a literal nearest-neighbor old gauge action substitution is unjustified even after the complete SU(2) adjoint phase/source orientation is settled. The common continuum quadratic normalization survives; a local irrelevant RG comparison is plausible only with a source construction and price for the full actual projected gauge scalar, its true raw cut/rare fibers and scalar pressure, not by merely retuning β or assuming equal physical measures. No statement of actual finite normalized covariance in nontrivial toron sectors or endpoint law, and no full U03/U04. Native replay separate.

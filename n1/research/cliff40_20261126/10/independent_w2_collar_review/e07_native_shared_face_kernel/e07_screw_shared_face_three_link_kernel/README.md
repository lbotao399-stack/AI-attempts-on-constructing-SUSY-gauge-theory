# Native three-link cubature with one true shared Wilson face

Original N6 beta8 e1 screw AP, actual literal signed C gamma0 magnetic midpoint in the whole original field law, same fixed m∈[-353/1620000,0]. Extend previous disjoint endpoint cubature by **one genuine plaquette-sharing** raw variable. Gives exact dependence and positive finite-window option, not a full thermal sign or run of a massive determinant computation.

## True graph and exact obstruction to unchanged tensor degree/36 cubature

Choose q=U1(t0,x=0), r=U1(t3,x=0) the prior two actual marked links and s=U1(t1,x=0) one new actual raw spatial link. Exact 6^4 screw graph gives q,s touch **one common original temporal plaquette** (between t0/t1), r shares none with them, each has six original incidences. Keep glued fundamental signs and oriented adjoint transport. Original Wilson weight as a function of these raw SU2 variables, conditional on all other gauge fields, is precisely
 exp[8(A·q + B·s + C·r + q^T O s)]
up to the same positive outside scalar. A,B each from 5 unshared staples and C from 6. The shared loop real scalar is a real Euclidean bilinear with O orthogonal: left/right unit quaternion multiplications and possible inverse are all isometries. Rotate s coordinates by O to replace the interaction by q·s, adjusting B and literal coefficients without changing Haar. Native raw Pf/cofactor degree bound is 4 separately in each quaternion (Λ^k(Ad direct sum Ad)); one actual endpoint magnetic leaf adds degree1 to q and r, not interior s. Thus native raw polynomial has separate maxima (5,4,5). This is before dividing by any Pf or spectral indicator.

First integrate r exactly by its original positive 36-node rule; the remaining q,s polynomial degrees are unchanged. For fixed s the q staple is A+O s, norm<=6 and original 36 positive nodes integrate q exactly. But the resulting s dependence is generally NOT a polynomial times the original single-site exp(8 B·s). Already at actual trivial **outside** gauge links, the raw Wilson law has A=5 e0 and O=I. Its true q marginal for constant polynomial is
 J(s0)=2 I1(8 sqrt(26+10s0))/(8 sqrt(26+10s0))
      = Σ_(k>=0) [16(26+10s0)]^k/[k!(k+1)!].
For s0∈[-1,1], its sixth derivative is at least 16^6 10^6/7!>0, and all higher orders likewise positive. This is an exact counterexample to a general fixed degree-5 outer Gauss guarantee by sequentially applying the old rule. It is already a true Wilson conditional normalization counterexample, not an assertion about numerical sign of a particular full native Pf product. Dropping the I1 normalization of the conditional q rule would give the wrong same physical law. Exceptional exact closure: if the true outside A=0, convolution is scalar on each S3 harmonic and only degrees n<=5 of q polynomial contribute; its s output degree<=5+4=9 with separation rank at most 91. Then standard positive scalar+angular Gauss degree9 suffices; no assumption generic A vanishes.

## Exact infinite and strictly-positive directed finite moment form

On normalized S3 Haar, use real orthonormal harmonics Y_ni with (n+1)^2 components. Exact SU2 spin expansion
 exp(8 q·s)=Σ_(n>=0) λ_n Σ_i Y_ni(q)Y_ni(s), λ_n=I_(n+1)(8)/4,
by addition theorem Σ_i Y_ni(q)Y_ni(s)=(n+1)χ_n(q s^-1). Each Y is a homogeneous quaternion polynomial of degree n. Thus after r integration, for real polynomial p(q,s)=Σ c_ab q^a s^b, the exact double signed mark is absolutely convergent sum of separable moments
 Σ_n λ_n Σ_i Σ_ab c_ab [∫q^a Y_ni(q) exp(8A·q)dq] [∫s^b Y_ni(s) exp(8B·s)ds].
Each moment reduces to the true radial S3 series of the prior cubature generalized to degree n+5 (nonnegative factorial tails; signed coefficients combined by endpoint products). This is a practical finite-rank contraction description at chosen accuracy, not a general rank-one kernel or a claim of simplicity for high precision. The kernel's infinite series is exact; local Haar integrals are algebraic moments and actual Bessel coefficients.

For first omitted n≥32, I_(n+1)(8)≤2·4^(n+1)/(n+1)!, uniformly; use first term and exp(16/(n+2))<2. In the sum (n+1)^2 times that bound the next term ratio is <=4(n+2)/(n+1)^2<1/2. The **absolute uniform** tail times e^8 gives relative error δ on the exact kernel because exp(8 q·s)≥e^-8. Hence finite angular polynomial kernel K_N is strictly positive everywhere as soon as δ<1:
 1−δ ≤ K_N(q,s)/exp(8 q·s) ≤ 1+δ.
Exact rational thresholds are N=31 δ<1e-10, N=64 δ<1e-45, N=384 δ<1e-590. Keeping native sign orientation, one can either compute the truncated separation via exact finite moments, or use positive product weights and positive K_N with polynomial degree N+5 in each variable to obtain exact positive cubature for that truncated integral. In the latter route use d+1 equally spaced longitude points and ceil((d+1)/2) Gauss nodes each for S2 latitude and tilted S3 scalar, with d=N+5; only truly required low-degree r retains 36 nodes. Exact result of a finite truncation does NOT mean untruncated series has vanished.

## Same original signed denominator and honest target cost

Replacing only the single shared plaquette factor in the full model, with any angular fields and masses fixed by the same original model, changes its unmarked signed partition by ≤δ Z_abs, and true marked raw numerator by ≤δ ∫|Pf M| W (C gamma0 rows as used before). Prior genuine signed odd-screw certificate yields Z_abs/Z_s<2 and four-row same-Z absolute cofactor moment <5e8, using W-good inverse<=1e7 and actual rare-W-bad tail (no assumed pointwise mark positivity). Hence Z_N>0 and same-denominator normalized signed source changes by <3·5e8 δ/(1−2δ), in particular N=384 certifies <1e-580. This is mathematically below the previous signed comparison target but computationally much larger separation rank; checker reports true counts for planning. No global outer moment, M_j, or signed phase closure claimed.

Replay exact original screw graph, sixth derivative, positive Bessel tail and first six harmonic normalizations with check.py ../e07_screw_full_angle_marked_cubature/receipt.json. No field sampling, factor/GPU or publishing.

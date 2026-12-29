# Independent ordinary double mixed fan: second weak S,Y0 Cartan component

This computes ONE cross-root ordinary weak two-cubic source graph family for S(x),Y0(y)=B S(y), using the ordinary four-dimensional physical canonical free fields and gauge-spin interaction, independently of the primary LLC two-loop marked kernel. It reproduces its formal fan contribution on the particular pure Cartan recipient c2^0 c222^0 c1^0 c111^0 (ordered as written). It does NOT compute the connected ΓB channel, the full closed corrected Y product, actual moved receiver, or any original interacting overlap measure limit.

Use previous independently reviewed ordinary mixed SC source (twist-comparison-BS-SC-ordinary-mixed-scalar-second-order-correction-dec29.md and checker), same native gamma frame C, massive-free limit, hard spin raw X, gauge a=2A, f=Fraw_++=8b, Xdot i=ρ_X c_i/2. The prior ordinary two-root covariance in these units has explicitly signed coefficient
  <a^b_ν(y) X^a_α(x)>_external = −2g ε_{cba} (γ^ρ γ_ν)_{α i} ∂_{x,ρ} I_{X_c^i}(x,y),
where I_P=∫G(y-z)P(z)G(z-x)dz. The prior SC source established this ordered mixed sign and the ordinary Feynman-parameter singular part. Here there are TWO independent such mixed lines from the two curvatures f_b(y) to the two hard spin slots of S(x), each with one same canonical gauge-spin cubic vertex and one emitted soft spin, with the other original S(y) both spectator slots. No source proper or connected two-line addition is included.

## 1. Ordinary double mixed line polarization

Take n=(-i,-1,0,0), m=(0,0,i,-1), f=∂_n a_m−∂_m a_n at the leading ordinary curvature. Exact native gamma matrices, with hard/soft lower indices +/−, give
  (γ^ρ γ_m)++=0, (γ^ρ γ_n)++=2n^ρ;
  (γ^ρ γ_m)--=2m^ρ, (γ^ρ γ_n)--=0;
  (γ^ρ γ_m)+−=2n^ρ, (γ^ρ γ_n)+−=0;
  (γ^ρ γ_m)−+=0, (γ^ρ γ_n)−+=2m^ρ.
Thus the four mixed f-X line kernels, with the common ε_{cba}, have signs/factors and derivative pairs
  pp: +4g ∂_{x,n}∂_{y,m};
  mm: −4g ∂_{x,m}∂_{y,n};
  pm: −4g ∂_{x,n}∂_{y,n};
  mp: +4g ∂_{x,m}∂_{y,m},
all applied to I of the appropriate soft polarized spin field. The selected soft recipients are Xplus with two n derivatives and Xminus with two m derivatives; their normalized dual-direction polynomial is p_n(z)^2/2 or p_m(z)^2/2. Its singular convolution is P2 L with P2=(p(x)^2+p(x)p(y)+p(y)^2)/6 and L=−log|x−y|²/(16π²). Any homogeneous degree≤2 polynomial ambiguity of this harmonic dual-direction convolution is killed by the derivative pair because at least one derivative is not its own dual direction (checked in the exact code); no IR polynomial coefficient is fitted. Lower-degree polynomials are killed by two derivatives as well. This is the same ordinary local singular coefficient prescription as the prior mixed benchmark.

Evaluate derivatives at y=0 before angular average on |x−y|=1. For each Leibniz subset of differentiated P2, retain remaining log derivatives with x/y endpoint signs and mutually null n,m. The exact sphere moment of N^a M^b p_n^c p_m^d vanishes unless a=c and b=d; otherwise a! b!/[4·6·...·(4+2(a+b)−2)], as in prior ordinary checker. For each pair multiply the TWO line polynomials before averaging; multiplying separate angular averages would be incorrect. Exact direct pp·mm moment=11/1080 and crossed pm·mp=1/1080 in the derivative-of-log convention excluding its common −1/(16π²) factor.

## 2. Odd order, color, identical curvatures and fixed field normalization

The direct replacement of hard S(x) plus/minus slots gives ordered output [c111,c222,c1,c2] with two original spectator S(y) slots. Its permutation to the target [c2,c222,c1,c111] is odd. The crossed recipient assignment has first two slots interchanged, hence its permutation is even. The paired raw mixed signs are equal and negative in both direct and crossed cases (each product of the displayed ±4g, including the common log prefactor square). To check that independent Wick replacements carry no extra double sign, write ordered hard and spectator odd slots followed by the two even-vertex odd pairs [x1,x2,y1,y2,η1,χ1,η2,χ2]. Contract x1 with η1, then x2 with η2; each crosses three odd slots, combined +, and moving soft χ1,χ2 back past two spectators each contributes even. Reversing hard/soft order in an individual vertex is already in the pinned one-line mixed convention, and swapping the two even vertices leaves the same overall sign. The two identical f_b slots supply two pair assignments; the order of two integration vertices cancels the 2! expansion denominator, so no additional multiplicity. All target outputs have color0; the hard spin color a and curvature color b must be the two distinct nonzero colors. Sum ε_{0ba}²=2.

Thus, after the actual odd output signs, the raw coefficient is
  (2 colors)(2 curvature slots) [g²/(16π⁴)] (11/1080−1/1080)
  = g²/(432π⁴).
The two input S factors contribute 4/ρ_X² each, B contributes 1/64 and four final X each ρ_X/2, total factor 1/64. The coherent normalized coefficient is therefore
  g²/(27648π⁴) = t²/27,  t=g/(32π²).
The exact ordinary derivation did not use the primary target number to set the sign. Only after it was computed, compare to primary m2fan(S,Y0) selected Cartan coefficient 1/27 in t² units from the original standalone marked checker. They match.

## 3. Binding scope

This is a fixed ordinary independent double-mixed cross-root fan graph diagnostic in the chosen weak representative. A complete ordinary second product source also has connected ΓB topology, actual source proper and restoration terms, corrected Y input terms and the changed moved receiver. In particular the primary raw second SY Cartan component is not the actual target Λ(S⋆Y)/(b t)=13/48; that reader uses the full moved tree columns and corrected input. Same-history original actual field/profile contact completion, normalized second-positive error and E/z/force/group receiver transport must be verified. This ordinary exact value is not a measured original lattice correlation or a proof of raw physical Q2, actual U or NP coefficient. No score.

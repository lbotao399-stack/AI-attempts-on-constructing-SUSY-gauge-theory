# Uniform quaternionic 2×2 affine harmonic-pencil sublevel: exact quadratic reduction

New finite algebra for the genuinely non-Cartan low toron block. Exact flat AP toron15:45:46 has quaternionic dimension two in each Weyl space (two charged complex spin components paired with antiunitary opposite charge). Choose quaternionic frame so first charged Weyl complex generators are A_i=diag(i,−i), A_j=[[0,1],[-1,0]], A_k=A_i A_j. Orthogonal quaternionic columns (1,j)/sqrt2 and (i,k)/sqrt2 satisfy A_i v=v i, A_j v=v j and hence A_k v=v k. Thus a fixed quaternionic unitary conjugates the free harmonic Weyl pencil to qI₂ with q∈H (a fixed scalar and oriented physical harmonic coordinate can be absorbed). No assumption on noncommuting perturbation of its offset.

**Exact finite statement.** For every constant 2×2 quaternionic E with ||E||≤α and η>0,
 Vol₄{q∈H : s_min(qI₂+E)≤η} ≤ C η²(α+η)²,
 absolute C. This allows sphere and nilpotent degeneracy; codim4 not uniform.

Proof. If s_min≤η then |q|≤α+η by singular triangle. Choose unit approximate kernel v=(v1,v2) with ||(qI+E)v||≤η. Split into cases |v1|≥1/sqrt2 or |v2|≥1/sqrt2, swapping rows/columns in second. Write E=[[a,b],[c,d]], and residual r_j. If b=0, first equation gives |q+a|≤sqrt2η, volume O(η⁴). Otherwise q+a=b x, with x=b^-1(q+a). First equation gives v2=−x v1+b^-1 r1. Substitute second:
 (c−(q+d)x)v1 = r2−(q+d)b^-1 r1.
Using |q|≤α+η and |v1|≥1/sqrt2 gives
 |x²+B x+C|≤C₁ η(α+η)/|b|²,
 B=b^-1(d−a), C=−b^-1 c, exact ordered quaternion multiplication (q+d=b x+(d−a)). Jacobian from x to q is |b|⁴.

**Uniform unilateral quadratic volume lemma.** For arbitrary B,C∈H, ε>0,
 Vol₄{x: |x²+Bx+C|≤ε} ≤C₂ ε².
Write x=t+v, B=b0+bvec, and shift u=t+b0/2,w=v+bvec/2, absorbing fixed constants into A∈R,Cvec∈R³. Exact polynomial real/imaginary parts become
   (u²−|w|²+A, 2u w+bvec×w+Cvec).
For |u|≥sqrt ε the imaginary part is affine real linear in w with matrix 2u I+[bvec]×. Its smallest singular value is 2|u| and determinant modulus ≥(2|u|)^3. Thus w-slice volume≤C ε³/|u|³; integrate u on both half-lines from sqrt ε to infinity, yielding C ε² independent constants. For |u|≤sqrt ε, real part gives ||w|²−A|≤2ε. If A≤4ε, w lies in ball radius sqrt6ε, and slab length2sqrtε gives Cε² (empty case A<−2ε trivial). If A>4ε, w lies in radial shell radius r=sqrt A, volume≤C r ε, and |w|≥r/sqrt2. For each fixed such w project imaginary on w/|w|; bvec×w term vanishes, leaving 2u|w|+Cvec·w/|w|. Its ≤ε interval has length≤C ε/r. Multiply shell and Fubini: Cε². This proves uniform lemma. Restoring |b|⁴ Jacobian gives main bound, plus other pivot case. No coefficient boundedness needed for quadratic lemma; exact positive mass not inserted in this geometry. 
**Important variable-offset limitation.** This affine result does NOT follow for an arbitrary C¹-small varying E(q). Choose b nonzero real fixed and E(q)=[[0,b],[q b^-1 q,0]] near q=0. Then (qI+E(q)) has exact kernel (v1,−b^-1q v1) everywhere, with ||DE||≤O(|q|/|b|) as small as desired in a ball much narrower than |b|. Thus even C¹ small derivative is insufficient in the general quaternionic case; require actual higher derivative/control preventing quadratic cancellation (e.g. D²E≪1/|b|) or structural constraints from gauge response. Actual global near-flat O(aα) link and genuine low Riesz cluster with gap ca may yield C^k offset O(α) for fixed k, but extending the uniform sublevel lemma under this stronger varying perturbation still needs a proof. No direct affine replacement: O(α²)≫η=ρ on true residual diagonal.

This general finite affine pencil removes charge-preserving Cartan restriction of the algebra, but not the actual physical noncommuting harmonic trajectory. Even if a valid uniform varying-offset sublevel and actual coarse full fiber derivative hold, need physical same-law harmonic probability/density bound and genuine low source support, not separately normalized law. Exact rank correction and counterexample15:38/41 remain. No U08/U09 completion.
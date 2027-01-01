# Exact point-capacity improvement to fixed-cap paired action, paying three groups

Signed 947_breaking_scope Dec27. Deterministic scalar Sobolev improvement and conditional actual three-separated-active-group shell under original measure. All native curvature, action and paired chiral constants retained from prior independently accepted notes. No full D01 or grade.

## 1. Rigorous four-dimensional lattice point capacity

Use ordinary scalar W0=4I−(1/2)Σ_{μ=1}^4(Tμ+Tμ†), so Fourier W0(p)=4(1−s(p)), s(p)=Σ cos pμ/4. For finitely supported u, Fourier Cauchy gives |u_x|²≤G W0-energy, where G=(2π)^−4∫ W0(p)^−1 dp=(1/4)Σ_{j≥0}p_j, p_j=origin return probability of simple nearest-neighbor random walk on Z⁴. Odd p vanish. Equality of sum by paired expansion 1/(1−s) averaging p→p+π(1,1,1,1), then positive monotone expansion of 1/(1−s²). Point singular integrable in four dims.

Exact even count p_{2n}=binom(2n,n) [Σ_{n1+...+n4=n} binom(n;n1,...,n4)^2]/8^(2n). Bound n≥1:
 p_{2n}=∫s^{2n} ≤2∫exp[−2n(1−s)] =2[ (2π)^−1∫exp[−(n/2)(1−cos t)]dt]^4 ≤π²/(8n²),
using symmetry s→−s and 1−cos t≥2t²/π² on |t|≤π. Therefore
 G≤(1/4)Σ_{n=0}^{32}p_{2n}+π²/(32·32)<.308320+.009766<.32.
First sum exact rational below 308320/10^6; tail uses π²<10. Reproducible exact integer checker below, no floating integration.

## 2. Improved universal scalar Kato Sobolev w>=2.58

Use H4=||ψ||4²=1, u_x=|ψ_x|, w=<ψ,Wψ>≥<u,W0u>, and n_x=u_x² with Σn_x²=1. Then n_x≤M=min(1,.32w). For any 0≤M≤1,
 Q(M)=M if M≤1/√2, else M³+(1−M²)^(3/2)
bounds Σ n_x³. First branch immediate n³≤M n². Second by convexity of x^(3/2) for x=n² ∈[0,M²], Σx=1, maximum fills one M² and one remainder (if M²=1/2 two equal); finite-dimensional mass shifts increase objective, monotone approximation for infinite support. Q continuous and nondecreasing (derivative 3M[M−sqrt(1−M²)]≥0 on second branch).

As in prior trigonometric interpolation note, nonnegative u gives
 <u³,W0u³>≤4Σu⁶≤4Q(M),
 <u³,W0u>≤2√(w Q(M)).
Expand <u³,W0u>=4−(1/2)Σ_edges(u³v+uv³), each unoriented positive-coordinate edge counted once; hence Σ_edges(u³v+uv³)≥8−4√(wQ(M)). With C=Σ_edges u²v², Cauchy gives this sum ≤sqrt[C(8+2C)] because each vertex has degree8. Whenever w≤2.58 the lower bound positive, so
 C≥−2+sqrt[4+(8−4√(wQ(M)))²/2].
The exact same trigonometric quadratic interpolation U of previous note yields ∫U⁴≥(.75)^4+(.75)^3 C/4 and ∫|∇U|²≤π²w/4. Continuum sharp scalar Sobolev gives
 w≥(16/π)√(2/3) sqrt[(.75)^4+(.75)^3 C/4].
At w=2.58, M=.8256, Q=.7423920300419403, C≥.6525363544948326, right side ≥2.580974141911063>2.58. Since wQ(M) nondecreasing for w≤2.58, right lower bound decreases; strict contradiction for w<2.58. Thus exact universal w≥2.58, no native cap shrink or continuum limit. All sign/covariant inequalities remain previous ones.

## 3. Paired action improvement and actual three-group shell

Insert w*=2.58 into exact previously accepted paired chiral deficit D0(F)−F/sqrt3, all Ae,Be,Ao,Bo,c0,cW,cM native constants unchanged from D01-fixed-cap-paired-chiral-duality-action-floor-dec27.md. At F=3.49 deficit=.004561221913920388>0.004; monotonic positivity for smaller F (same old derivative upper bound, larger w only improves). If both pure-chiral compact residual ratios 26||Dψσ||²/H4σ≤.002, necessarily F>3.49. Actual Wilson action of same support+buffer > (1−f*²/48)F²/8 >1.52250. For each separate active hard limit group of the five-group template, true L4 zero→L2 upgrade, actual finite-action index0, choose fixed sufficiently large cutoffs of its two opposite chirality modes, obtain this bound. Same sequential compactness contradiction for THREE groups gives total actual strong action >3*1.52=4.56 in common charged buffer, after o(1) weak threshold. This is conditional fixed hard mass, separation, actual source roster/buffer, not per kernel multiplicity or geometric inactive group.

With original strong action .97 reserve, β_N~3x/π², rate b=.97*3*4.56/π²=1.3444915784603655; after o(x) entropy take b=1.342. For all THREE isolated one-line actual analytic local coupling groups with each nonzero first derivative (rank1 or higher), common-plane Karpushkin §6 of D01-multigroup-fractional-shell-and-complex-multiaffine-integrability-dec27.md gives uniform sublevel exponent α=.331<1/3. Choose local distinct rank1 kernel angular directions. Same original saturated polynomial density chart and source price (not independent products) and λ_min necessity as prior. Then b+2α=2.004>2, so original fractional first-inverse shell vanishes. This pays a genuine broader three-group conditional branch. Rank0 local group would give exponent<=1/4 and is not covered by this payment; actual multigroup chart coverage/full arbitrary noncompact exponential pair and regular Cobs also separate.

## 4. Exact arithmetic checker (JS, finite return sum)

let f=[1n]; for(let j=1;j<=64;j++)f.push(f.at(-1)*BigInt(j));
let den=8n**64n, num=0n;
for(let n=0;n<=32;n++){
 let C=0n;
 for(let a=0;a<=n;a++) for(let b=0;b<=n-a;b++) for(let c=0;c<=n-a-b;c++){
  let d=n-a-b-c,m=f[n]/(f[a]*f[b]*f[c]*f[d]); C+=m*m;
 }
 let count=f[2*n]/(f[n]*f[n])*C;
 num+=count*8n**BigInt(64-2*n);
}
if(!(num*1000000n < 4n*den*308320n)) throw Error("finite capacity sum");
if(!(308320/1e6+10/1024<.32)) throw Error("capacity tail");
let w=2.58,M=.32*w,Q=M**3+(1-M*M)**1.5,C=-2+Math.sqrt(4+(8-4*Math.sqrt(w*Q))**2/2),R=16/Math.PI*Math.sqrt(2/3)*Math.sqrt(.75**4+.25*.75**3*C);
if(!(R>w+.0009)) throw Error("Sobolev margin");
let ep=1/60,fstar=4*Math.asin(1/240),a=3*ep/2,m=18*ep+8*a+6*ep**2/8,c0=(1-m/2-Math.sqrt(1-m))/m**2,Ae=Math.sqrt(8/3)+fstar*(Math.sqrt(.75)+Math.sqrt(1.5))+Math.sqrt(6*ep**2/64),Be=fstar*Math.sqrt(36+9*ep)+a*Math.sqrt(8),Ao=Math.sqrt(6)+fstar*(Math.sqrt(3)+Math.sqrt(6)),Bo=fstar*Math.sqrt(144+36*ep),cW=1-a/2-fstar*(24+6*ep)/16,cM=5/16+fstar/32,F=3.49;
let D=cW*w-cM*fstar*Math.sqrt(6)*F-c0*((Ae*Math.sqrt(fstar*Math.sqrt(6)*F)+Be*Math.sqrt(w))**2+(Ao*Math.sqrt(fstar*Math.sqrt(6)*F)+Bo*Math.sqrt(w))**2)-F/Math.sqrt(3);
if(!(D>.004 && (1-fstar*fstar/48)*F*F/8>1.52 && .97*3*4.56/Math.PI**2>1.342 && 1.342+2*.331>2))throw Error("paired payment");
console.log({Gpartial:Number(num)/Number(den)/4,R,D});
Expected Gpartial=.3083199793617213, R=2.580974141911063, D=.004561221913920388. This finite checker confirms arithmetic, analytic proof above remains essential.
Independent 945 narrow ACCEPT exact BigInt capacity sum, p_{2n} tail, convex filling, edge expansion, Sobolev and paired deficit margins, three active index-zero disjoint groups, b1.342+2*.331=2.004; actual chart/source/coverage conditional.
Combined stronger FOUR-group corollary: same paid action1.52 each, total strong>6.08, b=.97*3*6.08/pi²=1.792655437947154, choose1.790 after o(x). In earlier Karpushkin common-plane §6, ANY rank composition up to all four rank0 quadratic implies m=k+n0<=8 and α=.12<1/8; b+2α=2.03>2. Thus four-group isolated-line conditional chart covers all mixtures of local nonzero first derivative and certified two-quadratic rank0 maps, not just at most one rank0. Three groups with rank0 remain not paid by this common-plane exponent.
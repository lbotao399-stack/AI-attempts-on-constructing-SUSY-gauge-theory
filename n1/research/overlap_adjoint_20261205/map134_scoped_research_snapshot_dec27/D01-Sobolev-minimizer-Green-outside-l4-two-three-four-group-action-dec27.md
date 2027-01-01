# Actual discrete Sobolev minimizer and Green ℓ4 outside bound: w≥2.75
Signed 947_breaking_scope Dec27. New exact stronger deterministic scalar inequality on Z⁴, retaining original admitted fixed cap and previous paired chiral constants. Conditional distinct active-group action payment now includes four groups without coarea, three with one rank0 quadratic, two with all first derivatives nonzero. Original moderate source and regular Cobs still separate. No score.

## 1. Sharper Green finite sum and ℓ4 tail

Notation W0,G,p_n from preceding point-capacity note. For j≥32, improve return estimate:
 p_{2j}(0)≤2 I(j)^4,
 I(j)=(2π)^−1∫_{−π}^π exp[−(j/2)(1−cos t)]dt
 ≤√[12/(11π)] j^−1/2 + exp(−11j/48) <.60 j^−1/2.
Indeed |t|≤1 gives 1−cos t≥(11/24)t² by alternating Taylor, outside gives >=11/24 by monotonic cos. sqrt(j) exp(−11j/48) decreasing j≥32, value <.004 at32, first constant <.590. Thus p_{2j}≤.2592/j². Exact n≤128 even sum gives G_256(0) between .309473 and .309474 where G_J=(1/4)Σ_{n=0}^J p_n. Tail G(0)−G_256(0)≤.2592/(4·128)=.00050625, hence G(0)<.31. For all x≠0, G(x)≤G(e1)=G(0)−1/4<.06 by lattice positive harmonic maximum outside origin and G(x)→0 (Riemann-Lebesgue for W0^−1∈L¹). At nearest neighbors equality by symmetry and W0 G=δ0.

Exact finite L² sum ||G_256||₂²=(1/16)Σ_{m,n=0}^{256}p_{m+n}(0)<.206260. Subtract G_256(0)² to get outside squared norm <.11050. Since G_256 positive and ≤G pointwise, its outside ℓ4 norm <(.06²*.11050)^(1/4)<.142. For n≥257, convolution Cauchy with m=floor(n/2) gives ||p_n||∞≤sqrt[p_{2m}(0)p_{2(n−m)}(0)]≤.2592/[m(n−m)]≤1.04/n². Since p_n probability, ||p_n||4≤||p_n||∞^(3/4). Thus ||G−G_256||4≤(1/4)(1.04)^(.75)Σ_{n≥257}n^-1.5≤1.03/32=.0321875. Total
 ||G 1_{x≠0}||4 <.142+.0321875<.175.
All constants explicit; no numerical tail extrapolation. G∈homogeneous energy completion X: Fourier W0^−1 energy G0 finite, approximate low momentum/truncate smooth Fourier then compact lattice cutoff; also G∈ℓ4 just proved.

## 2. Existence of low hypothetical Sobolev minimizer, exact contradiction

Let w_inf=inf <u,W0u>/||u||4² over compact nonnegative nonzero u (same over real/complex by scalar Kato). Prior exact w≥2.58 gives Hilbert homogeneous energy completion X→ℓ4 continuously. For any normalized u, ||u||4²=1, m=max_x u_x², previous nearest-neighbor Cauchy with Σu⁶≤m yields C≥−2+sqrt[4+(8−4√(wm))²/2] when w≤2.75. Previous trigonometric interpolation gives w≥(16/π)√(2/3) sqrt[(.75)^4+(.75)^3 C/4]. At w=2.75,m=.47, right lower bound=2.753084828152637>2.75, and is decreasing in wm on this range. Thus any normalized sequence with w≤2.75 has m>.47 (or m≥.47 eventually for sequence w→2.75 from above by strict margin and continuity).

Suppose w_inf≤2.75. Take compact minimizing sequence u_n≥0, normalized, translate a point with max u_n²≥.47 to origin for all large n. Weak compactness in X, continuous evaluation via Green capacity, subsequence weak u≠0, pointwise u_n→u, u≥0. Exact ℓ4 splitting (Brezis-Lieb, or elementary truncation using bounded ℓ4) gives 1=||u||4⁴+lim||u_n−u||4⁴. Hilbert energy weak splitting and minimal inequality in completion give w_inf≥w_inf[√A+√(1−A)] with A=||u||4⁴>0. Since w_inf>0, must A=1, hence u attains inf. This uses no continuum compactness or assumptions on actual gauge; only scalar integer lattice. Completion equality extends by definition and ℓ4 embedding. Nonnegative minimizer also minimizes over all real variations (taking absolute value never raises energy). Euler at normalized H4=1 gives W0u=w_inf u³ in weak X pairing (derivative energy2, quartic-root norm derivative2). Test by G_x∈X, using u³∈ℓ4/3 and G_x∈ℓ4, to obtain exact u_x=w_inf Σ_y G(x−y)u_y³.

At maximum m=u_0²≥.47 (pointwise capacities same), m≤G(0)w_inf<.31*2.75=.8525. Separate origin and apply Hölder with outside Green:
 √m≤w_inf G(0)m^1.5+w_inf ||G_out||4 (1−m²)^.75.
Consequently ||G_out||4≥sqrt(m)(1−.8525 m)/(2.75(1−m²)^.75). This function is strictly increasing for .47≤m≤.8525: its derivative sign after multiplying positive factors is 2m²−3*.8525 m+1, discriminant9*.8525²−8<0. At m=.47 value .18017051748817456>.175, contradiction with §1. Therefore w_inf>2.75; safe universal w≥2.75. Scalar Kato applies to actual compact covariant spinors with same Wener. No reliance on sharp unknown discrete continuum optimum.

## 3. Actual paired action and broader group payments

Insert w*=2.75 into exact prior accepted fixed-cap paired chiral deficit at F=3.72. D(3.72,w)=.004835497318755433>.004; both normalized residuals ≤.002 force F>3.72. Actual support Wilson S>(1−f*²/48)3.72²/8=1.7297899895254023, choose safe per active pair support action1.72. Same sequential compactness as previously accepted five/three group notes, using actual L4→L2 finite action and native relative index0 below total relevant budget, yields for k distinct active separated groups total strong >1.72 k (if assumed total below this bound then each limit index0, disjoint cutoffs contradict). Original charged-radius scalar spectator assigned strong action reserve .97 and actual β~3 x/π². Rates:
 k=2: b2=.97*3*3.44/pi²=1.0142655767332582, take1.012, common-plane Karpushkin m=k=2 for each nonzero local first derivative gives α=.495<.5, b+2α=2.002>2. No rank2 required if rank1 angular planes chosen distinct.
 k=3: b3=1.5213983650998872, take1.519; ≤1 rank0 certified quadratic local map gives m≤4, α=.245<.25, b+2α=2.009>2.
 k=4: b4=2.0285311534665165, take2.026, strong action alone pays original rare first-inverse shell; no local coarea needed. This removes even noncompact exponential and multi-line local-area issue on FOUR distinct active groups, though still actual active local mass, fixed separation threshold, support and native source rarity.
Original scalar marked support/charged radius and full actual finite multigroup resampling charts remain conditional for k2,k3. One group, two with rank0, three with ≥2 rank0, multiple lines in same actual group and regular Cobs not closed.

## 4. Exact finite checker

let J=256, f=[1n]; for(let i=1;i<=2*J;i++) f.push(f.at(-1)*BigInt(i));
let bin=(n,k)=>f[n]/(f[k]*f[n-k]),den=8n**512n, Gnum=0n,Lnum=0n;
for(let n=0;n<=J;n++){
 let C=0n;for(let j=0;j<=n;j++){let b=bin(n,j);C+=b*b*bin(2*j,j)*bin(2*(n-j),n-j);}
 // identity from grouping first two and last two directions, Vandermonde.
 let p=bin(2*n,n)*C*8n**BigInt(512-2*n);
 if(n<=J/2)Gnum+=p;
 let k=2*n,count=k<=J?k+1:2*J-k+1;
 Lnum+=BigInt(count)*p;
}
if(!(Gnum*1000000n>4n*den*309473n&&Gnum*1000000n<4n*den*309474n))throw Error("Green origin");
if(!(Lnum*1000000n<16n*den*206260n))throw Error("finite L2");
if(!(309474/1e6+.2592/(4*128)<.31 && .206260-.30947**2<.11050 && .06**2*.11050<.142**4 && 1.04**3<1.03**4 && .142+1.03/32<.175))throw Error("Green bounds");
let w=2.75,m=.47,C=-2+Math.sqrt(4+(8-4*Math.sqrt(w*m))**2/2),R=16/Math.PI*Math.sqrt(2/3)*Math.sqrt(.75**4+.25*.75**3*C),need=Math.sqrt(m)*(1-w*.31*m)/(w*(1-m*m)**.75);
if(!(R>w+.003 && need>.180 && 9*(w*.31)**2<8))throw Error("minimizer contradiction");
let ep=1/60,fstar=4*Math.asin(1/240),a=3*ep/2,h=18*ep+8*a+6*ep**2/8,c0=(1-h/2-Math.sqrt(1-h))/h**2,Ae=Math.sqrt(8/3)+fstar*(Math.sqrt(.75)+Math.sqrt(1.5))+Math.sqrt(6*ep**2/64),Be=fstar*Math.sqrt(36+9*ep)+a*Math.sqrt(8),Ao=Math.sqrt(6)+fstar*(Math.sqrt(3)+Math.sqrt(6)),Bo=fstar*Math.sqrt(144+36*ep),cW=1-a/2-fstar*(24+6*ep)/16,cM=5/16+fstar/32,F=3.72,D=cW*w-cM*fstar*Math.sqrt(6)*F-c0*((Ae*Math.sqrt(fstar*Math.sqrt(6)*F)+Be*Math.sqrt(w))**2+(Ao*Math.sqrt(fstar*Math.sqrt(6)*F)+Bo*Math.sqrt(w))**2)-F/Math.sqrt(3);
if(!(D>.004 && (1-fstar*fstar/48)*F*F/8>1.72 && .97*3*3.44/Math.PI**2>1.012 && .97*3*5.16/Math.PI**2>1.519 && .97*3*6.88/Math.PI**2>2.026))throw Error("paired action");
console.log({R,need,D});
## 5. Nearest-shell refinement: w≥2.88, three ANY rank composition
For p_n(x) compare targets 2e1 and e1+e2. Condition on number and positions of steps in first two coordinate directions. Their induced symmetric two-dimensional simple walk, under transform (x1+x2,x1−x2), consists of two independent one-dimensional ±1 walks (each of the four 2D cardinal steps gives distinct ±1 pair with equal probability). Thus conditional probability at (2,2) ≤that at (2,0), by unimodality of even-length one-dimensional walk probabilities (odd lengths both zero). Other two coordinate targets both zero; average over conditioning. Hence G(2e1)≤G(e1+e2). Exact harmonicity at e1 gives G(2e1)+6G(e1+e2)=8G(e1)−G(0)=7G(0)−2<.17. By positive harmonic maximum on |x|_1≥2 and G(x)→0, sup there ≤G(e1+e2)<.17/6. Finite Green outside ℓ4 bound sharpened (eight nearest and all remaining rows separately):
 ||G_256 1_{x≠0}||4^4 ≤8(.06)^4+(.17/6)^2*.11050,
 since original outside total L2 bound suffices after overcounting nearest. Fourth root=.11777250140724459. Add same .0321875 tail gives .14996000140724458<.150.
At w=2.88,m=.32 old scalar interpolation with Σu⁶≤m gives R=2.882900044239721>2.88, so hypothetical minimizing sequence has max m≥.32, attainment as §2. Euler Green inequality now requires ||G_out||4≥sqrt(m)(1−.8928m)/(2.88(1−m²)^.75), increasing for m≤.8928 since 9*.8928²<8. At m=.32 value .15214351673884305>.150, contradiction. Hence safe universal w≥2.88. Paired native deficit at F=3.90 is .0022544384775882165>.002, so both normalized residuals≤.001 force F>3.90 and actual support S>1.9012389973321602, take safe1.90 per distinct active pair. THREE separated active groups now have b=.97*3*5.70/pi²=1.6806144730754566, choose b=1.678. Common-plane §6 m=k+n0≤6 even ALL THREE rank0 certified quadratic maps, choose α=.163<1/6, b+2α=2.004>2. Thus conditional three-group chart now pays any mixture of nonzero first derivative and certified rank0 quadratic local area, not just one rank0. Two groups b≈1.1204 still need α>.439; two nonzero first derivatives work but any rank0 gives weaker common-plane exponent. Four already action alone. Binding proof note §2 independent 945 ACCEPT previous Green-tail/minimizer and rates, k=2 rank1 angular integral u^.5 log (same growth exponent), no multi-line/core or regular Cobs. This nearest-shell addendum pending independent re-audit.
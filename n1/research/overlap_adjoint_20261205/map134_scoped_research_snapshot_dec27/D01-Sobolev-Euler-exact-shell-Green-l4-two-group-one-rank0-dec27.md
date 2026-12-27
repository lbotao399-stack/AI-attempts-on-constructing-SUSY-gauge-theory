# Stronger discrete Sobolev from exact Euler identity and certified Green shells: w≥3.144
Signed 947_breaking_scope Dec27. This deterministic improvement pays TWO distinct isolated active groups with at most one certified rank0 quadratic local map. Original actual source/chart and regular Cobs remain separate. No grade.

## 1. Certified Green shell values and outside ℓ4 norm

Use all previously independently accepted Green notation, sharp return p_{2j}(.0)≤.2592/j² (j≥32), p_n sup≤1.04/n² (n≥257), G0<.31, G(e1)<.06. Compare fixed ℓ1 shell displacements: any nonnegative pair a≥b+2 can be balanced to (a−1,b+1) while preserving a+b. Condition on first two coordinate step positions/count in 4D walk, transform cardinal 2D steps to independent 1D ±1 pair. Target (a+b,a−b)→(a+b,a−b−2), same parity and unimodal probability increases; other coordinates fixed. By independent coordinate signs/permutations and repeated balancing, max at ℓ1 shell3 is G(1,1,1,0). Positive harmonic maximum and G(x)→0 imply same bound for all |x|1≥3.

Exact fixed-point finite probability calculation below at J=1024 bounds G_J(2,0,0,0)<.016400, G_J(1,1,0,0)<.025340, G_J(1,1,1,0)<.015380. Scalar p∞ tail ≤1.04/(4·1024)=.00025390625, hence entire Green values G20<.0167,G11<.0256,G111<.0157. The finite lower approximation error <4e−10 as explained below, no floating quadrature assumption.

For G_J=(1/4)Σ_{n=0}^J p_n, L² sum as previous. Bound its multiplicity count for even n=2j by 2j+1 for all j; exact partial j≤256 (same old BigInt count) gives <.216070 after /16. Remaining j=257..1024 bounded by .2592/16 Σ(2j+1)/j²≤.2592/16(2 log4+1/256)<.2592/16(2·1.387+1/256). Thus total ||G_1024||₂²<.261073 and outside subtract G_1024(0)^2≥.30947² (already G_256 origin>.309473) gives <.1654. Split exact outer ℓ4 shells: shell1 count8, shell2 axial8 and two-axis24, remainder max G111. Hence
 ||G_1024 1_{x≠0}||4^4 ≤8*.06⁴+8*.0167⁴+24*.0256⁴+.0157²*.1654
with fourth root .11164737149402665<.1117. Same Minkowski tail to infinity ≤1.03/(2√1024)=1.03/64=.01609375. Therefore ||G_out||4<.12779375<.128. This improves prior .150 without changing origin capacity; exact count and tail are independent of physical regulator.

## 2. Exact Euler improvement and minimizer contradiction at w≤3.144

Suppose scalar homogeneous Sobolev inf w_inf≤3.144. Prior generic Cauchy/interpolation forces max m>.10 on any sequence with w≤3.144: RHS at w=3.144,m=.10 is 3.1773987050559125, strict and continuous, so translates retain nonzero pointwise mass even if approaching from above. Same earlier Hilbert energy / ℓ4 Brezis-Lieb splitting gives nonnegative normalized minimizer and weak Euler W0u=w_inf u³ (independently accepted argument).

Now exploit Euler rather than generic Cauchy: <u³,W0u>=w_inf Σu⁶≤w_inf m. Thus edge A=Σ_edges(u³v+uv³)≥8−2wm and C=Σ_edges u²v²≥−2+sqrt(4+(8−2wm)²/2) on w≤3.144,m≤.31w. Exact trigonometric interpolation quartic ∫U⁴=<n,∏ Pμ n>, n=u², Fourier Pμ=.75+.25 cos pμ in [.5,1]. Since ∏Pμ≥ΣPμ−3=.25Σ cos pμ (1−product≤sum(1−Pμ)), Parseval gives ∫U⁴≥C/4. Combined sharp continuum Sobolev and original energy bound π²w/4 gives w≥(16/π)√(2/3)√(C/4). At w=3.144,m=.418, this RHS=3.1482304196849524>3.144; monotonic wm yields m>.418.

Original Euler Green point estimate now requires
 ||G_out||4 ≥ f(m)=sqrt(m)(1−c m)/(3.144(1−m²)^.75), c=.31*3.144=.97464, with .418<m≤c.
Derivative sign same quadratic 1+2m²−3cm; roots m±=(3c±sqrt(9c²−8))/4. Thus minimum on this interval occurs at left endpoint or m+ (if endpoint beyond m+, function increasing). m+∈(.91626,.91628), lower f(m+)≥sqrt(.91626)(1−c*.91628)/(3.144(1−.91626²)^.75)=.1284384131203856>.128. Also f(.418)>.14. Contradiction. Thus safe universal w≥3.144. This applies to compact actual covariant spinor by scalar Kato, no continuum convergence or gauge cap shrink.

## 3. Native paired action and both-group payment with one rank0

Use unchanged prior fixed-cap paired chiral inequality. w*=3.144,F=4.26 gives D=.0007667059467686421>.0007; both compact residual ratios ≤.0003 force F>4.26 and actual support Wilson S>2.2684368723198625, choose safe2.268. Same sequential active-group compactness and L4→L2 index0 pairs yields total strong>4.536 for two separated active groups (the contradiction total is below index threshold). Actual normalized source strong-action reserve rate b=.97*3*4.536/pi²=1.3374153069947845; choose b=1.335 after o(x). Karpushkin common-plane proof gives m=k+n0≤3 for TWO isolated local lines with at most ONE certified rank0 quadratic map and other nonzero first derivative; α=.333<1/3 yields b+2α=2.001>2. This is a rigorous stronger conditional class, bypassing previous delicate maximal offdiagonal pivot scale. Two both rank0 yields m=4, exponent<.25, not sufficient here. Three any rank class already paid by w2.88; four action alone by w2.75. One group, noncompact unresolved exponential with no local area, multiple lines within same group, actual finite multigroup coupling chart and original source weighting, regular Cobs separate.

## 4. Certified finite arithmetic

Fixed-point Pascal with Q=2^60, row recurrence floor((left+right)/2) gives lower approximation to exact probability scaled by Q, error ≤n/Q per entry at row n by induction. Conditional two-axis walk factorization expresses p_n(x) as sum over k=0..n of five binomial probabilities: outer choose k, then four independent 1D variables conditional group step counts. Product of numbers in [0,1] decreases under lower approximations, error ≤sum of component errors≤5n/Q. Thus G_J lower sum error ≤5/(4Q)Σ_{n≤J}n(n+1)=5 J(J+1)(J+2)/(12Q)<4e−10. Exact BigInt products, no additional rounding. Executable JS:

let J=1024,B=60n,Q=1n<<B,rows=[[Q]];
for(let n=1;n<=J;n++){let old=rows[n-1],r=Array(n+1);for(let k=0;k<=n;k++)r[k]=((old[k]||0n)+(old[k-1]||0n))>>1n;rows.push(r);}
function one(n,x){let a=n+x;return a%2===0&&a>=0&&a<=2*n?rows[n][a/2]:0n;}
function p(n,x){let s=0n;for(let k=0;k<=n;k++){let a=one(k,x[0]+x[1]),b=one(k,x[0]-x[1]),c=one(n-k,x[2]+x[3]),d=one(n-k,x[2]-x[3]);if(a&&b&&c&&d)s+=rows[n][k]*a*b*c*d;}return s;}
let den=4n*Q**5n,err=5n*BigInt(J*(J+1)*(J+2)/3)*Q**4n;
for(let [x,cap] of [[[2,0,0,0],16400],[[1,1,0,0],25340],[[1,1,1,0],15380]]){let s=0n;for(let n=0;n<=J;n++)s+=p(n,x);if(!((s+err)*1000000n<den*BigInt(cap)))throw Error("shell bound");}
let J0=256,f=[1n];for(let i=1;i<=2*J0;i++)f.push(f.at(-1)*BigInt(i));let bin=(n,k)=>f[n]/f[k]/f[n-k],den0=8n**512n,Lnum=0n;
for(let n=0;n<=J0;n++){let C=0n;for(let j=0;j<=n;j++){let b=bin(n,j);C+=b*b*bin(2*j,j)*bin(2*(n-j),n-j);}let pn=bin(2*n,n)*C*8n**BigInt(512-2*n);Lnum+=BigInt(2*n+1)*pn;}
if(!(Lnum*1000000n<16n*den0*216070n))throw Error("L2 partial");
if(!(.21607+.2592/16*(2*1.387+1/256)-.30947**2<.1654))throw Error("L2 outside");
if(!((8*.06**4+8*.0167**4+24*.0256**4+.0157**2*.1654)**.25+1.03/64<.128))throw Error("outside Green");
let w=3.144,m=.418,C=-2+Math.sqrt(4+(8-2*w*m)**2/2),R=16/Math.PI*Math.sqrt(2/3)*Math.sqrt(C/4),c=.31*w,mp=(3*c+Math.sqrt(9*c*c-8))/4,lower=Math.sqrt(.91626)*(1-c*.91628)/(w*(1-.91626**2)**.75);
if(!(R>3.148 && mp>.91626 && mp<.91628 && lower>.1284 && Math.sqrt(m)*(1-c*m)/(w*(1-m*m)**.75)>.14))throw Error("Euler minimizer");
let ep=1/60,fstar=4*Math.asin(1/240),a=3*ep/2,h=18*ep+8*a+6*ep**2/8,c0=(1-h/2-Math.sqrt(1-h))/h**2,Ae=Math.sqrt(8/3)+fstar*(Math.sqrt(.75)+Math.sqrt(1.5))+Math.sqrt(6*ep**2/64),Be=fstar*Math.sqrt(36+9*ep)+a*Math.sqrt(8),Ao=Math.sqrt(6)+fstar*(Math.sqrt(3)+Math.sqrt(6)),Bo=fstar*Math.sqrt(144+36*ep),cW=1-a/2-fstar*(24+6*ep)/16,cM=5/16+fstar/32,F=4.26,D=cW*w-cM*fstar*Math.sqrt(6)*F-c0*((Ae*Math.sqrt(fstar*Math.sqrt(6)*F)+Be*Math.sqrt(w))**2+(Ao*Math.sqrt(fstar*Math.sqrt(6)*F)+Bo*Math.sqrt(w))**2)-F/Math.sqrt(3);
if(!(D>.0007&&(1-fstar*fstar/48)*F*F/8>2.268&&.97*3*4.536/Math.PI**2>1.335&&1.335+2*.333>2))throw Error("paired shell");
Expected exact fixed point finite shell approximate values .016392600522452172,.02533079820315365,.01536948606228794. Finite L2 partial .21606894812882038. Arithmetic margins explicit; actual proof above.
Independent 945 narrow ACCEPT exact fixed-point Green shell arithmetic, minimizer/Parseval Euler, m+ interval, paired F4.26 and two-group ≤one rank0 conditional source rate. Stronger aggregate correction: latest paid2.268 per active pair gives THREE distinct active groups total strong>6.804, and b3=.97*3*6.804/pi²=2.006122960492177>2, choose2.004 after o(x). Hence THREE OR MORE distinct active groups are paid by action alone, no local area/rank/isolated-line required (each active group need only SOME true ℓ2 chiral zero, and actual action budget below6.804 implies index0/opposite partner; disjoint cutoff pair argument as old five-group). This supersedes prior three certified-rank coarea payment. Still not multiply by same-group kernel rank; actual support and native strong mark roster conditions retained. Only one/two active group branches require coarea or new action refinement.
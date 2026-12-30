# Actual nonzero half-power in a strictly local Wilson plaquette (fixed 8^4 AP graph)

December 27, 2026. Research-only. Same positive finite SU2 adjoint half-overlap, all-axis AP, periodic links, trivial center background, smooth fixed collar W, even V, literal Wilson mass parameter 1, stripped action S=Σ_p(1−Tr U_p/2), β=4/g². Inputs overlap_np_fixed_volume_toron_logarithm_audit_dec26.md and overlap_np_toron_mellin_half_power_audit_dec26.md. New result: on equal fixed extent N=8, the vacuum partition's half-index1 coefficient a1^Z is strictly negative, hence a strictly local plaquette expectation has a nonzero β^-3/2/logβ correction. This does not establish continuum behavior or Q-action κ.

## 1. Exact central normal reduction in log-Coulomb coordinates

Replace the previous based-holonomy central chart by a smooth equivalent local gauge slice. Work near identity links (center cocycle transports other enhanced points, preserving action, Pf and collar). Let A_µ(x)=log U_µ(x) in small Lie algebra chart. Use based gauge g_x=exp α_x, α_base=0, and solve δ log(U^g)=0, with δ the ordinary discrete divergence into mean-zero site Lie algebra. At identity, derivative with respect to α is the graph Laplacian up to sign; restriction from based α to mean-zero target is bijective since constants are its only kernel on connected periodic graph. IFT gives a unique smooth small based gauge solution. The slice δA=0 is a linear log-coordinate space. Its map to tree gauge by tree fixing and the above solution are local inverse diffeomorphisms. Thus the previously exact tree-gauge integral locally equals integration over this slice with smooth positive Haar gauge Jacobian; no residual common conjugation divided out.

Decompose divergence-free log coordinates into constant mean A_µ=h_µ/N and divergence-free zero-mean z. Each constant configuration, whether or not its holonomies commute, is invariant under translations. The derivative of the Wilson action at any such configuration is a site-constant linear functional in each direction. Hence it vanishes against every zero-mean variation z. Normal Hessian at identity is positive on divergence-free zero-mean variables by discrete curl kernel modulo gauge. Uniform strict convexity in z in a small chart gives unique critical z_*(h)=0 identically. Therefore the exact reduced central action in this chart is just the Wilson action of constant links. In h=iσ·vector convention the trace of a constant SU2 plaquette commutator gives per plane

  S_p=2 sin²(|h_μ|/N) sin²(|h_ν|/N)|n_μ×n_ν|².

Writing S_*(rω)=r⁴(P4(ω)+r²P6(ω)+…), with e1=Σ|h|² and e2=Σ|hμ×hν|²,

  P4=c e2,   c=2V/N⁴,
  P6=−(c/(3N²)) T,   T=Σ_{μ<ν}(|hμ|²+|hν|²)|hμ×hν|².       (1)

P5=0 exactly. Commuting valley and angular Hessian comparability unchanged, so the Mellin analysis applies to this chart. We explicitly avoid an unproved effective sextic normal-minimizer correction by using this zero-mean coordinate choice.

## 2. Vacuum quadratic amplitude along commuting constant h

After exact normal Morse step and Gaussian integration, leading central amplitude c_0(h)>0 is actual smooth density times the determinant factor of the z Hessian; symmetry of commuting global color rotations, individual lattice axis reflections, permutations (equal extents) and translations implies its linear part zero and quadratic jet α e1. Cutoffs can be chosen invariant and equal one near h=0. These symmetries preserve log-Coulomb slice (divergence of oriented log links transforms as site scalar), and the constant mean/zero-mean decomposition; base-fixing does not affect residual global color rotations. We can therefore compute α from h=(θ e3,0,0,0) in the vector convention, a commuting flat.

Here is the exact leading Gaussian density as function of commuting h near identity, up to h-independent positive constants. Use full link left-Maurer coordinates y=δU U^-1 on the slice/gauge map. At constant links the differential of exp from δA is L_A=(e^{ad A}−1)/(ad A), spin independent. Decompose Fourier color shifts; adjoint weights shift momenta by 0,±2θ/N in the first direction. Based gauge parameters α_base=0 are equivalent by a constant linear coordinate change to mean-zero Fourier modes and a compensating constant chosen to enforce the base condition. At constant links, the latter affects only p=0 tangent; the full h columns already span p=0 link tangent, so the product measure Jacobian is block triangular and this compensation contributes no h-dependent factor.

For each p≠0 and color eigenmode, the infinitesimal gauge vector has components v_µ=1−exp i(p_µ+θ_µ), with norm |v|. Linearized plaquette curl on y is exterior product by v (up to unitary phases which preserve norm), so quadratic action on y modulo span(v) is (1/2)|v|²||y_⊥||². If L z gives any complementary complement of this gauge vector, let C⊥ denote its projection onto v⊥. The full tangent Jacobian of gauge vector and three normal columns is |v| |det C⊥|, independently of their components parallel to v. The normal Gaussian integration contributes const |v|^-3 |det C⊥|^-1. Their product is |v|^-2=(hat p_shift²)^-1 where hat p²=2Σ(1−cos p). This is ordinary finite-dimensional change of variables plus Gaussian determinant; no choice of Faddeev-Popov sign/branch is needed. In real Fourier variables conjugate modes pair; the total real determinant is exactly the product over all complex momenta and color weights with their conjugates, hence logarithm −Σ_{p≠0,color}log hat p_shift². The gauge generator is nonzero for every p≠0 on a sufficiently small h neighborhood, so this is smooth. The retained p=0 harmonic columns give the factor ∏µ det L_{hµ/N}, times fixed N-volume scalings. For SU2 adjoint ad eigen 0,±2ia with a=|hµ|/N this is ∏µ (sin a/a)². Its log contributes −e1/(3N²) quadratically. No residual stabilizer factor is introduced.

The exact positive Pf contributes log[(R+B)/(2R)] per spin/color momentum block, since D has eigenvalues d±=(1+(B±i|sin p|)/R)/2 each double, det D=((R+B)/(2R))², fixed Pf positive square root of complete determinant. Here R=sqrt(B²+Σ sin²p), B=−1+Σ(1−cos p). Fermion momenta are AP and shifted by the same adjoint holonomy weights; no p=0 singularity nearby. Collar W is constant on flat configurations. Thus, defining

  f(p)=log((R+B)/(2R)),    b(p)=log(2Σ(1−cos p)),
  P={2πk/N:k∈Z_N^4}, AP={2π(k+1/2)/N:k∈Z_N^4},

the Gaussian leading vacuum amplitude along this one holonomy obeys (constant term subtracted)

  log(c_0(θ)/c_0(0))
    = log((sin(θ/N)/(θ/N))²)
      +Σ_{p∈AP}[f(p+2θe1/N)+f(p−2θe1/N)−2f(p)]
      −Σ_{p∈P,p≠0}[b(p+2θe1/N)+b(p−2θe1/N)−2b(p)].

Neutral color unchanged. The first bracket is one p=0 color-Haar product for this direction, rather than V factors (all p≠0 log Jacobian factors were already canceled against normal Gaussian determinants). Expanding θ² yields exactly

  α/c00 = (−1/3+4 Δ_N)/N²,   c00=c_0(0)>0,
  Δ_N=Σ_AP ∂_1² f(p)−Σ_{P,p≠0} ∂_1² b(p).               (2)

This is an actual finite sum, including gauge geometry, normal determinant and Pf dependence. No assumed Pf cancellation or continuum β function.

## 3. Mellin residue and its sign from an O(4) angular integral

At s*=7/2 the central r-pole is simple, so the half-index1 vacuum coefficient per center equals

  a1^center = Γ(s*)/4 FP ∫_{S^11} P4^-s*
                    [α e1 − s* c00 P6/P4] dω.           (3)

Here e1=1 on unit sphere. This follows by r² Taylor subtraction of c_0(rω) Q(r,ω)^−s; lower terms c01=P5=0. Near L the identical meromorphic residue is defined using angular Morse coordinates, and equivalently angular analytic continuation from Re s<3. P6 vanishes with its angular gradient on commuting L, so P6/P4 bounded and has smooth angular blowup expansion; at s*=7/2 the angular t Mellin has no pole. Multiplication by Γ and residue sign gives +Γ/4: radial denominator 14−4s has residue −1/4, and shifting contour right subtracts residues. Normal m≥1 and regular-flat integer powers do not contribute to a1.

Because P4=c e2 invariant under all real orthogonal changes of the four column labels, the integral of T can replace it by its O(4) average. Let G=H^T H for H the 3×4 color-vector matrix, eigenvalues λ1,λ2,λ3,0 and elementary symmetric e1,e2,e3. Then

  T= trG Σ_i G_ii² − Σ_i G_ii(G²)_ii.

For a uniformly random unit vector n∈S³, E[(n^T G n)(n^T F n)]=[trG trF+2tr(GF)]/[4(4+2)] by the elementary fourth sphere moment. Summing over four rows gives

  T_bar=[(trG)^3+trG trG²−2trG³]/6=(2/3)e1 e2−e3.

The average is legitimate on Re s<3 by absolute integration, hence also for the analytic continuation at s*. Thus (3) becomes

  a1^center = Γ(7/2)/4 [ (α+7 c00/(9N²)) I0 − (7 c00/(6N²)) I1 ],
  I0=FP∫_{S^11} P4^-7/2 dω,
  I1=∫_{S^11} P4^-7/2 (e3/e2) dω.                      (4)

I0<0 by the previously independently proved homogeneous trace-insertion half coefficient (overlap_np_toron_mellin_half_power_audit_dec26.md): its radial residue with amplitude r² is exactly Γ(7/2)I0/4, and the ordered squared-singular integral has strict negative finite deficit after subtracting regular linear divergence. I1 is genuinely absolutely convergent and strictly positive: near rank1, λ2,λ3=O(t²), λ1∼1, so e3/e2=O(t²) while P4∼t² and angular normal dimension6 gives t^5 t^-7 t²=t^0. On full rank open set e3/e2>0. Consequently sufficient condition for strict negative a1 is α/c00+7/(9N²)≥0, equivalently Δ_N≥−1/9. This condition is now decidable by finite free-mode sums.

## 4. Certified N=8 sign using exact radical interval arithmetic

For N=8, momenta are multiples of π/8, periodic even multiples, AP odd. Values of sin/cos obtained from exact nested square roots, then enclosed by integer fixed-point intervals at scale L=10^32. Every operation rounds outward with signed floor/ceiling; square root uses integer floor sqrt of endpoint×L, upper increment if nonsquare. Sum over all 8^4=4096 AP modes and 4095 nonzero periodic. These are not floating approximations to a cancellation. With s1=sin p1, c1=cos p1, B'=s1, B''=c1, K=B²+Σ sin² p,

  K'=2B s1+2s1 c1,
  K''=2s1²+2B c1+2(c1²−s1²),
  R'=K'/(2R), R''=K''/(2R)−K'^2/(4R³),
  f''=(R''+c1)/(R+B)−[(R'+s1)/(R+B)]²−R''/R+(R'/R)²,
  b''=2c1/hat p²−4s1²/(hat p²)².

Exact integer endpoints (divide each by 10^32):

  Σ_AP f'' ∈ [-761997812491833351715410252023088,
                -761997812491833351715410251941376]/10^32,
  Σ_P≠0 b'' ∈ [-805438543366188403150523393856513,
                 -805438543366188403150523393846889]/10^32,
  Δ_8 ∈ [43440730874355051435113141823801,
           43440730874355051435113141915137]/10^32.

Thus 0.43<Δ_8<0.44, stronger than −1/9. Equation (2) gives α/c00+7/(9N²)=(4Δ_N+4/9)/N²>0. Both terms in (4) strictly negative. Center cocycle preserves all integrands and local measure so 16 equal-sign contributions add; even without equivalence each has same transported proof. Therefore the actual vacuum partition coefficient a1^Z<0 on the fixed 8^4 graph.

Reproducible independent integer interval script (JavaScript BigInt):

```javascript
const L=10n**32n;
const fl=(a,b)=>{if(b<0n){a=-a;b=-b}let q=a/b;return a<0n&&a%b!==0n?q-1n:q};
const ce=(a,b)=>-fl(-a,b);
const I=n=>[BigInt(n)*L,BigInt(n)*L];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]], sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(c.reduce((x,y)=>x<y?x:y),L),ce(c.reduce((x,y)=>x>y?x:y),L)]};
const div=(a,b)=>{if(b[0]<=0n&&b[1]>=0n)throw Error("zero");let q=[],u=[];for(let x of a)for(let y of b){q.push(fl(x*L,y));u.push(ce(x*L,y))}return [q.reduce((x,y)=>x<y?x:y),u.reduce((x,y)=>x>y?x:y)]};
const sq=a=>{let a0=a[0]*a[0],a1=a[1]*a[1],m=a[0]<=0n&&a[1]>=0n?0n:a0<a1?a0:a1,M=a0>a1?a0:a1;return [fl(m,L),ce(M,L)]};
function isq(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const sqrt=a=>{if(a[0]<0n)throw Error("negative sqrt");let l=isq(a[0]*L),u=isq(a[1]*L);return [l,u*u===a[1]*L?u:u+1n]};
let q=sqrt(I(2)), c1=div(sqrt(add(I(2),q)),I(2)), c2=div(q,I(2)), c3=div(sqrt(sub(I(2),q)),I(2));
let table=[I(1),c1,c2,c3,I(0),neg(c3),neg(c2),neg(c1),I(-1),neg(c1),neg(c2),neg(c3),I(0),c3,c2,c1];
const cs=m=>table[((m%16)+16)%16], sn=m=>cs(4-m);
function fpp(ms){
  let ss=ms.map(sn),cc=ms.map(cs),B=I(-1),sumsq=I(0);
  for(let j=0;j<4;j++){B=add(B,sub(I(1),cc[j]));sumsq=add(sumsq,sq(ss[j]))}
  let B1=ss[0],B2=cc[0],A=add(sq(B),sumsq),
      A1=mul(I(2),add(mul(B,B1),mul(ss[0],cc[0]))),
      A2=mul(I(2),add(add(sq(B1),mul(B,B2)),sub(sq(cc[0]),sq(ss[0])))),
      R=sqrt(A),R1=div(A1,mul(I(2),R)),
      R2=sub(div(A2,mul(I(2),R)),div(sq(A1),mul(I(4),mul(A,R)))),T=add(R,B);
  return add(sub(sub(div(add(R2,B2),T),sq(div(add(R1,B1),T))),div(R2,R)),sq(div(R1,R)));
}
function bpp(ms){let P=I(0);for(let m of ms)P=add(P,mul(I(2),sub(I(1),cs(m))));return sub(div(mul(I(2),cs(ms[0])),P),div(mul(I(4),sq(sn(ms[0]))),sq(P)))}
let F=I(0),B=I(0);
for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++)for(let d=0;d<8;d++){
  F=add(F,fpp([a,b,c,d].map(k=>2*k+1)));
  if(a+b+c+d!==0)B=add(B,bpp([a,b,c,d].map(k=>2*k)));
}
let D=sub(F,B);if(!(100n*D[0]>43n*L && 100n*D[1]<44n*L))throw Error("certificate failed");
```

## 5. Strictly local plaquette consequence via exact β derivative

At fixed graph Z(β)=∫W Pf e^-βS, W,Pf independent of β, so S expectation exactly −∂β log Z. The Mellin proof allows termwise β derivative by multiplying integrand by s (or applying derivative before contour shift, preserving Gamma decay); this avoids differentiating an unsupported asymptotic o-term. Write

  Z=β^-p [D_0(β)+a1^Z β^-1/2+O(β^-1 logβ)],
  D_0(β)=b0 logβ+a0^Z,  b0>0, p=(9V−3)/2.

Then

  β <S> = p−b0/D_0 + a1^Z β^-1/2 [1/(2D_0)+b0/D_0²]+O(β^-1)

with the stated bounded higher log orders after division. Thus

  lim_{β→∞} β^1/2 logβ [β<S>−(p−b0/(b0 logβ+a0^Z))]
       =a1^Z/(2b0)<0.

On equal extents all 6V oriented-increasing elementary plaquettes have same mean by translation and coordinate symmetry of gauge + all-axis AP Majorana measure. For one strictly local plaquette s_p=1−Tr U_p/2,

  lim β^3/2 logβ [ <s_p> − (p−b0/(b0 logβ+a0^Z))/(6Vβ) ]
       =a1^Z/(12V b0)<0.                               (5)

This is an actual nonzero odd bare-g correction (β^-3/2/logβ ~ g³/log(1/g)) to a strictly local gauge invariant observable, after subtracting the entire exact leading rational logarithmic term. Its leading g² portion, inverse logs and odd next power are fixed-volume results with N=8, not an ordinary loop power series. No transfer to N→∞ or to physical normalized κ; the local observable is gauge curvature plaquette rather than a SUSY Ward source. It nevertheless provides an exact counterexample to a blanket assumption that all local finite-volume observables have only integer powers of g² or that center/hypercubic symmetry kills every half-power. The protected centered neutral ratio from the previous note has additional Fierz cancellations, so this result does not establish its later half coefficient.

Derivative remainder detail for §5: the normal Gaussian Taylor remainder differentiated in β gains |y|² and hence extra β^-1 in its uniform bound. Differentiating the remaining e^-βS_* factor gives S_* e^-βS_*≤C β^-1 e^-(β/2)S_*, preserving the toron O(β^-3 logβ) bound with extra β^-1. For each finitely many Mellin terms, β differentiation multiplies by s and changes β^-s to β^-s-1; Gamma decay still permits contour shift. This supplies the differentiated Poincaré remainder used in the exact mean-plaquette expansion, not a formal differentiation of an arbitrary o-term.


Independent same-family mathematical audit: accepted log-Coulomb local slice, exact constant-link stationarity, cancellation of nonzero-mode gauge Jacobian against projected normal Gaussian determinant, retained p=0 exp determinant, Pf multiplicities, O(4) sextic average and negative finite-part sign. Exact BigInt check independently replayed, additionally independent Python mpmath differentiation of finite sums gives Delta_8=0.4344073087435505143511314186930598705326 within certified interval. Research only pending different-family review.

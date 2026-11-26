# Fully assembled cubic endpoint: transverse two-mode fixture

This tests the actual improved split b b insertion, with every
clover, complementary average and split-link variation present.
It extracts the cubic gauge derivative H of E2=D0 O2+D1 O1+D2 O0;
only one internal gauge polarization at two momenta is contracted.
The other polarizations, loop momenta and Wick families are not
included.

On 4^3 x 6, in units pi/2, take q=(1,0,1,0), K=(1,0,0,0).
The three integer-start gauge waves have momenta q,-q,K and
directions 2,2,3. The effective Q tangent has momentum -K and
spin row m=(0,0,1,i), with gluino color 2. In the branch spin
frame this is the contraction with xi=s_0 and spectator spinor
d^T=C D_W(p)s_2=(-1,-2,0,i)^T, where p=(1,0,0,1) is the
fermion momentum and (-2,0,0,-1) the Q parameter momentum. The
alternate row m=(1,i,0,0) instead uses -C D_W(p)s_1. The
projected tangent uses the periodic product of the two thermal
signs. The free spectator gauge leg is F13(-K).

For the split path (+2,+2), the ordered cubic derivatives with
colors (112;2,121;2,211;2) are (1/2,-1/8,-3/8), the same as
on the (+2) path for this fixture. Summing (9u+3v+3w)/2 gives
3/2; the external gauge-curvature contraction is -i/2 and the
internal gauge propagator is 1/4. Each of the two modes q and
-q gives the same color trace: exchanging the internal two
gauge slots exchanges v and w. Including the loop volume factor
1/384 and stripping common external Fourier factors gives
-i/1024 for the pair. Both gauge propagators in this fixture
are transverse along their specified polarization. For the
alternate row, the straight result is (0,29/4,-29/4), so its
color trace vanishes despite nonzero Taylor coefficients.
The bent (+1,+3) path is nonzero and shows why the split path
cannot be ignored in this bare sum.

## Sparse derivative replay

Use squarefree tags for the three gauge inputs and a fourth
tag for the Q tangent. On a signed link, put the start-site
gauge seeds into the exponential with the link orientation;
the tangent adds the two endpoint terms in their original
order. Multiply masks only if disjoint. The coefficient of
each mask is stored times the factorial of its gauge degree
and the product therefore includes the corresponding binomial.
Four powers of the coupling before dividing by two from the
canonical curvatures select the order-g^2 response. Expanding
the compact path and differentiating includes the log-coordinate
D2 term without having to separately implement it. The base
quaternion generator e_a=2T_a requires one power of 1/2 per
seed, and the physical color pairing -2 tr multiplies the
scalar quaternion by -4. Each curvature numerator has weight
1/(8*32). The script applies all those factors and checks
straight and bent paths with exact equality on these small
Gaussian-integer inputs; it does not evaluate a general mode
with non-Gaussian phases. Run the code below with Node.js.

```js
// Squarefree gauge tags (bits 0..2), Q tag (bit 3); complex quaternions.
// Coefficients are multiplied by (number of gauge tags)!.
const dims=[4,4,4,6], mod=(x,n)=>((x%n)+n)%n;
const count=m=>(m&1)+((m>>1)&1)+((m>>2)&1);
const fac=[1,1,2,6], N=16;
const empty=()=>Array(N).fill(null);
const iq=[[1,0],[0,1],[-1,0],[0,-1]];
const ph=(k,x)=>iq[mod(k.reduce((v,n,i)=>v+n*x[i],0),4)];
const qval=(c,r,i)=>{const a=new Float64Array(8);a[2*c]=r;a[2*c+1]=i;return a};
const qm=(p,q,s,out)=>{
 for(let a=0;a<4;a++)for(let b=0;b<4;b++){
  const [ar,ai,br,bi]=[p[2*a],p[2*a+1],q[2*b],q[2*b+1]];
  if(!(ar||ai)||!(br||bi))continue;
  const h=a^b,t=(a&&b&&(a===b||b!==a%3+1))?-s:s;
  out[2*h]+=t*(ar*br-ai*bi);out[2*h+1]+=t*(ar*bi+ai*br);
 }
};
const add=(a,b,s=1,phase=0)=>{
 for(let m=0;m<N;m++)if(b[m]){
  const c=a[m]??(a[m]=new Float64Array(8));
  for(let j=0;j<8;j+=2){
   c[j]+=s*b[m][j+(phase?1:0)]*(phase?-1:1);
   c[j+1]+=s*b[m][j+(phase?0:1)];
  }
 }
 return a;
};
const pm=(a,b)=>{
 const out=empty();
 for(let m=0;m<N;m++)if(a[m])for(let n=0;n<N;n++)if(b[n]&&!(m&n)){
  const s=fac[count(m|n)]/(fac[count(m)]*fac[count(n)]);
  qm(a[m],b[n],s,out[m|n]??(out[m|n]=new Float64Array(8)));
 }
 return out;
};
const one=()=>{const p=empty();p[0]=qval(0,1,0);return p};
const step=(x,d)=>x.map((v,j)=>j===Math.abs(d)-1?v+Math.sign(d):v);
const canon=x=>x.map((v,i)=>mod(v,dims[i]));
const reverse=p=>p.slice().reverse().map(d=>-d);
const end=(x,p)=>p.reduce(step,x);
const wave=(k,x)=>ph(k,x);
const roots=(a,b)=>[[a,b,-a,-b],[b,-a,-b,a],[-a,-b,a,b],[-b,a,b,-a]];
const supports=(c,d)=>[ [c,d],[d,c] ].flatMap(([a,b])=>
 [[[],2],[[a],1],[[-a],1]].flatMap(([p,u])=>
 [[[],2],[[b],1],[[-b],1]].map(([q,v])=>[[...p,...q],u*v])));
function endpoint(gauges,spin,p,start=[0,0,0,0]){
 const links=new Map(), paths=new Map();
 const spinK=gauges[2].k.map(v=>-v);
 const M=(x,d)=>{
  const [r,i]=wave(spinK,x), [a,b]=spin.m[d-1];
  const m=empty(); m[8]=qval(spin.c,r*a-i*b,r*b+i*a);return m;
 };
 function link(x,d){
  const key=canon(x).join(",")+":"+d;
  if(links.has(key))return links.get(key);
  const y=step(x,d), mu=Math.abs(d), s=Math.sign(d), origin=s>0?x:y;
  const a=empty();
  for(let j=0;j<3;j++){
   const g=gauges[j];
   if(g.mu===mu){const [r,i]=wave(g.k,origin);a[1<<j]=qval(g.c,s*r,s*i);}
  }
  const a2=pm(a,a), a3=pm(a2,a);
  const L=add(add(add(one(),a),a2,1/2),a3,1/6);
  const E=add(add(empty(),L),pm(M(x,mu),L),s);
  add(E,pm(L,M(y,mu)),s);
  links.set(key,E); return E;
 }
 function path(x,p){
  const key=canon(x).join(",")+":"+p;
  if(paths.has(key))return paths.get(key);
  let out=one();
  for(const d of p){out=pm(out,link(x,d));x=step(x,d);}
  paths.set(key,out);return out;
 }
 function b(x){
  const B=empty();
  for(const [a,b,r,i] of [[1,3,1,0],[1,4,1,1],[2,3,1,1],[2,4,-1,0]]){
   const [c,d]=[1,2,3,4].filter(e=>e!==a&&e!==b);
   for(const [u,w] of supports(c,d))for(const f of roots(a,b)){
    add(B,path(x,[...u,...f,...reverse(u)]),r*w,i);
    add(B,path(x,[...u,...reverse(f),...reverse(u)]),-r*w,i);
   }
  }
  return B;
 }
 const y=end(start,p), f=pm(pm(pm(b(start),path(start,p)),b(y)),path(y,reverse(p)))[15];
 // Quaternion trace times -2, Q tangent 1/2, four generator factors 1/2,
 // two curvature denominators 256, and undo degree-three mask factorial.
 return [0,1].map(j=>-f[j]/(524288*6));
}
const q=[1,0,1,0], K=[1,0,0,0];
const m3=[[0,0],[0,0],[1,0],[0,1]], m1=[[1,0],[0,1],[0,0],[0,0]];
const H=(m,path,k=q,mu=2)=>[[1,1,2],[1,2,1],[2,1,1]].map(([a,b,c])=>
 endpoint([{k,mu,c:a},{k:k.map(v=>-v),mu,c:b},{k:K,mu:3,c}],{m,c:2},path));
const approx=(a,b,msg)=>{if(a!==b)throw Error(msg+" "+a+" != "+b)};
const verify=(a,b)=>a.flat().forEach((x,j)=>approx(x,b.flat()[j],"vertex"));
verify(H(m3,[2,2]),[[1/2,0],[-1/8,0],[-3/8,0]]);
verify(H(m3,[2]),H(m3,[2,2]));
verify(H(m1,[2,2]),[[0,0],[29/4,0],[-29/4,0]]);
verify(H(m1,[1,3]),[[-1/4,-1/4],[-1/2,1/4],[3/4,0]]);
verify(H(m1,[3,1]),H(m1,[1,3]).map(([x,y])=>[x,-y]));
const trace=rows=>[0,1].map(j=>(9*rows[0][j]+3*rows[1][j]+3*rows[2][j])/2);
const t=trace(H(m3,[2,2])), t2=trace(H(m3,[2,2],q.map(v=>-v)));
const pair=[(t[1]+t2[1])/(8*384),-(t[0]+t2[0])/(8*384)];
verify(pair,[0,-1/1024]);

```

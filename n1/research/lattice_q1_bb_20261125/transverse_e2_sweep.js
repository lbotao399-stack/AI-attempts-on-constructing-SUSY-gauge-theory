// Ring Z[i][z], z=exp(i*pi/6), z^2=1+i*z. Four entries per mask.
const masks=16, mod=(x,n)=>((x%n)+n)%n;
const make=()=>new Float64Array(64), one=()=>{const x=make();x[0]=1;return x};
const add=(a,b,s=1,imag=false)=>{
 if(!imag){for(let j=0;j<64;j++)a[j]+=s*b[j];return a;}
 for(let j=0;j<64;j+=2){a[j]-=s*b[j+1];a[j+1]+=s*b[j];}return a;
};
const rot=([a,b,c,d])=>[c,d,a-d,b+c];
const phase=[[1,0,0,0]];
for(let j=1;j<12;j++)phase.push(rot(phase[j-1]));
const fac=[1,1,2,6], deg=m=>((m&1)+((m>>1)&1)+((m>>2)&1));
const dot=(x,y)=>x.reduce((v,t,j)=>v+t*y[j],0);
const ox=[0,0,0,0], rev=p=>p.slice().reverse().map(d=>-d);
const step=(x,d)=>x.map((v,j)=>j===Math.abs(d)-1?v+Math.sign(d):v);
const roots=(a,b)=>[[a,b,-a,-b],[b,-a,-b,a],[-a,-b,a,b],[-b,a,b,-a]];
const strides=a=>[[[],2],[[a],1],[[-a],1]];

function setup(q,mu,col,spin,p=[2,2]){
 const K=[3,0,0,0], waves=[q,q.map(x=>-x),K,K.map(x=>-x)];
 const pol=[mu,mu,3], colors=Array(masks).fill(0), mom=[];
 for(let m=0;m<masks;m++){
  let x=ox.slice();
  for(let j=0;j<4;j++)if(m&(1<<j)){colors[m]^=col[j];x=x.map((v,i)=>v+waves[j][i]);}
  mom.push(x);
 }
 const plan=[];
 for(let m=0;m<masks;m++)for(let n=0;n<masks;n++)if(!(m&n)){
  const a=colors[m], b=colors[n], sign=(a&&b&&(a===b||b!==a%3+1))?-1:1;
  plan.push([4*m,4*n,4*(m|n),sign*fac[deg(m|n)]/(fac[deg(m)]*fac[deg(n)])]);
 }
 function put(out,j,s,a,b,c,d,e,f,g,h){
  const er=c*g-d*h, ei=c*h+d*g;
  out[j]+=s*(a*e-b*f+er);out[j+1]+=s*(a*f+b*e+ei);
  out[j+2]+=s*(a*g-b*h+c*e-d*f-ei);
  out[j+3]+=s*(a*h+b*g+c*f+d*e+er);
 }
 function mul(A,B){
  const out=make();
  for(const [i,j,k,s] of plan){
   const a=A[i], b=A[i+1], c=A[i+2], d=A[i+3];
   if(!(a||b||c||d))continue;
   const e=B[j], f=B[j+1], g=B[j+2], h=B[j+3];
   if(e||f||g||h)put(out,k,s,a,b,c,d,e,f,g,h);
  }
  return out;
 }
 function trans(A,x){
  const out=make();
  for(let m=0;m<masks;m++){
   const j=4*m, a=A[j], b=A[j+1], c=A[j+2], d=A[j+3];
   if(a||b||c||d)put(out,j,1,a,b,c,d,...phase[mod(dot(mom[m],x),12)]);
  }
  return out;
 }
 const basis=(mask,x,amp=1,imag=false)=>{
  const r=make(),v=phase[mod(dot(mom[mask],x),12)],j=4*mask;
  for(let i=0;i<4;i+=2){r[j+i]=amp*(imag?-v[i+1]:v[i]);r[j+i+1]=amp*(imag?v[i]:v[i+1]);}
  return r;
 };
 const cache=new Map();
 function link(d){
  const s=Math.sign(d), v=Math.abs(d), y=step(ox,d), a=make();
  for(let j=0;j<3;j++)if(pol[j]===v)add(a,basis(1<<j,s>0?ox:y,s));
  const a2=mul(a,a), a3=mul(a2,a);
  // All entries in a2/a3 are multiples of the respective integer factorials.
  for(let j=0;j<64;j++){
   if(a2[j]%2||a3[j]%6)throw Error("exponential factorial");
   a2[j]/=2;a3[j]/=6;
  }
  const L=add(add(add(one(),a),a2),a3), out=add(make(),L);
  const offset=v-spin;
  if(offset===0||offset===1){
   add(out,mul(basis(8,ox,1,offset===1),L),s);
   add(out,mul(L,basis(8,y,1,offset===1)),s);
  }
  return out;
 }
 for(const d of [1,-1,2,-2,3,-3,4,-4])cache.set(d,link(d));
 const pc=new Map();
 function path(p){
  const key=p.join(",");if(pc.has(key))return pc.get(key);
  let out=one(), x=ox;
  for(const d of p){out=mul(out,trans(cache.get(d),x));x=step(x,d);}
  pc.set(key,out);return out;
 }
 const B=make();
 for(const [a,b,r,im] of [[1,3,1,0],[1,4,1,1],[2,3,1,1],[2,4,-1,0]]){
  const F=make();
  for(const o of roots(a,b)){add(F,path(o));add(F,path(rev(o)),-1);}
  const [c,d]=[1,2,3,4].filter(j=>j!==a&&j!==b);
  for(const [e,f] of [[c,d],[d,c]])for(const [s,u] of strides(e))for(const [t,v] of strides(f)){
   const P=[...s,...t], y=P.reduce(step,ox);
   add(B,mul(mul(path(P),trans(F,y)),trans(path(rev(P)),y)),r*u*v,im);
  }
 }
 const y=p.reduce(step,ox);
 const out=mul(mul(mul(B,path(p)),trans(B,y)),trans(path(rev(p)),y)).slice(60);
 if(colors[15]!==0||!out.every(Number.isSafeInteger))throw Error("scalar or integer invariant");
 return out;
}

const check=(a,b)=>{if(a.toString()!==b.toString())throw Error(a+" != "+b)};
check(setup([3,0,3,0],2,[1,1,2,2],3),[-1572864,0,0,0]);
check(setup([3,0,3,0],2,[1,2,1,2],3),[393216,0,0,0]);
check(setup([3,0,3,0],2,[2,1,1,2],3),[1179648,0,0,0]);
check(setup([3,0,3,0],2,[1,1,2,2],1,[1,3]),[786432,786432,0,0]);
const cs=[2,0,-2,0], ct=[2,1,-1,-2,-1,1], rng=[0,1,2,3];
function sweep(spin){
 const accum=Array.from({length:4},()=>[0n,0n,0n,0n]);let count=0;
 for(const a of rng)for(const b of rng)for(const c of rng)for(let t=0;t<6;t++){
  const d=8-cs[a]-cs[b]-cs[c]-ct[t];if(!d)continue;count++;
  const q=[3*a,3*b,3*c,2*t];
  for(let mu=1;mu<=4;mu++){
   // w(q) = v(-q) for the diagonal gauge propagator.
   const u=setup(q,mu,[1,1,2,2],spin),v=setup(q,mu,[1,2,1,2],spin);
   if(720720%d)throw Error("unexpected denominator");
   for(let j=0;j<4;j++)accum[mu-1][j]+=(9n*BigInt(u[j])+6n*BigInt(v[j]))*BigInt(720720/d);
  }
 }
 if(count!==383)throw Error("mode count");
 return accum;
}
const raw=sweep(3);
check(raw,[[45828248961024n,0n,0n,0n],[32938773184512n,0n,0n,0n],
 [384482304589824n,0n,0n,0n],[-392204228493312n,0n,0n,0n]]);
const zero=sweep(1);
check(zero,Array.from({length:4},()=>[0n,0n,0n,0n]));
const denom=4n*524288n*6n*384n*720720n;
if(raw.reduce((v,r)=>v+r[0],0n)*105431040n!==2150917n*denom)
  throw Error("exact family total");

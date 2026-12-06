// Q8 exact tests: subspace decomposition and high-spin contraction hold for any unitary reps.
// Finite Q8 exercises the ordered factors and does not substitute for SU(2) Fourier inversion.
const n=6,N=1<<n, q=Array.from({length:8},(_,a)=>Array.from({length:4},(_,j)=>j===a%4?(a<4?1n:-1n):0n));
const add=(a,b)=>a.map((v,k)=>v+b[k]), times=(a,k)=>a.map(v=>v*k), zero=()=>[0n,0n,0n,0n], norm=a=>a.reduce((s,x)=>s+x*x,0n);
const mul=(a,b)=>[
a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const pop=x=>{let k=0;while(x){x&=x-1;k++}return k}, B=(i,j)=>(i>>j)&1;
let checks=0; const ck=b=>{if(!b)throw Error("check "+checks); checks++;};
for(let s=0;s<32;s++){
 const G=1+4+8+16+32, m=pop(G);
 const p=Array.from({length:n},(_,i)=>[1n+BigInt((s+3*i)%6),1n+BigInt((2*s+4*i)%7)]),
       z=p.map(a=>a[0]+a[1]), d=z.reduce((a,b)=>a*b,1n);
 const r=p.map((_,i)=>[q[(i+2*s)%8],q[(3*i+s+1)%8]]), mom=p.map((w,i)=>add(times(r[i][0],w[0]),times(r[i][1],w[1])));
 const pts=Array.from({length:N},(_,i)=>({i,w:p.reduce((a,b,j)=>a*b[B(i,j)],1n),v:r.reduce((a,b,j)=>mul(a,b[B(i,j)]),q[0]),h:BigInt((3*i*i+2*s*i+(i^s))%79)*d}));
 const proj=(a,j)=>a.map((_,i)=>{const u=p[j][0]*a[i&~(1<<j)]+p[j][1]*a[i|(1<<j)];ck(u%z[j]===0n);return u/z[j]});
 const ft=fun=>pts.reduce((acc,o)=>add(acc,times(o.v,o.w*fun(o.i))),zero());
 const dot=(a,b)=>pts.reduce((v,o)=>v+o.w*a[o.i]*b[o.i],0n);
 const parts=new Map();for(let a=G;;a=(a-1)&G){
  let f=pts.map(o=>o.h);
  for(let j=0;j<n;j++)if(B(G,j)){let g=proj(f,j); f=B(a,j)?f.map((v,i)=>v-g[i]):g;}
  parts.set(a,f);if(!a)break;
 }
 for(let k=0;k<=2;k++){
 const pairs=[...parts].filter(([a])=>pop(a)<=k), low=pts.map(({i})=>pairs.reduce((s,[,f])=>s+f[i],0n));
 const lowMass=dot(low,low), energy=pairs.reduce((r,[,f])=>r+dot(f,f),0n);
 ck(lowMass===energy);
 let sum=zero();
 for(const [A,u] of pairs)for(const [B0,v] of pairs){
 const F=ft(i=>u[i]*v[i]), free=G&~(A|B0);
 let F0=zero(),freeDen=1n,muNum=1n;
 for(let j=0;j<n;j++)if(B(free,j)){freeDen*=z[j]; muNum*=norm(mom[j]);}
 for(const {i} of pts)if(!(i&free)){
   const w=p.reduce((a,b,j)=>B(free,j)?a:a*b[B(i,j)],1n);
   const quat=r.reduce((a,b,j)=>mul(a,B(free,j)?mom[j]:b[B(i,j)]),q[0]);
   F0=add(F0,times(quat,w*u[i]*v[i]));
 }
 F.forEach((z,j)=>ck(z===F0[j]));
 ck(norm(F)*freeDen**2n<=dot(u,u)*dot(v,v)*muNum);
 sum=add(sum,F);
 }
 const F=ft(i=>low[i]**2n);F.forEach((z,j)=>ck(z===sum[j]));
 let num=0n,den=1n;
 for(let j=0;j<n;j++)if(B(G,j)&&norm(mom[j])*den>num*z[j]**2n){num=norm(mom[j]);den=z[j]**2n;}
 const e=BigInt(m-2*k);
 ck(norm(F)*den**e<=BigInt(pairs.length)**2n*lowMass*lowMass*num**e);
 }
}
for(let m=8;m<=400;m++)for(let k=0;k<=Math.floor(m/16);k++)ck(4*(m-2*(m-2*k))<=-3*m);
console.log(checks+" exact checks (ordered high-frequency support contraction and tail margin)");

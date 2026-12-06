// Exact integer replay. Noncommuting Q8 quaternion reps, noncentral product reference.
// The numerical theorem is checked against a rational upper bound for its low-degree term.
const Q=Array.from({length:8},(_,a)=>Array.from({length:4},(_,j)=>j===a%4?(a<4?1n:-1n):0n));
const M=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const norm=a=>a.reduce((s,b)=>s+b*b,0n), zero=()=>[0n,0n,0n,0n];
let count=0;const ck=b=>{if(!b)throw Error("check "+count);count++};
ck(M(Q[1],Q[2])[3]===1n);ck(M(Q[2],Q[1])[3]===-1n);
for(let seed=0;seed<16;seed++) {
 const p=Array.from({length:3},(_,i)=>Q.map((_,j)=>BigInt(1+(seed*3+i*7+j*3+j*j+i*j)%11)));
 const S=p.map(a=>a.reduce((s,e)=>s+e,0n)), D=S.reduce((a,b)=>a*b,1n), pts=[];
 for(let x=0;x<8;x++)for(let y=0;y<8;y++)for(let z=0;z<8;z++){
 const t=[x,y,z],w=t.reduce((a,g,i)=>a*p[i][g],1n), h=BigInt((3*x*y+2*y*z+seed*x*z+x+y+z)%19);
 pts.push({t,w,h,q:M(M(Q[x],Q[y]),Q[z])});
 }
 const size=m=>(m&1)+((m>>1)&1)+((m>>2)&1);
 const kernel=Array.from({length:8},()=>new Map());
 const key=(t,m)=>t.map((a,i)=>m>>i&1?a:0).join(",");
 for(let m=0;m<8;m++){
  let dm=S.reduce((a,s,i)=>m>>i&1?a*s:a,1n);
  for(const {t,w,h} of pts){const k=key(t,m);kernel[m].set(k,(kernel[m].get(k)??0n)+w/t.reduce((a,g,i)=>m>>i&1?a*p[i][g]:a,1n)*h*dm);}
 }
 // Each conditional mean is stored with a common denominator D.
 const parts=pts.map(({t,w,h,q})=>{
 const a=Array.from({length:8},(_,m)=>{let v=0n;for(let l=m;;l=(l-1)&m){v+=(size(m^l)%2?-1n:1n)*kernel[l].get(key(t,l));if(!l)break;}return v;});
 ck(a.reduce((v,x)=>v+x,0n)===D*h);return{t,w,a,h:h*D,q};});
 for(let m=0;m<8;m++)for(let l=0;l<m;l++) ck(parts.reduce((s,{w,a})=>s+w*a[m]*a[l],0n)===0n);
 const q2=p.map(w=>norm(w.reduce((a,b,j)=>a.map((v,i)=>v+b*Q[j][i]),zero())));
 // Squared exponential bound for damped norm: exact product (1−3s²/64).
 const cnum=S.reduce((a,s,i)=>a*(61n*s*s+3n*q2[i]),1n), cden=64n**3n*D*D;
 const ft=(fn)=>parts.reduce((a,o)=>{const w=o.w*fn(o);return a.map((v,i)=>v+w*o.q[i]);},zero());
 const energy=fn=>parts.reduce((a,o)=>a+o.w*fn(o)**2n,0n);
 for(let k=0;k<=3;k++){
 const low=o=>o.a.reduce((s,a,m)=>size(m)<=k?s+a:s,0n), U=energy(low);
 ck(cden*norm(ft(o=>low(o)**2n)) <= 16n**BigInt(k)*cnum*U*U);
 const hi=o=>o.h-low(o), V=energy(hi), F=energy(o=>o.h);
 ck(U+V===F);
 ck(norm(ft(o=>low(o)*hi(o)))<=U*V);
 ck(norm(ft(o=>hi(o)**2n))<=V*V);
 }
}
console.log(count+" exact checks (noncommuting Q8, ANOVA projections, rational squared bounds)");

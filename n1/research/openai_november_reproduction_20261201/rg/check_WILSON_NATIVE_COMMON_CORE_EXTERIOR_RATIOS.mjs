// Exact checks for common-core trimmed Pfaffian, source pair derivative,
// and normalized exterior comparison. Synthetic exact matrices only.
const mk=(n,F)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>F(i,j)));
const abs=x=>x<0n?-x:x, max=a=>a.reduce((p,q)=>p>q?p:q,0n);
const norm=A=>max(A.map(r=>r.map(abs).reduce((a,b)=>a+b,0n)));
const sum=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
const del=(A,B)=>A.map((r,i)=>r.map((x,j)=>x-B[i][j]));
const pf=A=>{if(!A.length)return 1n;let p=0n;for(let j=1;j<A.length;j++)if(A[0][j]!==0n)p+=(j%2?1n:-1n)*A[0][j]*pf(A.slice(1).filter((r,i)=>i!==j-1).map(r=>r.slice(1).filter((_,i)=>i!==j-1)));return p;};
const trim=(pairs,d)=>pairs.slice(0,Math.max(0,pairs.length-d/2)).reduce((a,b)=>a*b,1n);
const border=(A,u,v)=>mk(A.length+2,(i,j)=>i<A.length&&j<A.length?A[i][j]:i>=A.length&&j>=A.length?0n:i<A.length?(j===A.length?u[i]:v[i]):-(i===A.length?u[j]:v[j]));
const wedge=(u,v)=>mk(u.length,(i,j)=>u[i]*v[j]-v[i]*u[j]);
let checks=0, zeros=0, sharp=0;
const ck=(ok,what)=>{checks++;if(!ok)throw Error(what)};
for(let seed=0;seed<72;seed++){
 const d=2+2*(seed%3), n=8, N=d+n;
 const pairs=Array.from({length:n/2},(_,i)=>BigInt(Math.max(0,8-3*i+((seed+7*i)%5)-2))).sort((a,b)=>a>b?-1:a<b?1:0);
 const K=mk(n,(i,j)=>i^j?((i^j)===1?BigInt(i%2?-1:1)*pairs[i>>1]:0n):0n);
 let A=mk(N,(i,j)=>i<n&&j<n?K[i][j]:i===j?0n:BigInt(((27*Math.min(i,j)+19*Math.max(i,j)+7*seed)%9)-4)*BigInt(i<j?1:-1));
 const uu=Array.from({length:N},(_,i)=>i>=n?BigInt((i+seed)%3-1):0n), vv=Array.from({length:N},(_,i)=>BigInt((2*i+seed)%5-2));
 const W=wedge(uu,vv), B=sum(A,W), x=pf(A), y=pf(B), Z=border(A,uu,vv), L=max([norm(A),norm(B),norm(Z),1n]), pp=trim(pairs,d);
 ck(abs(x)<=L**BigInt(d)*pp,'trimmed Pf bound');
 ck(abs(y)<=L**BigInt(d)*pp,'modified trimmed Pf bound');
 ck(pf(Z)===x-y,'exact bordered wedge derivative');
 ck(abs(y-x)<=L**BigInt(d+1)*trim(pairs,d+2),'local extra border bound');
 if(pairs.filter(x=>x===0n).length*2>d){zeros++;ck(!x&&!y,'true zero core stratum');}
 if(seed%4===0){
  const t=9n,m=4,N=m+2;const D=mk(N,(i,j)=>i===0&&j===1?2n:i===1&&j===0?-2n:i===2&&j===4||i===3&&j===5?t:i===4&&j===2||i===5&&j===3?-t:0n);
  ck(abs(pf(D))===t*t*2n,'exact saturation');sharp++;
 }
}
// Test the normalization formulas with integer Haar-weighted discrete rows.
for(let q=0;q<200;q++){
 const e=Array.from({length:6},(_,i)=>{const w0=1+((i+7*q)%15),w1=1+((3*i+q)%19);return [[1,2,3].map(j=>(((i+j*q+2*j)%19)-9)*w0),[1,2,3].map(j=>(((7*i+5*j+3*j*q)%19)-9)*w1)]});
 const a=r=>r.reduce((s,x)=>s+Math.abs(x),0), A0=e.map(r=>a(r[0])),A1=e.map(r=>a(r[1]));
 const Z0=A0.reduce((a,b)=>a+b),Z1=A1.reduce((a,b)=>a+b), D=e.reduce((s,r)=>s+a(r[0].map((x,i)=>x-r[1][i])),0);
 const I=[0,1].map(j=>[0,1,2].map(k=>e.reduce((s,r)=>s+r[j][k],0)));
 ck(Math.abs(Z0-Z1)<=D,'partition bound');
 ck(A0.map((x,i)=>Math.abs(x*Z1-A1[i]*Z0)).reduce((a,b)=>a+b,0)<=2*Z1*D,'total variation bound');
 ck(a(I[0].map((v,i)=>v*Z1-I[1][i]*Z0))<=2*Z1*D,'signed normalized row bound');
}

let actualBallChecks=0;
const cb=(c,msg)=>{actualBallChecks++;if(!c)throw Error(msg)};
for(let seed=0;seed<160;seed++){
 const n=39, r=1+seed%9, d=2*r+1,id=i=>(i+n)%n;
 const z=Array.from({length:n},(_,i)=>(i*i+3*i+seed)%7<2?0:((i*i+13*i*seed+7*seed)%101)+1);
 const T=z.reduce((a,b)=>a+b,0);
 const B=z.map((v,i)=>Array.from({length:d},(_,k)=>z[id(i+k-r)]).reduce((a,b)=>a+b,0));
 cb(B.reduce((a,b)=>a+b,0)===d*T,'actual-reference ball stationarity');
 cb(B.reduce((a,b,i)=>a+(z[i]?b:0),0)<=d*T,'absolute tilted expectation at zero strata');
 for(let k=2;k<=12;k++){
  const bad=z.reduce((a,v,i)=>a+(B[i]>k*d*v?v:0),0);
  cb(k*bad<=T,'actual tilted Markov threshold');
 }
}
// Exact one-coordinate polynomial norming on [-1,1] via the finite Gram.
// Power-basis degree three is enough to independently replay the structural step.
function gcd(a,b){a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t}return a}
function qq(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
const qa=(x,y)=>qq(x[0]*y[1]+x[1]*y[0],x[1]*y[1]), qm=(x,y)=>qq(x[0]*y[0],x[1]*y[1]), qneg=x=>[-x[0],x[1]], qd=(x,y)=>qm(x,qq(y[1],y[0]));
const qe=(x,y)=>x[0]===y[0]&&x[1]===y[1], zq=qq(0);
const g0=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>(i+j)%2?zq:qq(1,i+j+1)));
const g=g0.map((r,i)=>[...r,...Array.from({length:4},(_,j)=>qq(i===j?1:0))]);
for(let i=0;i<4;i++){
 const p=g[i][i];g[i]=g[i].map(x=>qd(x,p));
 for(let j=0;j<4;j++)if(j!==i){const k=g[j][i];g[j]=g[j].map((v,h)=>qa(v,qneg(qm(g[i][h],k))))}
}
const dot=(x,y)=>x.reduce((a,v,j)=>qa(a,qm(v,y[j])),zq);
for(let seed=0;seed<99;seed++){
 const P=Array.from({length:4},(_,i)=>qq((13*seed+7*i)%37-18,31+3*i));
 const v=g0.map(r=>dot(r,P)), A=g.map(r=>dot(r.slice(4),v));
 for(let j=0;j<4;j++)cb(qe(P[j],A[j]),'actual rescaled Gram recovery');
}


let shellChecks=0;
function cs(x,msg){shellChecks++;if(!x)throw Error(msg)}
const qp=(a,n)=>{let b=qq(1);for(let j=0;j<n;j++)b=qm(b,a);return b};
for(let p=0;p<=6;p++)for(let j=0;j<=p;j++)for(let z=-19;z<=19;z++){
 const v=qq(z,16),v2=qm(v,v),den=qa(qq(1),v2),q0=qd(qa(qq(1),qneg(v2)),den),q1=qd(qm(qq(2),v),den);
 const lhs=qm(qp(q0,p-j),qp(q1,j));
 const rhs=qd(qm(qp(qa(qq(1),qneg(v2)),p-j),qp(qm(qq(2),v),j)),qp(den,p));
 cs(qe(lhs,rhs),'cleared quaternion degree 2D');
 cs(qe(qa(qm(q0,q0),qm(q1,q1)),qq(1)),'stereographic unit norm');
 const chord2=qm(qq(2),qa(qq(1),qneg(q0))),sin2=qm(q1,q1);
 cs(qa(chord2,qneg(sin2))[0]>=0n,'Wilson angular derivative bound');
}
// Finite Gibbs analog of exact-L1 translation: one shifted collar is measured
// against the same absolute physical weight, not a separately tilted profile.
for(let seed=0;seed<70;seed++){
 const n=31,step=1+seed%7,a=Array.from({length:n},(_,i)=>(i*i+15*i*seed+7*seed)%113-56);
 const l=d=>a.reduce((s,v,i)=>s+Math.abs(v-a[(i+d)%n]),0);
 cs(l(step)<=step*l(1),'Haar-preserving shifted-path L1 telescoping');
}


let actualPathChecks=0;
{
 const L=6,V=L**4,ax=[0,1,2,3],xs=n=>ax.map(j=>(n/L**j|0)%L), id=x=>x.reduce((a,b,j)=>a+b*L**j,0);
 const sh=(n,i,k=1)=>id(xs(n).map((x,j)=>i===j?(x+k)%L:x));
 const inc=Array.from({length:4*V},()=>new Set);
 for(let n=0;n<V;n++)for(const i of ax)for(const j of ax)if(i<j){
  const p=16*n+4*i+j;
  for(const e of [4*n+i,4*sh(n,i)+j,4*sh(n,j)+i,4*n+j])inc[e].add(p);
 }
 for(let n=0;n<V;n++)for(const i of ax)for(const k of [0,1]){
  const fi=4*sh(n,i,k)+i, so=4*sh(n,i,2)+i;
  if(inc[fi].size!==6||inc[so].size!==6||[...inc[fi]].some(p=>inc[so].has(p)))throw Error('claimed free and solved private collinear incidence');
  actualPathChecks++;
 }
}

console.log({checks,actualPathChecks,shellChecks,actualBallChecks,zeros,sharp,scope:'synthetic rational core/zero/normalization cases; not physical Ward sign'});


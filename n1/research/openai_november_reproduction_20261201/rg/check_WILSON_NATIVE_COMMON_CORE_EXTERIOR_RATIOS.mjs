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
console.log({checks,zeros,sharp,scope:'synthetic rational core/zero/normalization cases; not physical Ward sign'});


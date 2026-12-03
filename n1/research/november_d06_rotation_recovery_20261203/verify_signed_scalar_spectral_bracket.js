"use strict";
const ck=(p,m)=>{if(!p)throw Error(m)};
const M=(a,b,c,d)=>[BigInt(a),BigInt(b),BigInt(c),BigInt(d)], zero=M(0,0,0,0), I=M(1,0,0,1);
const add=(a,b)=>a.map((v,j)=>v+b[j]), sc=(a,t)=>a.map(x=>x*t), mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]],tr=a=>a[0]+a[3];
const jet=(A,B,C,f)=>{let q=[I,zero,zero];for(const x of f){const v=[A,sc(B,x),sc(C,x*x)];q=[mul(q[0],v[0]),add(mul(q[0],v[1]),mul(q[1],v[0])),add(add(mul(q[0],v[2]),mul(q[1],v[1])),mul(q[2],v[0]))]}return q.map(tr)};
const H=q=>2n*q[2]*q[0]-q[1]*q[1];
let state=1n;const rng=n=>{state=(1103515245n*state+12345n)%2147483648n;return state%BigInt(n)}, rnd=()=>rng(11)-5n;
let site=0,block=0,chain=0,geom=0,mono=0,moment=0;
for(let z=0;z<450;z++){
 const N=[2,4,6,8,12][Number(rng(5))],A=M(1n+rng(5),0,0,1n+rng(5)),b=rnd(),c=rnd(),B=M(rnd(),b,b,rnd()),D=M(rnd(),c,c,rnd()),C=add(D,sc(B,1n+rng(3)));
 const f=Array.from({length:N},rnd),ones=Array(N).fill(1n),sig=ones.map((_,j)=>j%2?-1n:1n),q=jet(A,B,C,f),q0=jet(A,B,C,ones),qc=jet(A,B,C,sig),norm=f.reduce((s,x)=>s+x*x,0n),Q=H(q);
 ck(q[0]===q0[0]&&q[0]===qc[0],"common denominator");
 ck(BigInt(N)*Q<=norm*H(q0)&&BigInt(N)*Q>=norm*H(qc),"site real/imag chessboard Hessian");
 ck(BigInt(N)*q[1]===f.reduce((s,x)=>s+x,0n)*q0[1],"first derivative equality");site++;
 const qD=jet(A,B,D,f),qD0=jet(A,B,D,ones);
 ck(BigInt(N)*(H(q)-H(qD))===norm*(H(q0)-H(qD0)),"contact chain cancels in Fourier extrema");chain++;
 for(let l=1;l<=N/2;l++)if(N%l===0&&(N/l)%2===0){
  let m=N/l,up=0n,down=0n;
  for(let j=0;j<m;j++){
   const cell=f.slice(j*l,(j+1)*l),plus=[],minus=[];
   for(let i=0;i<m;i++){const v=i%2?cell.slice().reverse():cell;plus.push(...v);minus.push(...v.map(x=>i%2?-x:x))}
   up+=H(jet(A,B,C,plus));down+=H(jet(A,B,C,minus));
  }
  ck(down<=BigInt(m)*Q&&BigInt(m)*Q<=up,"reflected block spectral bracket");block++;
 }
}
for(let n=2;n<=24;n+=2)for(let a=1n;a<=8n;a++)for(let b=a+1n;b<=10n;b++){
 let N=BigInt(n),g=Array.from({length:n},(_,d)=>a**BigInt(d)*b**(N-BigInt(d))+a**(N-BigInt(d))*b**BigInt(d));
 for(let d=0;d<n;d++){let v=(a*a+b*b)*g[d]-a*b*(g[(d+1)%n]+g[(d+n-1)%n]);ck(v===(d===0?(b**N-a**N)*(b*b-a*a):0n),"cyclic geometric Fourier identity");geom++}
 let s=(b-a)**2n;
 for(let j=0n;j<=4n;j++){ck(s+a*b*j<s+a*b*(j+1n),"Stieltjes denominator monotonic");mono++}
}
function perm(a){if(!a.length)return [[]];let R=[];for(let i=0;i<a.length;i++)for(const q of perm(a.slice(0,i).concat(a.slice(i+1))))R.push([a[i],...q]);return R}
const P=perm([0,1,2,3]),orbits=[[1,0,0,0],[2,1,0,0],[2,2,1,0],[1,1,1,1]].map(a=>{let s=new Map();for(const p of P)for(let mask=0;mask<16;mask++){let h=p.map((i,j)=>BigInt(a[i])*(mask>>j&1?-1n:1n));s.set(h.join(","),h)}return [...s.values()]});
for(let t=0;t<220;t++){
 const w=orbits.map(rnd),p=Array.from({length:4},rnd),p2=p.reduce((s,x)=>s+x*x,0n);let J=Array(16).fill(0n),R=0n,sum=0n,B=0n;
 for(let i=0;i<orbits.length;i++)for(const h of orbits[i]){
  let d=p.reduce((s,x,j)=>s+x*h[j],0n),h2=h.reduce((s,x)=>s+x*x,0n),u=w[i]<0n?-w[i]:w[i];
  for(let j=0;j<4;j++)for(let k=0;k<4;k++)J[j*4+k]+=w[i]*h[j]*h[k];
  sum+=w[i]*d*d;R+=u*d**4n;B+=u*h2*h2;
 }
 ck(J.every((v,j)=>v===(j%5===0?J[0]:0n))&&sum===J[0]*p2&&R<=B*p2*p2,"isotropic second moment + fourth remainder");moment++;
}
console.log(`PASS site=${site} block=${block} chain=${chain} cyclic=${geom} monotone=${mono} moments=${moment}`);

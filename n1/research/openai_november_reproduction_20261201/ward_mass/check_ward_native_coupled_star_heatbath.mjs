import assert from "node:assert/strict";
let k=0;const ck=x=>{assert.ok(x,"check "+(k+1));++k};
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const r=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>r(a*d+b*c,b*d),sub=([a,b],[c,d])=>r(a*d-b*c,b*d),mul=([a,b],[c,d])=>r(a*c,b*d),div=([a,b],[c,d])=>r(a*d,b*c),le=(x,y)=>sub(y,x)[0]>=0n,eq=(x,y)=>sub(y,x)[0]===0n,S=xs=>xs.reduce(add,r(0)),P=(...xs)=>xs.reduce(mul,r(1));
const Q=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e],fl=([a,b,c,d],s)=>[a,s*b,s*c,s*d],dt=(a,b)=>a.reduce((n,x,i)=>n+x*b[i],0n);
const E=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>BigInt(i===j))),U=[...E,...E.map(q=>q.map(x=>-x))],F=[[1n,2n,-3n,5n],[2n,3n,5n,-7n],[-2n,3n,1n,4n]];
// Include three noncommuting frozen axes and all link orientation signs.
for(const a of U)for(const b of U)for(const c of U)for(const s of [-1n,1n])for(const t of [-1n,1n]){
 const B=(x,y)=>Q(Q(Q(Q(a,fl(x,s)),b),fl(y,t)),c)[0],R=E.map(y=>E.map(x=>B(x,y)));
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)ck(dt(R[i],R[j])===BigInt(i===j));
 for(const x of F)for(const y of F)ck(B(x,y)===dt(y,R.map(u=>dt(u,x))));
}
// The actual positive-direction outgoing pair on the periodic four-torus.
const N=6,o=[0,0,0,0],step=(q,i)=>q.map((x,j)=>i===j?(x+1)%N:x),id=(x,i)=>x.join(",")+"#"+i,C=[0,0,0];
for(let l=0;l<N**4;l++){let n=l;const x=o.map(()=>{const t=n%N;n=Math.floor(n/N);return t});
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const edges=[id(x,i),id(step(x,i),j),id(step(x,j),i),id(x,j)];
  const a=edges.includes(id(o,0)),b=edges.includes(id(o,1));
  if(a||b)C[a&&b?2:a?0:1]++;
 }
}
ck(C.every((v,i)=>v===[5,5,1][i]));
const jet=(s,j)=>{let z=r(0),t=[r(1),r(1,8),r(1,96)][j];const n=48;
 for(let i=0;i<=n;i++){z=add(z,t);t=mul(t,div(s,r(4*(i+1)*(i+j+2))))}
 const rho=div(s,r(4*(n+2)*(n+j+3)));ck(le(rho,r(1,2)));
 return [z,add(z,div(t,sub(r(1),rho)))];
};
for(let j=0;j<=32;j++){const s=r(j*j,4),[z,Z]=jet(s,0),[p,Pp]=jet(s,1),[q,Qq]=jet(s,2);
 const lo=div(p,Z),hi=div(Pp,z),h0=sub(mul(lo,lo),div(Qq,z)),h1=sub(mul(hi,hi),div(q,Z));
 ck(le(r(0),h0)&&le(h0,h1)&&le(h1,r(1,64)));
 if(j){ck(le(hi,r(1,j)));ck(le(h1,r(2,j*j*j)));}
}
for(let j=1;j<=64;j++){const p=[r(j,2*j+3),r(j+1,2*j+3),r(2,2*j+3)],T=[r(1,2),r(j,j+2),r(1)],A=[r(0),r(j+1),r(j+2)],M=r(j+2),F=[r(0),r(-j-1),r(j+2)];
 const w=p.map((x,i)=>P(x,T[i],A[i])),a=S(w),R=div(a,M),v=w.map(x=>div(x,a)),K=(i,j)=>add(div(w[j],M),i===j?sub(r(1),R):r(0));
 ck(le(R,S(p.map((x,i)=>mul(x,T[i])))));ck(eq(S(v),r(1)));
 ck(eq(S([1,2].map(i=>P(v[i],div(F[i],A[i])))),div(S(p.map((x,i)=>P(x,T[i],F[i]))),a)));
 for(let i=1;i<3;i++)for(let j=1;j<3;j++){ck(eq(mul(v[i],K(i,j)),mul(v[j],K(j,i))));ck(le(mul(R,v[j]),K(i,j)));}
}
// H>=5 beta, s_min=16 beta^2, |d|=10 beta^2, aligned; -f''(s)<=1/(4s^(3/2)).
const D=r(100*15,8*25*4*64);ck(eq(D,r(15,512)));ck(le(r(9975,10000),sub(r(1),div(D,r(12)))));

// Axial and projected angular log-concavity: two more physical sphere partitions.
const jn=(s,j,b)=>{
 const A=r(b,2), tv=i=>r(4*(i+1)*(2*i+2*j+b),2);
 let z=r(0),t=r(1);for(let i=0;i<j;i++)t=div(t,P(r(4),add(A,r(i))));
 for(let i=0;i<=48;i++){z=add(z,t);t=mul(t,div(s,tv(i)));}
 const rho=div(s,tv(49));ck(le(rho,r(1,2)));
 return [z,add(z,div(t,sub(r(1),rho)))];
};
for(const b of [2,3])for(let j=0;j<=32;j++){
 const s=r(j*j,4),[z,Z]=jn(s,0,b),[p,Pp]=jn(s,1,b),[q,Qq]=jn(s,2,b);
 const lo=div(p,Z),hi=div(Pp,z),h0=sub(mul(lo,lo),div(Qq,z)),h1=sub(mul(hi,hi),div(q,Z));
 ck(le(r(0),lo));ck(le(r(0),h0)&&le(h0,h1)&&le(h1,r(1,4*b*b)));
}
// e > sum_{k=0}^4 1/k! = 65/24. Both exact acceptance ratios increase in e.
const e=r(65,24);
ck(le(r(46,100),div(sub(e,r(1)),add(e,r(1)))));
ck(le(r(21,100),div(sub(mul(r(2),e),r(4)),add(e,r(4)))));
// Rank-two rectangle overhead: a triangle area is 1/2 the barycentric unit square.
ck(eq(div(r(1,2),r(16)),r(1,32)));
console.log({checks:k,plaquettes:C,alignedExponent:"15/(512 beta)",axialRate:">0.46",rankTwoRate:">0.21"});

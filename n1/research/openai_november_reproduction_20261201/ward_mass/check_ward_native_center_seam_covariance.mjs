import assert from 'node:assert/strict';
const sum=(xs)=>xs.reduce((a,b)=>a+b,0n);
const bit=(a,i)=>(a>>i)&1;
const sig=(a,j)=>{let k=a&j,q=1n;while(k){q=-q;k&=k-1;}return q};
const ones=(N)=>Array.from({length:N},(_,i)=>i);
const rng=(i,j,n)=>((i*17+j*11+i*j*19)%n+n)%n;
const det=(A)=>A.length===1?A[0][0]:sum(A[0].map((a,j)=>a*(j%2?-1n:1n)*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j)))));
let checks=0,sharp=0;
const eq=(a,b)=>{assert.equal(a,b);checks++};
for(let N=5;N<=9;N++)for(let trial=0;trial<4;trial++){
 const T=ones(N).map(t=>{const H=BigInt(1+rng(t,trial,7)),J=BigInt(1+rng(t+3,trial,6)); return [J,1n,H,H*J].map((v,i)=>((t+trial)%2===0)?v:[1n,J,H*J,H][i]);});
 const table=(q)=>ones(N).reduce((x,t)=>x*T[t][2*bit(q,t)+bit(q,(t+1)%N)],1n);
 const all=ones(2**N).map(q=>({q,w:table(q)}));
 const s=trial%N,t=(s+2+trial%(N-3))%N, inA=[],inB=[];
 for(let j=(s+1)%N;j!==t;j=(j+1)%N)inA.push(j);
 for(let j=(t+1)%N;j!==s;j=(j+1)%N)inB.push(j);
 const makeMask=L=>L.reduce((a,i)=>a+(1<<i),0);
 const MA=makeMask(inA), MB=makeMask(inB), MS=(1<<s)+(1<<t);
 const masks=ones(12).map(j=>j<2?1<<[s,t][j]:1+rng(j,trial+N,2**N-1)).concat([1<<inA[0],1<<inB[0],(1<<inA[0])+(1<<inB[0])]);
 const aMasks=masks.map(m=>m&MA), bMasks=masks.map(m=>m&MB);
 const raw=(q,d)=>sum(masks.map((m,j)=>BigInt(rng(j,d+trial,11)-5)*sig(q,m)));
 const charsFor=(list,m)=>sum(list.map(({q,w})=>w*sig(q,m)));
 const path=(a,b,q)=>{let z=1n;for(let i=a;i!==b;i=(i+1)%N)z*=T[i][2*bit(q,i)+bit(q,(i+1)%N)];return z};
 const four=[];
 for(let zb=0;zb<4;zb++){
  const z=(bit(zb,0)<<s)+(bit(zb,1)<<t);
  const LA=all.filter(({q})=>(q&~MA)===z).map(({q})=>({q,w:path(s,t,q)}));
  const LB=all.filter(({q})=>(q&~MB)===z).map(({q})=>({q,w:path(t,s,q)}));
  const P=charsFor(LA,0),Q=charsFor(LB,0), Z=P*Q;
  const baseline=all.filter(({q})=>(q&MS)===z);
  // Independent transfer multiplication with inserted interior parities.
  const transfer=(a,b,m)=>{
   let row=bit(z,a)?[0n,1n]:[1n,0n];
   for(let i=a;i!==b;i=(i+1)%N){
     if(m&(1<<i))row=[row[0],-row[1]];
     row=[row[0]*T[i][0]+row[1]*T[i][2],row[0]*T[i][1]+row[1]*T[i][3]];
   }
   return row[bit(z,b)];
  };
  eq(Z,charsFor(baseline,0)); eq(transfer(s,t,0),P); eq(transfer(t,s,0),Q);
  const muA=aMasks.map(m=>transfer(s,t,m)),muB=bMasks.map(m=>transfer(t,s,m));
  const rawEx=[];
  const words=[0,1<<s,1<<t,MS];
  four.push({Z,left:words.map(m=>transfer(s,t,MA&-MA)*Q*sig(z,m)),right:words.map(m=>transfer(t,s,MB&-MB)*P*sig(z,m))});
  const C=ones(4).map(d=>masks.map((m,j)=>BigInt(rng(j,d+trial,11)-5)*sig(z,m&MS)));
  for(let j=0;j<masks.length;j++){
   eq(muA[j],charsFor(LA,aMasks[j]));eq(muB[j],charsFor(LB,bMasks[j]));
   eq(sig(z,masks[j]&MS)*muA[j]*muB[j],charsFor(baseline,masks[j]));
  }
  for(let d=0;d<4;d++)rawEx.push(sum(C[d].map((x,j)=>x*muA[j]*muB[j])));
  for(let d=0;d<4;d++){
   eq(rawEx[d],sum(baseline.map(({q,w})=>w*raw(q,d))));
   for(let e=0;e<4;e++){
    let pred=0n;
    for(let j=0;j<masks.length;j++)for(let k=0;k<masks.length;k++){
     const a=transfer(s,t,aMasks[j]^aMasks[k])*P-muA[j]*muA[k];
     const b=transfer(t,s,bMasks[j]^bMasks[k])*Q-muB[j]*muB[k];
     pred+=C[d][j]*C[e][k]*(muB[j]*muB[k]*a+muA[j]*muA[k]*b+a*b);
    }
    eq(pred,Z*sum(baseline.map(({q,w})=>w*raw(q,d)*raw(q,e)))-rawEx[d]*rawEx[e]);
   }
  }
 }
 const g=four.reduce((p,r)=>p*r.Z,1n), z=charsFor(all,0);
 const K=ones(4).map(i=>ones(4).map(j=>z*sum(four.map(r=>g/r.Z*r.left[i]*r.right[j]))-g*sum(four.map(r=>r.left[i]))*sum(four.map(r=>r.right[j]))));
 eq(det(K),0n);
 if(det(K.slice(0,3).map(r=>r.slice(0,3)))!==0n)sharp++;
}
assert.equal(sharp>0,true);checks++;
// Enumerated n=3 independent-history U-stat on two exterior classes, each with two marks.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const q=(n,d=1n)=>{const g=gcd(n,d);return [n/g,d/g];};
const plus=([a,b],[c,d])=>q(a*d+b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d);
const neg=([a,b])=>[-a,b],qs=(xs)=>xs.reduce(plus,q(0n)),sc=(x,n,d=1n)=>mul(x,q(n,d));
const dot=(a,b)=>qs(a.map((x,j)=>mul(x,b[j])));
const matmul=(A,B)=>A.map(row=>B[0].map((_,j)=>dot(row,B.map(r=>r[j]))));
const tr=A=>qs(A.map((r,j)=>r[j]));
const B=[[q(-2n),q(3n)],[q(3n),q(1n)]];
const X=[[1n,5n],[4n,-1n],[8n,-2n],[-3n,3n]].map(x=>x.map(a=>q(a)));
const E=2,W=[2n,3n,3n,2n];
const mean=(X,W,d)=>sc(qs(X.map((a,i)=>sc(a[d],W[i]))),1n,sum(W));
const Y=ones(E).map(j=>ones(2).map(d=>mean(X.slice(2*j,2*j+2),W.slice(2*j,2*j+2),d)));
const moments=(X,W)=>{
 const m=ones(2).map(d=>mean(X,W,d));
 const C=ones(2).map(d=>ones(2).map(e=>plus(mean(X.map(x=>[mul(x[d],x[e])]),W,0),neg(mul(m[d],m[e])))));
 const b=(u,v)=>dot(u,B.map(r=>dot(r,v)));
 const Fs=[], Ws=[];
 for(let i=0;i<X.length;i++)for(let j=0;j<X.length;j++)for(let k=0;k<X.length;k++){
  Fs.push([sc(qs([b(X[i],X[j]),b(X[i],X[k]),b(X[j],X[k])]),1n,3n)]);Ws.push(W[i]*W[j]*W[k]);
 }
 const mU=mean(Fs,Ws,0), U2=mean(Fs.map(x=>[mul(x[0],x[0])]),Ws,0);
 const v=plus(U2,neg(mul(mU,mU))), S=matmul(B,C);
 const P=plus(sc(dot(m,matmul(S,B).map(r=>dot(r,m))),4n,3n),sc(tr(matmul(S,S)),1n,3n));
 assert.deepEqual(mU,b(m,m));assert.deepEqual(P,v);checks+=2;
 return {v,m,C};
};
const x=moments(X,W),y=moments(Y,[5n,5n]);
const delta=x.C.map((r,j)=>r.map((v,k)=>plus(v,neg(y.C[j][k]))));
const S=matmul(B,delta), L=matmul(B,y.C);
const decrease=plus(sc(dot(x.m,matmul(S,B).map(r=>dot(r,x.m))),4n,3n),sc(plus(sc(tr(matmul(L,S)),2n),tr(matmul(S,S))),1n,3n));
assert.deepEqual(decrease,plus(x.v,neg(y.v)));checks++;
console.log(checks+' exact native center seam / independent history checks');

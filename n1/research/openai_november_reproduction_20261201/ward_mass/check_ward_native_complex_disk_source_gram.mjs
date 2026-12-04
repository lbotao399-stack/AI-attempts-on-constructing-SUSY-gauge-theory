import assert from 'node:assert/strict';
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mt=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,v,k)=>s+v*B[k][j],0n)));
const plus=(A,B)=>A.map((r,i)=>r.map((a,j)=>a+B[i][j]));
const sc=(A,k)=>A.map(r=>r.map(v=>k*v));
const K=[[0n,0n,0n,-1n],[0n,0n,1n,0n],[0n,1n,0n,0n],[-1n,0n,0n,0n]]; // physical P
const Id=[[1n,0n],[0n,1n]];
let n=0;
for(let d=1n;d<=12n;d++)for(let e=-12n;e<=12n;e++){
 const L=[[d,0n],[0n,d],[d,e],[-e,d]];
 assert.deepEqual(mt(mt(tr(L),K),L),sc(Id,2n*d*e));n++;
 // Fixed pre-cancellation w -> w-t leaves B unchanged.
 const R=[[1n,0n,0n,0n],[0n,1n,0n,0n],[-1n,0n,1n,0n],[0n,-1n,0n,1n]];
 assert.deepEqual(mt(mt(tr(R),K),R),K);n++;
 const G=mt(L,tr(L)), changed=mt(R,L);
 assert.deepEqual(mt(changed,tr(changed)),mt(mt(R,G),tr(R)));
 assert.deepEqual(mt(mt(tr(changed),K),changed),mt(mt(tr(L),K),L));n+=2;
}
for(let a=0n;a<=8n;a++)for(let b=0n;b<=7n;b++)for(let c=1n;c<=7n;c++){
 const A=[[a,b],[c,a+b],[a-b,c],[a+c,b-c]], B=[[c,a],[b-c,b],[c-b,a-c],[a+b,c-b]];
 // Two equally weighted actual fields: 2G = A A^T+B B^T.
 const L=A.map((r,i)=>[...r,...B[i]]), G=plus(mt(A,tr(A)),mt(B,tr(B)));
 assert.deepEqual(mt(L,tr(L)),G);n++;
 const g1=[[a],[b]],g2=[[b],[-c]],m=plus(mt(A,g1),mt(B,g2));
 const stacked=mt(L,[...g1,...g2]);
 assert.deepEqual(stacked,m);
 assert.deepEqual(mt(mt(tr(stacked),K),stacked),mt(mt(tr(m),K),m));n+=2;
}
const cp=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], zp=(a,b)=>[a[0]+b[0],a[1]+b[1]];
for(let a=-14n;a<=14n;a++)for(let b=-14n;b<=14n;b++){
 const h=[a,b],i=[-b,a]; // L=(h, i*h); bilinear B=I annihilates actual mean pair
 assert.deepEqual(zp(cp(h,h),cp(i,i)),[0n,0n]);
 assert.equal(a*a+b*b+(-b)*(-b)+a*a,2n*(a*a+b*b));n+=2;
}
console.log(n+" exact joint source Gram assertions");

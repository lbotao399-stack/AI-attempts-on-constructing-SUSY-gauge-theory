// Node replay: genuine paired AP kernels, shell comparison, exact Gauss cubic obstruction.
let n=0;
const ck=v=>{if(!v)throw Error('failed check');n++};
const mul=([a,b],[c,d])=>[a*c,b*d], add=([a,b],[c,d])=>[a*d+b*c,b*d], div=([a,b],[c,d])=>[a*d,b*c];
const scale=([a,b],k)=>[a*k,b];
const le=([a,b],[c,d])=>a*d<=b*c;
const p=([a,b],k)=>[a**BigInt(k),b**BigInt(k)];
const K=(r,j,N)=>div(add(p(r,j),p(r,N-j)),add([1n,1n],p(r,N)));
for (const N of [8,18,36,72,120]) for(let b=2n;b<=10n;b++)for(let a=1n;a<=b;a++){
 const r=[a,b];
 for(let j=1;j<=N/2;j++){
  const c=K(r,j,N);ck(le(p(r,j),c));ck(le(c,scale(p(r,j),2n)));
  if(j===1)continue;
  const h=Math.floor(j/2),d=j-h,q=div(c,K(r,h,N));ck(le(p(r,d),q));ck(le(q,scale(p(r,d),2n)));
 }
}
for(let N=8n;N<=1024n;N+=8n){
 const E0=N**24n+1n;
 const R0=[N**21n+N**3n,E0],R1=[N**18n+N**6n,E0],R2=[N**15n+N**9n,E0];
 ck(le([1n,N**3n],R0)&&le(R0,[2n,N**3n]));
 ck(le([1n,N**6n],R1)&&le(R1,[2n,N**6n]));
 ck(le([1n,N**9n],R2)&&le(R2,[2n,N**9n]));
 ck(le([N**3n,2n],div(R0,R1))&&le(div(R2,R1),[2n,N**3n]));
 // At the 1/8 aggregate clock, exp(-E/8) is exactly N^-3.
 const re=[1n,N**3n];ck(le(R0,K(re,1,8))&&le(K(re,1,8),R0));
 ck(le(R1,K(re,2,8))&&le(K(re,2,8),R1));
 ck(le(R2,K(re,3,8))&&le(K(re,3,8),R2));
}
console.log(n + ' exact assertions passed');


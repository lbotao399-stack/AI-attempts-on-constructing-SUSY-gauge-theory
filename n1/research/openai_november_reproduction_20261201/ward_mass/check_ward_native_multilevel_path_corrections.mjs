import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}let d=gcd(a,b);return [a/d,b/d];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c);
const zero=q(0), one=q(1), arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
let n=0;const eq=(x,y)=>{assert.deepStrictEqual(x,y);n++;};
function path(A,h){
 const K=h.length,D=A[0].length;
 const P=[one];h.forEach(v=>P.push(mul(P.at(-1),v)));
 const E=arr(D,()=>zero), cov=arr(D,()=>arr(D,()=>zero)), expected=arr(D,()=>arr(D,()=>zero));
 let cur=A[0].slice(), total=zero;const F=A[K];
 for(let r=0;r<=K;r++){
  if(r)cur=cur.map((y,j)=>add(y,div(sub(A[r][j],A[r-1][j]),P[r])));
  const p=sub(P[r],P[r+1]??zero);total=add(total,p);
  for(let i=0;i<D;i++){
   E[i]=add(E[i],mul(p,cur[i]));
   for(let j=0;j<D;j++)cov[i][j]=add(cov[i][j],mul(p,mul(sub(cur[i],F[i]),sub(cur[j],F[j]))));
  }
  if(r)for(let i=0;i<D;i++)for(let j=0;j<D;j++)expected[i][j]=add(expected[i][j],mul(sub(div(one,P[r]),div(one,P[r-1])),mul(sub(F[i],A[r-1][i]),sub(F[j],A[r-1][j]))));
 }
 eq(total,one);eq(E,F);eq(cov,expected);
 return {P,cov};
}
for(let a=-6;a<=6;a++)for(let b=-5;b<=5;b++)for(let r=1;r<=5;r++){
 const A=[[q(a,3),q(b,7)],[q(b+2,5),q(a-3,7)],[q(a*b,11),q(a+b,13)],[q(b-a,17),q(a*a-b,31)]];
 const h=[q(r,6),q(1+Math.abs(b),6),q(1+Math.abs(a-b)%4,4)];
 path(A,h);
}
let V=zero;
for(const a of [-1,1])for(const b of [-1,1]){
 const s=q(a,10), F=add(s,q(b,1000)), {cov,P}=path([[zero],[s],[F]],[q(1,2),q(1,50)]);
 V=add(V,div(add(mul(F,F),cov[0][0]),q(4)));
 eq(add(P[1],mul(q(100),P[2])),q(3,2));
}
eq(V,q(201,10000));
eq(div(q(10001,1000000),q(3,202)),q(1010101,1500000));
console.log(n+" exact nested-coin checks");

import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g];};
const mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c),add=([a,b],[c,d])=>q(a*d+b*c,b*d),sub=([a,b],[c,d])=>q(a*d-b*c,b*d);
const sq=x=>mul(x,x),sum=a=>a.reduce(add,q(0)),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),rng=n=>Array.from({length:n},(_,i)=>i);let checks=0;
const eq=(x,y)=>{assert.deepStrictEqual(x,y);checks++;},ok=x=>{assert(x);checks++;};
for(let zz=1;zz<=8;zz++)for(let s=1;s<=9;s++)for(let rep=1;rep<=3;rep++){
 // Correlated pair fixture with an exact original marginal and distinct conditional 3-state laws.
 const pw=[q(zz,zz+2),q(2,zz+2)],p=[ [q(1,s+3),q(2,s+3),q(s,s+3)],[q(s+1,s+4),q(1,s+4),q(2,s+4)] ];
 const F=rng(2).map(i=>rng(3).map(j=>q(11*i+8*j+j*j,s+2)));
 const G=rng(2).map(i=>rng(3).map(j=>q(11*i+8*j,s+2)));
 const R=F.map((u,i)=>u.map((v,j)=>sub(v,G[i][j])));
 const A=F.map((v,i)=>dot(p[i],v)),C=G.map((v,i)=>dot(p[i],v));
 const target=dot(pw,A), vmarg=sub(dot(pw,A.map(sq)),sq(target)),vc=dot(pw,R.map((r,i)=>sub(dot(p[i],r.map(sq)),sq(dot(p[i],r)))));
 let y=q(0),yy=q(0);
 for(let i=0;i<2;i++){
   const loop=(acc,prob,left)=>{if(!left){const v=add(C[i],div(acc,q(rep)));y=add(y,mul(prob,v));yy=add(yy,mul(prob,sq(v)));return;}
      R[i].forEach((r,j)=>loop(add(acc,r),mul(prob,p[i][j]),left-1));};
   loop(q(0),pw[i],rep);
 }
 eq(y,target);eq(sub(yy,sq(y)),add(vmarg,div(vc,q(rep))));
 const uncorrected=F.map((r,i)=>sub(dot(p[i],r.map(sq)),sq(dot(p[i],r))));
 ok(sub(dot(pw,uncorrected),vc)[0]>0n); // This fixture only, not a physical gain claim.
}
for(let n=0;n<=14;n++){
 let a=q(1),fac=1n;
 for(let r=1;r<=n+1;r++){a=mul(a,q(2*r+1));fac*=BigInt(r);}
 const k=div(a,q(fac*fac));
 if(n===0)eq(k,q(3));
 if(n===1)eq(k,q(15,4));
 if(n===2)eq(k,q(35,12));
 let direct=q(1);
 for(let j=0;j<=n;j++)direct=mul(direct,q(2*j+3,(j+1)*(j+1)));
 eq(k,direct);
}
// Rational decreasing-tilt cross covariance giving the moment domination argument.
for(let span=2;span<=15;span++)for(let rate=1;rate<=11;rate++)for(let n=1;n<=6;n++){
 const X=rng(span).map(i=>q(i,span)),P=rng(span).map(i=>q(1,1+rate*i*i)),G=X.map(([a,b])=>q(a**BigInt(n),b**BigInt(n))),T=X.map(x=>sub(q(1),x));
 const Z=sum(P), Y=dot(P,T);
 const c=sub(mul(dot(P,G.map((g,i)=>mul(g,T[i]))),Z),mul(dot(P,G),Y));
 ok(c[0]<=0n);
}
console.log(checks+' exact coupled-conditional control checks');

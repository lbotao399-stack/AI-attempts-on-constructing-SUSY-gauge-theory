// Exact rational replay of the full-half-line tangent compiler and raw region fixture.
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a); b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=g(a,b);return[a/d,b/d]};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),neg=([a,b])=>Q(-a,b),sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>Q(a*c,b*d),div=([a,b],[c,d])=>Q(a*d,b*c);
const pow=([a,b],n)=>n<0?pow([b,a],-n):Q(a**BigInt(n),b**BigInt(n));
const abs=([a,b])=>Q(a<0n?-a:a,b),one=Q(1),zero=Q(0),k=14;
const dot=(c,v)=>c.map((p,i)=>mul(p,v[i])).reduce(add);
const T=(p,q)=>[mul(Q(k-p,k),pow(q,p)),mul(Q(p,k),pow(q,p-k))];
const q=[Q(1,4),Q(9,10)],rho=[Q(-1,2),Q(3,5)], marks=[one,pow(q[1],k),one,pow(q[0],k)];
const tests=[];
for(let i=0;i<2;i++){
 const A=sub(one,rho[i]),B=add(one,rho[i]), u=pow(q[1-i],k),v=pow(q[1-i],k-2),s=pow(q[i],2);
 const t=div(pow(q[1-i],k/2),sub(one,s)),z=div(one,t);
 if(sub(div(A,Q(2)),t)[0]<0n || sub(mul(t,z),one)[0]!==0n)throw Error("rank-one square parameter");
 const [c2,d2]=T(2,q[i]), [c4,d4]=T(4,q[i]),[e2,f2]=T(2,div(one,q[1-i]));
 const C=sub(A,mul(Q(2),t)), y=Array(4).fill(zero), a=Array(4).fill(zero);
 y[2*i]=sub(one,c2); y[2*i+1]=Q(-1); y[2*(1-i)+1]=neg(d2);
 a[2*i]=sub(sub(A,t),add(mul(C,c2),mul(t,c4)));a[2*i+1]=sub(sub(B,z),mul(B,e2));
 a[2*(1-i)+1]=neg(add(mul(C,d2),mul(t,d4)));a[2*(1-i)]=neg(mul(B,f2));
 if(i===0 && sub(sub(mul(Q(1,2),sub(one,pow(s,2))),u),v)[0]>=0n)throw Error("standalone negative scenario");
 for(let j=0;j<=1200;j++){
   const w=Q(j,200),h=pow(w,k), w2=pow(w,2),v2=sub(one,w2);
   const P=sub(mul(A,v2),add(a[2*i],mul(a[2*(1-i)+1],h)));
   const S=sub(mul(B,v2),add(a[2*i+1],mul(a[2*(1-i)],h)));
   if(P[0]<0n||S[0]<0n||sub(mul(P,S),pow(v2,2))[0]<0n)throw Error("PSD at grid");
 }
 const bound=c=>sub(mul(Q(2,3),dot(c,marks)),mul(Q(1,10000000000),c.map(abs).reduce(add)));
 const Y=bound(y),D=bound(a);
 if(D[0]<=0n||sub(Y,i===0?Q(47,100):Q(126,1000))[0]<=0n)throw Error("simultaneous margin");
 tests.push({Y,D});
}
const P=mul(Q(1,40),mul(tests[0].Y,tests[1].Y));
if(sub(P,Q(148,100000))[0]<=0n)throw Error("determinant sign");
console.log("2,402 exact PSD checks including q>1, two robust raw contrast markers, and numerator margin",
 tests.map(({Y,D})=>[Y,D].map(([x,y])=>Number(x)/Number(y))),Number(P[0])/Number(P[1]));
